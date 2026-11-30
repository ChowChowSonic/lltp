//! Reaching conditions (SoW 2.3.2): which branch outcomes lead from a source
//! block to a sink block. The graph slice picks the blocks involved,
//! `Cond` is the boolean algebra the conditions are written in, and
//! `reaching_conditions` ties the two together.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Not;

use crate::hir::Cfg;

/// Edges ignored while slicing, normally the back edges of enclosing loops.
pub type EdgeSet = BTreeSet<(String, String)>;

/// Depth-first walk from `start` along successors (`forward`) or
/// predecessors, never crossing an edge in `skip`. Includes `start`.
fn dfs(cfg: &Cfg, start: &str, forward: bool, skip: &EdgeSet) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    let mut stack = vec![start.to_string()];
    while let Some(n) = stack.pop() {
        if !seen.insert(n.clone()) {
            continue;
        }
        let blk = &cfg.blocks[&n];
        for m in if forward { &blk.succ } else { &blk.pred } {
            let edge = if forward {
                (n.clone(), m.clone())
            } else {
                (m.clone(), n.clone())
            };
            if !skip.contains(&edge) {
                stack.push(m.clone());
            }
        }
    }
    seen
}

/// The blocks that lie on some path from `source` to `sink`: everything
/// reachable from `source` that can also reach `sink`. Empty when either
/// block is unknown or `sink` is unreachable from `source`.
pub fn graph_slice(cfg: &Cfg, source: &str, sink: &str, skip: &EdgeSet) -> BTreeSet<String> {
    if !cfg.contains_block(source) || !cfg.contains_block(sink) {
        return BTreeSet::new();
    }
    let from_source = dfs(cfg, source, true, skip);
    let to_sink = dfs(cfg, sink, false, skip);
    from_source.intersection(&to_sink).cloned().collect()
}

/// For every block of `region`, the blocks of `region` it can reach along one
/// or more edges not in `skip`. A block lists itself only when it sits on a
/// cycle, so after skipping the back edges nothing reaches itself.
pub fn region_reachability(
    cfg: &Cfg,
    region: &BTreeSet<String>,
    skip: &EdgeSet,
) -> BTreeMap<String, BTreeSet<String>> {
    region
        .iter()
        .map(|start| {
            let mut seen = BTreeSet::new();
            let mut stack = vec![start.clone()];
            while let Some(n) = stack.pop() {
                for m in &cfg.blocks[&n].succ {
                    if region.contains(m)
                        && !skip.contains(&(n.clone(), m.clone()))
                        && seen.insert(m.clone())
                    {
                        stack.push(m.clone());
                    }
                }
            }
            (start.clone(), seen)
        })
        .collect()
}

/// True when `a` and `b` are different blocks of `reach` and neither can reach
/// the other. No single walk through the region then runs both, so the two
/// can never both happen.
pub fn mutually_unreachable(reach: &BTreeMap<String, BTreeSet<String>>, a: &str, b: &str) -> bool {
    let (Some(from_a), Some(from_b)) = (reach.get(a), reach.get(b)) else {
        return false;
    };
    a != b && !from_a.contains(b) && !from_b.contains(a)
}

/// A boolean condition over CFG branch outcomes. Build it through `!`,
/// `and` and `or` so it stays simplified and in one canonical form.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Cond {
    True,
    False,
    /// The branch at `from` goes to `to`.
    Edge {
        from: String,
        to: String,
    },
    Not(Box<Cond>),
    /// Two or more distinct terms, none of them `And` or constant.
    And(Vec<Cond>),
    /// Two or more distinct terms, none of them `Or` or constant.
    Or(Vec<Cond>),
}

impl Cond {
    pub fn edge(from: &str, to: &str) -> Cond {
        Cond::Edge {
            from: from.to_string(),
            to: to.to_string(),
        }
    }

    pub fn and(self, other: Cond) -> Cond {
        join(self, other, true)
    }

    pub fn or(self, other: Cond) -> Cond {
        join(self, other, false)
    }
}

impl Not for Cond {
    type Output = Cond;

    fn not(self) -> Cond {
        match self {
            Cond::True => Cond::False,
            Cond::False => Cond::True,
            Cond::Not(inner) => *inner,
            other => Cond::Not(Box::new(other)),
        }
    }
}

/// `a AND b` (`is_and`) or `a OR b`: flatten same-kind terms, drop the unit,
/// let the absorbing constant win, dedupe, and sort so equal conditions
/// compare equal.
// shortcut: only a term next to its exact negation is caught (x & !x); no
// absorption or De Morgan, upgrade if if/else grouping (2.3.4) misses merges.
fn join(a: Cond, b: Cond, is_and: bool) -> Cond {
    let (unit, zero) = if is_and {
        (Cond::True, Cond::False)
    } else {
        (Cond::False, Cond::True)
    };
    let mut terms = BTreeSet::new();
    for t in [a, b] {
        match t {
            Cond::And(v) if is_and => terms.extend(v),
            Cond::Or(v) if !is_and => terms.extend(v),
            t => {
                terms.insert(t);
            }
        }
    }
    if terms.contains(&zero) {
        return zero;
    }
    terms.remove(&unit);
    if terms.iter().any(|t| terms.contains(&!t.clone())) {
        return zero;
    }
    let v: Vec<Cond> = terms.into_iter().collect();
    match v.len() {
        0 => unit,
        1 => v[0].clone(),
        _ => {
            if is_and {
                Cond::And(v)
            } else {
                Cond::Or(v)
            }
        }
    }
}

/// The condition for taking the edge `from -> to`. A block with one target
/// always takes it. With two targets the first (by name) is the plain atom and
/// the other its negation, so the two arms of an if/else cancel out where
/// they meet. With more targets each edge is its own atom.
fn edge_cond(cfg: &Cfg, from: &str, to: &str) -> Cond {
    // A name the graph does not hold has no edge condition to recover: treat the
    // edge as its own atom rather than panicking on the lookup.
    let Some(block) = cfg.get_block(from) else {
        return Cond::edge(from, to);
    };
    let targets: BTreeSet<&String> = block.succ.iter().collect();
    match targets.len() {
        1 => Cond::True,
        2 => {
            let Some(first) = targets.iter().next() else {
                return Cond::True;
            };
            let atom = Cond::edge(from, first);
            if first.as_str() == to { atom } else { !atom }
        }
        _ => Cond::edge(from, to),
    }
}

/// For every block in the `source`-to-`sink` slice, the condition under which
/// control reaches it from `source`: `source` itself is `True`, any other
/// block is the OR over its slice predecessors of (their condition AND the
/// edge taken). Empty map when `sink` is unreachable. `None` when the slice
/// still has a cycle after skipping the edges in `skip`.
// shortcut: picks the next ready block by scanning (quadratic), upgrade to a
// work queue if large functions get slow.
pub fn reaching_conditions(
    cfg: &Cfg,
    source: &str,
    sink: &str,
    skip: &EdgeSet,
) -> Option<BTreeMap<String, Cond>> {
    let slice = graph_slice(cfg, source, sink, skip);
    let slice_preds = |n: &str| -> BTreeSet<String> {
        cfg.blocks[n]
            .pred
            .iter()
            .filter(|p| slice.contains(*p) && !skip.contains(&((*p).clone(), n.to_string())))
            .cloned()
            .collect()
    };
    let mut done: BTreeMap<String, Cond> = BTreeMap::new();
    let mut pending = slice.clone();
    while !pending.is_empty() {
        let (n, preds) = pending.iter().find_map(|n| {
            let preds = slice_preds(n.as_str());
            let ready = preds.iter().all(|p| done.contains_key(p));
            ready.then(|| (n.clone(), preds))
        })?;
        let cond = if n == source {
            Cond::True
        } else {
            preds.iter().fold(Cond::False, |acc, p| {
                acc.or(done[p].clone().and(edge_cond(cfg, p, &n)))
            })
        };
        pending.remove(&n);
        done.insert(n, cond);
    }
    Some(done)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn set(names: &[&str]) -> BTreeSet<String> {
        names.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn diamond_slice_covers_both_arms() {
        let cfg = Cfg::cfg_from(
            "entry",
            &[
                ("entry", "a"),
                ("entry", "b"),
                ("a", "join"),
                ("b", "join"),
                ("join", "exit"),
            ],
        );
        let none = EdgeSet::new();
        assert_eq!(
            graph_slice(&cfg, "entry", "join", &none),
            set(&["entry", "a", "b", "join"])
        );
        assert_eq!(
            graph_slice(&cfg, "a", "exit", &none),
            set(&["a", "join", "exit"])
        );
    }

    #[test]
    fn blocks_off_every_path_are_excluded() {
        let cfg = Cfg::cfg_from("entry", &[("entry", "a"), ("a", "join"), ("entry", "dead")]);
        assert_eq!(
            graph_slice(&cfg, "entry", "join", &EdgeSet::new()),
            set(&["entry", "a", "join"])
        );
    }

    #[test]
    fn skipped_back_edge_drops_the_loop_body() {
        let cfg = Cfg::cfg_from(
            "entry",
            &[("entry", "h"), ("h", "body"), ("body", "h"), ("h", "exit")],
        );
        assert_eq!(
            graph_slice(&cfg, "h", "exit", &EdgeSet::new()),
            set(&["h", "body", "exit"])
        );
        let back: EdgeSet = [("body".to_string(), "h".to_string())].into();
        assert_eq!(graph_slice(&cfg, "h", "exit", &back), set(&["h", "exit"]));
    }

    #[test]
    fn unreachable_or_unknown_sink_gives_empty_slice() {
        let cfg = Cfg::cfg_from("e", &[("e", "a"), ("e", "b")]);
        let none = EdgeSet::new();
        assert!(graph_slice(&cfg, "a", "b", &none).is_empty());
        assert!(graph_slice(&cfg, "e", "nope", &none).is_empty());
        assert_eq!(graph_slice(&cfg, "a", "a", &none), set(&["a"]));
    }

    fn atom(name: &str) -> Cond {
        Cond::edge(name, "next")
    }

    #[test]
    fn constants_fold() {
        let x = atom("a");
        assert_eq!(Cond::True.and(x.clone()), x);
        assert_eq!(Cond::False.and(x.clone()), Cond::False);
        assert_eq!(Cond::False.or(x.clone()), x);
        assert_eq!(Cond::True.or(x), Cond::True);
    }

    #[test]
    fn double_negation_and_complements_collapse() {
        let x = atom("a");
        assert_eq!(!!x.clone(), x);
        assert_eq!(!Cond::True, Cond::False);
        assert_eq!(x.clone().and(!x.clone()), Cond::False);
        assert_eq!(x.clone().or(!x), Cond::True);
    }

    #[test]
    fn terms_are_flattened_deduped_and_ordered() {
        let (a, b, c) = (atom("a"), atom("b"), atom("c"));
        assert_eq!(a.clone().and(a.clone()), a);
        assert_eq!(a.clone().and(b.clone()), b.clone().and(a.clone()));
        assert_eq!(
            a.clone().and(b.clone()).and(c.clone()),
            a.clone().and(b.clone().and(c.clone()))
        );
        assert_eq!(a.clone().or(b.clone()).or(c.clone()), a.or(b.or(c)));
    }

    #[test]
    fn diamond_arms_cancel_at_the_join() {
        let cfg = Cfg::cfg_from(
            "entry",
            &[
                ("entry", "a"),
                ("entry", "b"),
                ("a", "join"),
                ("b", "join"),
                ("join", "exit"),
            ],
        );
        let cr = reaching_conditions(&cfg, "entry", "exit", &EdgeSet::new()).unwrap();
        let took_a = Cond::edge("entry", "a");
        assert_eq!(cr["entry"], Cond::True);
        assert_eq!(cr["a"], took_a);
        assert_eq!(cr["b"], !took_a);
        assert_eq!(cr["join"], Cond::True);
        assert_eq!(cr["exit"], Cond::True);
    }

    #[test]
    fn nested_branch_ands_its_edges() {
        let cfg = Cfg::cfg_from(
            "entry",
            &[
                ("entry", "a"),
                ("entry", "join"),
                ("a", "b"),
                ("a", "join"),
                ("b", "join"),
            ],
        );
        let cr = reaching_conditions(&cfg, "entry", "join", &EdgeSet::new()).unwrap();
        assert_eq!(cr["b"], Cond::edge("entry", "a").and(Cond::edge("a", "b")));
    }

    #[test]
    fn three_way_branch_uses_one_atom_per_edge() {
        let cfg = Cfg::cfg_from(
            "entry",
            &[
                ("entry", "a"),
                ("entry", "b"),
                ("entry", "c"),
                ("a", "join"),
                ("b", "join"),
                ("c", "join"),
            ],
        );
        let cr = reaching_conditions(&cfg, "entry", "join", &EdgeSet::new()).unwrap();
        let (a, b, c) = (
            Cond::edge("entry", "a"),
            Cond::edge("entry", "b"),
            Cond::edge("entry", "c"),
        );
        assert_eq!(cr["b"], b.clone());
        assert_eq!(cr["join"], a.or(b).or(c));
    }

    #[test]
    fn loop_needs_its_back_edge_skipped() {
        let cfg = Cfg::cfg_from(
            "entry",
            &[("entry", "h"), ("h", "body"), ("body", "h"), ("h", "exit")],
        );
        assert!(reaching_conditions(&cfg, "h", "exit", &EdgeSet::new()).is_none());
        let back: EdgeSet = [("body".to_string(), "h".to_string())].into();
        let cr = reaching_conditions(&cfg, "h", "exit", &back).unwrap();
        assert_eq!(cr["h"], Cond::True);
        assert_eq!(cr["exit"], !Cond::edge("h", "body"));
        assert!(!cr.contains_key("body"));
    }

    #[test]
    fn unreachable_sink_gives_empty_map() {
        let cfg = Cfg::cfg_from("e", &[("e", "a"), ("e", "b")]);
        assert_eq!(
            reaching_conditions(&cfg, "a", "b", &EdgeSet::new()),
            Some(BTreeMap::new())
        );
    }

    fn reach(
        edges: &[(&str, &str)],
        region: &[&str],
        skip: &EdgeSet,
    ) -> BTreeMap<String, BTreeSet<String>> {
        let cfg = Cfg::cfg_from("entry", edges);
        region_reachability(&cfg, &set(region), skip)
    }

    #[test]
    fn reachability_follows_forward_edges_inside_the_region() {
        let edges = [
            ("entry", "a"),
            ("entry", "b"),
            ("a", "join"),
            ("b", "join"),
            ("join", "exit"),
        ];
        let r = reach(&edges, &["entry", "a", "b", "join"], &EdgeSet::new());
        assert_eq!(r["entry"], set(&["a", "b", "join"]));
        assert_eq!(r["a"], set(&["join"]));
        // `exit` is outside the region, so `join` reaches nothing in it.
        assert_eq!(r["join"], set(&[]));
    }

    #[test]
    fn a_block_reaches_itself_only_through_a_cycle() {
        let edges = [("entry", "h"), ("h", "body"), ("body", "h"), ("h", "exit")];
        let region = ["h", "body", "exit"];
        let looped = reach(&edges, &region, &EdgeSet::new());
        assert_eq!(looped["h"], set(&["h", "body", "exit"]));

        let back: EdgeSet = [("body".to_string(), "h".to_string())].into();
        let acyclic = reach(&edges, &region, &back);
        assert_eq!(acyclic["h"], set(&["body", "exit"]));
        assert_eq!(acyclic["body"], set(&[]));
    }

    #[test]
    fn blocks_on_different_arms_are_mutually_unreachable() {
        // entry -> a | b, b -> c | d, and a, c, d all meet at join.
        let edges = [
            ("entry", "a"),
            ("entry", "b"),
            ("b", "c"),
            ("b", "d"),
            ("a", "join"),
            ("c", "join"),
            ("d", "join"),
        ];
        let region = ["entry", "a", "b", "c", "d", "join"];
        let r = reach(&edges, &region, &EdgeSet::new());
        for (x, y) in [("a", "b"), ("a", "c"), ("a", "d"), ("c", "d")] {
            assert!(mutually_unreachable(&r, x, y), "{x} and {y}");
            assert!(mutually_unreachable(&r, y, x), "{y} and {x}");
        }
        for (x, y) in [("b", "c"), ("b", "d"), ("entry", "a"), ("a", "join")] {
            assert!(!mutually_unreachable(&r, x, y), "{x} and {y}");
        }
    }

    #[test]
    fn a_block_or_an_unknown_name_is_never_mutually_unreachable() {
        let r = reach(
            &[("entry", "a"), ("entry", "b")],
            &["entry", "a", "b"],
            &EdgeSet::new(),
        );
        assert!(mutually_unreachable(&r, "a", "b"));
        assert!(!mutually_unreachable(&r, "a", "a"));
        assert!(!mutually_unreachable(&r, "a", "nope"));
        assert!(!mutually_unreachable(&r, "nope", "b"));
    }

    #[test]
    fn a_skipped_back_edge_separates_the_loop_body_from_the_exit() {
        let edges = [("entry", "h"), ("h", "body"), ("body", "h"), ("h", "exit")];
        let region = ["h", "body", "exit"];
        let looped = reach(&edges, &region, &EdgeSet::new());
        assert!(!mutually_unreachable(&looped, "body", "exit"));

        let back: EdgeSet = [("body".to_string(), "h".to_string())].into();
        let acyclic = reach(&edges, &region, &back);
        assert!(mutually_unreachable(&acyclic, "body", "exit"));
    }
}
