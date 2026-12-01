#!/usr/bin/env python3
"""Check the Hide Done board view (holes.html logic): contract the full dependency graph
through hidden (done / provisional) nodes and verify that every visible blocked (gray) node
has a visible path from some open (green) node. Also prints the number of visible columns
(longest path in the Hide Done view, the column count of the LR layout). Prints violations;
exit 1 if any."""
import json
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
G = json.loads((ROOT / "holes-graph.json").read_text(encoding="utf-8"))
status = {n["id"]: n["status"] for n in G["nodes"]}
shown = {i for i, s in status.items() if s not in ("done", "provisional")}
succ = defaultdict(list)
for e in G["edges"]:
    succ[e["from"]].append(e["to"])
pred = defaultdict(set)
for u in shown:
    seen, stack = set(), list(succ[u])
    while stack:
        v = stack.pop()
        if v in seen:
            continue
        seen.add(v)
        if v in shown:
            if v != u:
                pred[v].add(u)
        else:
            stack.extend(succ[v])
bad = []
for v in sorted(shown):
    if status[v] != "blocked":
        continue
    seen, stack, ok = set(), list(pred[v]), False
    while stack and not ok:
        u = stack.pop()
        if u in seen:
            continue
        seen.add(u)
        ok = status[u] == "open"
        stack.extend(pred[u])
    if not ok:
        bad.append(v)
par = {i: i for i in shown}
def find(x):
    while par[x] != x:
        par[x] = par[par[x]]
        x = par[x]
    return x
for v, us in pred.items():
    for u in us:
        par[find(u)] = find(v)
comps = len({find(i) for i in shown})
depth = {}
def col(v):
    """Number of visible nodes on the longest visible path ending at `v` (its LR column)."""
    if v not in depth:
        depth[v] = 0
        depth[v] = 1 + max((col(u) for u in pred[v]), default=0)
    return depth[v]
cols = max((col(v) for v in shown), default=0)
print(f"board view: {cols} visible columns (longest Hide Done path), {len(shown)} shown, "
      f"{comps} components, {len(bad)} gray nodes without a green upstream")
succv = defaultdict(set)
for v, us in pred.items():
    for u in us:
        succv[u].add(v)
height = {}
def ht(v):
    """Number of visible nodes on the longest visible path starting at `v`."""
    if v not in height:
        height[v] = 0
        height[v] = 1 + max((ht(w) for w in succv[v]), default=0)
    return height[v]
left = sorted((v for v in shown if col(v) == 1), key=lambda v: (-ht(v), v))
print("leftmost column (chain length through node):")
for v in left:
    print(f"  {ht(v):3d}  {status[v]:8s} {v}")
for v in bad:
    print("  NO GREEN UPSTREAM:", v)
sys.exit(1 if bad else 0)
