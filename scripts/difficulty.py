#!/usr/bin/env python3
"""Quick heuristic difficulty ranking of unfinished subgoals (no proving, no Lean runs).

Each open or blocked subgoal gets a 0–100 score from cheap static features of its Lean statement
and docstring, and a tier T1 (trivial) … T5 (major theorem):

  score = 10 (base)
        + length   min(30, tokens / 6)          statement size
        + binders  min(15, 1.5 · #∀∃∑∫⨆⨅⋃fun)   quantifier / binder load
        + uses     min(20, 4 · #cited subgoals)  how many other subgoals it assembles
        + heavy    30 if it names a big theorem (BDG, Fukushima, Riesz, Hausdorff, …),
                   +10 more if the docstring cites a reference ([AM71], [Fuk93], …) or says
                   "standard"; +10 for an assembly step ("assembly", "proof")
        − light    15 if it looks like bookkeeping (coord, mono, congr, measurable, a.e.
                   transfer, linearity, monotonicity, subsequence, trivial cases)
  clamped to [0, 100].  Tiers: T1 < 20 ≤ T2 < 35 ≤ T3 < 55 ≤ T4 < 75 ≤ T5.

It is a guess for ordering work, not a measure of proof length.  No `exact?` probe is run
(loading Mathlib per file would exceed the time budget).

Run by scripts/build_holes.py (which annotates the board and writes difficulty.json and
DIFFICULTY.md); `python3 scripts/difficulty.py` runs build_holes.
"""

from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT_JSON = ROOT / "difficulty.json"
OUT_MD = ROOT / "DIFFICULTY.md"

HEAVY = [
    "BDG", "Burkholder", "Doob", "Fukushima", "Calder", "Riesz", "Marcinkiewicz", "Hausdorff",
    "Lebesgue differentiation", "Gagliardo", "interpolation", "quadratic variation", "AM71",
    "Adams", "BH93", "Stein", "Sobolev embedding", "Di Nezza", "Markov property",
    "equilibrium", "capacitab", "Hardy–Littlewood", "Hardy-Littlewood", "Fourier", "multiplier",
    "Mikhlin", "Gagliardo–Nirenberg", "Gagliardo-Nirenberg", "Itô integral", "local property",
    "Borel–Cantelli", "Borel-Cantelli", "weak (1,1)", "weak type", "duality", "Theorem 5.2's construction",
    "Kolmogorov", "Lévy", "transition density", "Gaussian law", "estimate (3", "estimate (4",
    "joint density", "Tonelli and the Gaussian",
]
CITE_RE = re.compile(r"\[(AM71|Fuk93|BH93|Ste70|Boj06|FPS95|FP00|DNPV|AH)[^\]]*\]|standard", re.I)
ASSEMBLY_RE = re.compile(r"assembly|same statement as", re.I)
LIGHT_NAME_RE = re.compile(r"^measurable_|_mono$|^mono$|congr|coord|apply|_nonneg$|of_nonpos|_comm$|"
                           r"_symm$|_def$|_eq_inner|strictMono|subseq|_props$|_of_le_one|_toReal$|"
                           r"indicator|of_feasible", re.I)
LIGHT_DOC_RE = re.compile(r"trivial|bookkeeping|monoton|a\.e\. class|only on the a\.e|linearity|"
                          r"by definition|definitional|sphere .*null|is null|stopping twice|"
                          r"homogeneity|feasible|subsequence|rewrite|unfold", re.I)
BINDER_RE = re.compile(r"∀|∃|∑|∫|⨆|⨅|⋃|⋂|\bfun\b|∏")
TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*|[^\sA-Za-z0-9_]")


def statement(file: Path, name: str) -> str:
    try:
        s = file.read_text(encoding="utf-8")
    except OSError:
        return ""
    short = name.split(".")[-1]
    for nm in (name, short):
        m = re.search(r"^(?:theorem|lemma|def|noncomputable def|instance) " + re.escape(nm) + r"\b", s, re.M)
        if m:
            rest = s[m.start():]
            k = rest.find(":=")
            return rest[: k if k >= 0 else 2000]
    return ""


def tier(score: float) -> str:
    return "T1" if score < 20 else "T2" if score < 35 else "T3" if score < 55 else "T4" if score < 75 else "T5"


TIER_NAME = {"T1": "trivial", "T2": "easy", "T3": "medium", "T4": "hard", "T5": "major theorem"}


def score_node(n, n_uses: int):
    name = n["id"].split("::", 1)[1]
    st = statement(ROOT / n["file"], name)
    doc = n.get("doc", "") or ""
    toks = len(TOKEN_RE.findall(st))
    binders = len(BINDER_RE.findall(st))
    length = min(30.0, toks / 6)
    bind = min(15.0, 1.5 * binders)
    uses = min(20.0, 4.0 * n_uses)
    text = doc + " " + name
    heavy_hits = [k for k in HEAVY if k.lower() in text.lower()]
    heavy = 30.0 if heavy_hits else 0.0
    cite = bool(CITE_RE.search(doc))
    if cite:
        heavy += 10
    assembly = bool(ASSEMBLY_RE.search(doc)) or name.split(".")[-1] in ("proof",) or name.endswith("_proof")
    if assembly:
        heavy += 10
    light = 15.0 if (LIGHT_NAME_RE.search(name.split(".")[-1]) or LIGHT_DOC_RE.search(doc)) else 0.0
    sc = max(0.0, min(100.0, 10 + length + bind + uses + heavy - light))
    why = [f"{toks} tokens", f"{binders} binders", f"cites {n_uses}"]
    if heavy_hits:
        why.append("heavy: " + ", ".join(heavy_hits[:3]))
    if cite:
        why.append("cites literature/standard")
    if assembly:
        why.append("assembly step")
    if light:
        why.append("looks like bookkeeping")
    t = tier(sc)
    return {"score": round(sc, 1), "tier": t, "tierName": TIER_NAME[t], "reason": "; ".join(why),
            "features": {"tokens": toks, "binders": binders, "uses": n_uses,
                         "heavy": heavy_hits, "cite": cite, "assembly": assembly, "light": bool(light)}}


def annotate(data) -> dict:
    uses_in: dict[str, set] = {}
    for e in data["edges"]:
        if e.get("kind") == "uses":
            uses_in.setdefault(e["to"], set()).add(e["from"])
    ranked = {"open": [], "blocked": []}
    for n in data["nodes"]:
        if n["kind"] != "subgoal" or n["status"] == "done":
            continue
        d = score_node(n, len(uses_in.get(n["id"], ())))
        n["difficulty"] = d
        ranked[n["status"]].append({"id": n["id"], **d, "paper": n.get("paper", "")})
    for k in ranked:
        ranked[k].sort(key=lambda r: (r["score"], r["id"]))
    counts = {k: {t: sum(1 for r in v if r["tier"] == t) for t in ("T1", "T2", "T3", "T4", "T5")}
              for k, v in ranked.items()}
    out = {"updated": data.get("updated"), "formula": __doc__.split("It is a guess")[0].strip(),
           "counts": counts, "open": ranked["open"], "blocked": ranked["blocked"]}
    OUT_JSON.write_text(json.dumps(out, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    write_md(out)
    data["difficultyCounts"] = counts
    return out


def write_md(out):
    L = ["# Difficulty ranking (heuristic)", "",
         f"Updated {out['updated']}. Generated by `scripts/difficulty.py` (run from "
         "`scripts/build_holes.py`). A rough guess for ordering work, not a proof-length measure.", "",
         "**How to read it:** lower score = probably easier. Tiers: **T1** trivial (<20), **T2** easy "
         "(20–35), **T3** medium (35–55), **T4** hard (55–75), **T5** major theorem (≥75). "
         "*Open* items can be proved now (everything they cite is done); *blocked* items wait on "
         "subgoals they cite.", "",
         "**Score** = 10 + size (≤30, tokens/6) + binders (≤15) + cited subgoals (≤20, 4 each) + heavy "
         "theory (30, +10 literature/standard, +10 assembly) − bookkeeping (15), clamped to 0–100.", ""]
    for k in ("open", "blocked"):
        c = out["counts"][k]
        L += [f"## {k.capitalize()} subgoals, easiest first ({len(out[k])}; "
              + ", ".join(f"{t}: {c[t]}" for t in c) + ")", "",
              "| # | score | tier | subgoal | why |", "|---|---|---|---|---|"]
        for i, r in enumerate(out[k], 1):
            L.append(f"| {i} | {r['score']} | {r['tier']} | `{r['id']}` | {r['reason']} |")
        L.append("")
    OUT_MD.write_text("\n".join(L), encoding="utf-8")


if __name__ == "__main__":
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import build_holes
    build_holes.main()
