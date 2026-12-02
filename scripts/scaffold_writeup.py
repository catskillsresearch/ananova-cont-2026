#!/usr/bin/env python3
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
"""Scaffold the WeakPathwiseIto writeup tree: one Markdown leaf per Lean module.

Layout::

  WeakPathwiseIto.md                 root: title + chapter list
  Writeup/Abstract.md, Introduction.md
  Writeup/{Preliminaries,Section21,Section22,Section3,Section4,Section5,Appendix}.md
  Writeup/{Section}.svg / .dot       import graph of that section's modules
  Writeup/WeakPathwiseIto.svg / .dot cross-section import graph
  Writeup/{Section}/{Leaf}.md        one leaf per Lean module

Usage (repo root)::

    python3 scripts/scaffold_writeup.py
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = ROOT / "WeakPathwiseIto"
WRITEUP = ROOT / "Writeup"
GITHUB = "https://github.com/catskillsresearch/ananova-cont-2026/blob/main/"
SOURCE_LABEL = "Ananova–Cont (arXiv:2608.07365v2)"

sys.path.insert(0, str(Path(__file__).resolve().parent))
from writeup_paper_boxes import PAPER_BOXES, MODULE_TITLES, SECTION_BLURBS, ALIGNMENT  # noqa: E402

SECTION_IDS = [
    "Preliminaries",
    "Section21",
    "Section22",
    "Section3",
    "Section4",
    "Section5",
    "Appendix",
]

SECTION_TITLES = {
    "Preliminaries": "Preliminaries",
    "Section21": "Ananova–Cont §2.1 Sobolev spaces",
    "Section22": "Ananova–Cont §2.2 Bessel potentials, capacity and polar sets",
    "Section3": "Ananova–Cont §3 Smooth change of variable",
    "Section4": "Ananova–Cont §4 Occupation measures and the path-dependent Sobolev space",
    "Section5": "Ananova–Cont §5 Main results",
    "Appendix": "Appendices A–B",
}

FOLDER_SECTION = {
    "Basic": "Preliminaries",
    "Sobolev": "Section21",
    "Bessel": "Section22",
    "Smooth": "Section3",
    "Occupation": "Section4",
    "Main": "Section5",
    "Appendix": "Appendix",
}

LEAN_IMPORT_RE = re.compile(
    r"^\s*(?:public\s+)?import\s+WeakPathwiseIto(?:\.(\S+))?",
    re.M,
)
DECL_RE = re.compile(
    r"(?P<doc>(?:/--[\s\S]*?--/\s*)?)"
    r"(?P<mods>(?:(?:private|protected|noncomputable|public|scoped|local)\s+)*)"
    r"(?P<kind>theorem|lemma|def|structure|class|abbrev|inductive|instance|opaque)\s+"
    r"(?P<name>[A-Za-z0-9_'.]+)",
    re.M,
)

GREEN_DIV = (
    '<div class="sourcequote" style="border:1px solid #2f7d57; background:#eef7f1; '
    'border-radius:4px; padding:0.1em 0.9em; margin:0.7em 0;">'
)


def all_modules() -> list[str]:
    mods = sorted(
        str(p.relative_to(LEAN_DIR).with_suffix(""))
        for p in LEAN_DIR.rglob("*.lean")
    )
    return mods


def section_of(mod: str) -> str:
    if mod == "ROOT":
        return "Preliminaries"
    folder = mod.split("/")[0]
    if folder not in FOLDER_SECTION:
        raise SystemExit(f"{mod}.lean has no writeup section")
    return FOLDER_SECTION[folder]


def leaf_name(mod: str) -> str:
    if mod == "ROOT":
        return "LibraryRoot"
    parts = mod.split("/")
    return "_".join(parts[1:]) if len(parts) > 1 else parts[0]


def lean_path(mod: str) -> Path:
    if mod == "ROOT":
        return ROOT / "WeakPathwiseIto.lean"
    return LEAN_DIR / f"{mod}.lean"


def lean_rel(mod: str) -> str:
    if mod == "ROOT":
        return "WeakPathwiseIto.lean"
    return f"WeakPathwiseIto/{mod}.lean"


def lean_text(mod: str) -> str:
    return lean_path(mod).read_text(encoding="utf-8")


def lean_sha(mod: str) -> str:
    return hashlib.sha256(lean_path(mod).read_bytes()).hexdigest()


def imports_of(mod: str) -> list[str]:
    text = lean_text(mod)
    out: list[str] = []
    for m in LEAN_IMPORT_RE.findall(text):
        if not m:
            out.append("ROOT")
        else:
            out.append(m.replace(".", "/"))
    return out


def topo_order(mods: list[str]) -> list[str]:
    mset = set(mods)
    done: list[str] = []
    seen: set[str] = set()

    def visit(m: str) -> None:
        if m in seen:
            return
        seen.add(m)
        for d in sorted(imports_of(m)):
            if d in mset:
                visit(d)
        done.append(m)

    for m in sorted(mods):
        visit(m)
    return done


def module_doc(text: str) -> str:
    bodies = list(re.finditer(r"/-[-!]?\s*(.*?)-/", text, re.S))
    for i, m in enumerate(bodies):
        body = re.sub(r"\s+", " ", m.group(1)).strip()
        if body.lower().startswith("copyright"):
            continue
        if body.startswith("**Subgoal**"):
            continue
        return body
    return ""


def decls_of(text: str) -> list[dict]:
    out = []
    for m in DECL_RE.finditer(text):
        name = m.group("name")
        doc = re.sub(
            r"\s+", " ", (m.group("doc") or "").replace("/--", "").replace("-/", "")
        ).strip()
        out.append({"kind": m.group("kind"), "name": name, "doc": doc})
    return out


def pretty_title(mod: str) -> str:
    if mod in MODULE_TITLES:
        return MODULE_TITLES[mod]
    if mod == "ROOT":
        return "Library root"
    return re.sub(r"(?<!^)(?=[A-Z])", " ", mod.split("/")[-1]).strip()


def undouble_tex(s: str) -> str:
    """Paper-box raw strings doubled TeX backslashes; Markdown math wants one."""
    return s.replace('\\\\', '\\')


def format_math(boxes: list[dict]) -> str:
    parts = []
    for b in boxes:
        ref = b.get("ref", "").strip()
        page = b.get("page")
        if page and ref:
            loc = f"arXiv p. {page}, {ref}"
        elif page:
            loc = f"arXiv p. {page}"
        else:
            loc = ref or "paper"
        parts.append(
            f"{GREEN_DIV}\n\n**{SOURCE_LABEL}, {loc} (AI paraphrase)**\n\n"
            f"{undouble_tex(b['text']).strip()}\n\n</div>\n"
        )
    return "\n".join(parts)


def english_of(mod: str, text: str) -> str:
    parts = [
        "The following is an AI-generated mathematical-English account of "
        "every declaration in this Lean module, written from the Lean source "
        "and its docstrings.\n"
    ]
    doc = module_doc(text)
    if doc:
        parts.append(doc + "\n")
    note = ALIGNMENT.get(mod)
    if note:
        parts.append("**Alignment notes.** " + note.strip() + "\n")
    decls = decls_of(text)
    if not decls:
        parts.append(
            "This file introduces no additional mathematical declarations "
            "(it is an import barrel or a thin wrapper).\n"
        )
    kind_map = {
        "def": "Definition",
        "abbrev": "Abbreviation",
        "structure": "Structure",
        "class": "Class",
        "inductive": "Inductive type",
        "theorem": "Theorem",
        "lemma": "Lemma",
        "instance": "Instance",
        "opaque": "Opaque definition",
    }
    for d in decls:
        kind = kind_map.get(d["kind"], d["kind"].capitalize())
        if d["doc"]:
            parts.append(f"**{kind}** (`{d['name']}`). {d['doc']}\n")
        else:
            parts.append(
                f"**{kind}** (`{d['name']}`). Stated and proved in Lean; "
                "see the source listing below.\n"
            )
    return "\n".join(parts)


def summary_of(mod: str, text: str) -> str:
    doc = module_doc(text)
    if doc:
        # First sentence-ish
        s = re.split(r"(?<=\.)\s", doc, maxsplit=1)[0].strip()
        if not s.endswith("."):
            s += "."
        return s + "\n"
    n = len(decls_of(text))
    return (
        f"Lean module `{lean_rel(mod)}` supporting the formalization "
        f"({n} declarations).\n"
    )


def write_leaf(sec: str, mod: str) -> str:
    leaf = leaf_name(mod)
    out = WRITEUP / sec
    out.mkdir(parents=True, exist_ok=True)
    text = lean_text(mod)
    title = pretty_title(mod)
    boxes = PAPER_BOXES.get(mod, [])
    math = out / f"{leaf}_math.txt"
    if boxes:
        math.write_text(format_math(boxes), encoding="utf-8")
    elif math.exists():
        math.unlink()
    (out / f"{leaf}_aisummary.txt").write_text(summary_of(mod, text), encoding="utf-8")
    (out / f"{leaf}_ailean.txt").write_text(english_of(mod, text), encoding="utf-8")
    rel = lean_rel(mod)
    depth = "../" * 2
    lines = [f"# {title}", ""]
    if math.exists():
        lines += [f'@import "{leaf}_math.txt" {{code_block=false}}', ""]
    lines += [
        f'@import "{leaf}_aisummary.txt" {{code_block=false}}',
        "",
        f'@import "{leaf}_ailean.txt" {{code_block=false}}',
        "",
        f"**[{rel}]({GITHUB}{rel})**",
        "",
        f'@import "{depth}{rel}"',
        "",
    ]
    (out / f"{leaf}.md").write_text("\n".join(lines), encoding="utf-8")
    return title


def _dot_escape(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


def _dot_label(s: str, width: int = 28) -> str:
    words = s.split()
    lines: list[str] = []
    cur = ""
    for w in words:
        trial = f"{cur} {w}".strip()
        if len(trial) <= width:
            cur = trial
        else:
            if cur:
                lines.append(cur)
            cur = w
    if cur:
        lines.append(cur)
    return "\\n".join(_dot_escape(line) for line in lines) if lines else _dot_escape(s)


def build_section_svg(sec: str, mods: list[str], titles: dict[str, str]) -> None:
    mods = [m for m in mods if m != "ROOT"]
    mset = set(mods)
    lines = [
        f"digraph {sec} {{",
        '  graph [rankdir=TD, bgcolor="white", pad="0.15", nodesep="0.22",',
        '         ranksep="0.40", pack=true, packmode="array_u2", size="8.2,9.5!"];',
        '  node [shape=box, style="rounded,filled", fillcolor="#ecfdf5",',
        '        color="#047857", fontname="Helvetica", fontsize=9,',
        '        fontcolor="#064e3b", margin="0.10,0.06", width=2.2];',
        '  edge [color="#64748b", arrowsize=0.6];',
        "",
    ]
    for m in mods:
        lines.append(
            f'  "{m}" [label="{_dot_label(titles[m])}", '
            f'URL="{sec}/{leaf_name(m)}.md", tooltip="{lean_rel(m)}"];'
        )
    lines.append("")
    for m in mods:
        for d in sorted(set(imports_of(m))):
            if d in mset and d != m:
                lines.append(f'  "{d}" -> "{m}";')
    lines.append("}")
    dot = WRITEUP / f"{sec}.dot"
    svg = WRITEUP / f"{sec}.svg"
    dot.write_text("\n".join(lines) + "\n", encoding="utf-8")
    try:
        subprocess.run(["dot", "-Tsvg", "-o", str(svg), str(dot)], check=True)
    except (FileNotFoundError, subprocess.CalledProcessError) as e:
        print(f"  warn: could not build {svg.name}: {e}", file=sys.stderr)


def write_barrel(sec: str, mods: list[str], titles: dict[str, str]) -> None:
    title = SECTION_TITLES[sec]
    lines = [f"# {title}", ""]
    blurb = SECTION_BLURBS.get(sec, "")
    if blurb:
        lines += [undouble_tex(blurb).strip(), ""]
    cap = f"Module dependencies within {title}"
    lines += [
        f'@import "{sec}.svg" {{code_block=false, caption="{cap}"}}',
        "",
        "Subsections follow Lean import order; labels are mathematical English.",
        "",
    ]
    for m in mods:
        lines.append(f"- [{titles[m]}]({sec}/{leaf_name(m)}.md)")
    lines.append("")
    (WRITEUP / f"{sec}.md").write_text("\n".join(lines), encoding="utf-8")


def reaches_without(edges: set[tuple[str, str]], src: str, dst: str, forbidden: tuple[str, str]) -> bool:
    """True if there is a path src ~> dst that does not use the edge `forbidden`."""
    succ: dict[str, set[str]] = defaultdict(set)
    for a, b in edges:
        if (a, b) != forbidden:
            succ[a].add(b)
    seen = {src}
    stack = [src]
    while stack:
        x = stack.pop()
        for y in succ[x]:
            if y == dst:
                return True
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return False


def transitive_reduction(edges: set[tuple[str, str]]) -> set[tuple[str, str]]:
    keep = set(edges)
    for a, b in list(edges):
        if reaches_without(edges, a, b, (a, b)):
            keep.discard((a, b))
    return keep


def build_overview_svg(by_sec: dict[str, list[str]]) -> None:
    mod_to_sec = {}
    for sec, mods in by_sec.items():
        for m in mods:
            if m == "ROOT":
                continue
            mod_to_sec[m] = sec
    # Paper-order ranks used only to drop a handful of *reverse* imports
    # (e.g. a §2.1 file importing a §4 helper) so the overview stays a DAG
    # that fits the page and matches the paper's dependency order. Those
    # reverse imports still appear in the per-section module graphs.
    rank = {
        "Preliminaries": 0,
        "Section21": 1,
        "Section22": 2,
        "Section3": 1,
        "Section4": 3,
        "Appendix": 4,
        "Section5": 5,
    }
    raw: set[tuple[str, str]] = set()
    for sec, mods in by_sec.items():
        for m in mods:
            if m == "ROOT":
                continue
            for d in imports_of(m):
                if d in mod_to_sec and mod_to_sec[d] != sec:
                    src, dst = mod_to_sec[d], sec
                    if rank[src] <= rank[dst]:
                        raw.add((src, dst))
    edges = transitive_reduction(raw)
    # Keep the paper's main spine visible (otherwise §4 → §5 is only
    # implied through the Appendix and disappears from the drawing).
    if ("Section4", "Section5") in raw:
        edges.add(("Section4", "Section5"))
    labels = {
        "Preliminaries": "Preliminaries",
        "Section21": "§2.1 Sobolev",
        "Section22": "§2.2 Bessel / polar",
        "Section3": "§3 Smooth change of variable",
        "Section4": "§4 Occupation / pathwise Sobolev",
        "Section5": "§5 Main results",
        "Appendix": "Appendices A–B",
    }
    lines = [
        "digraph WeakPathwiseIto {",
        '  graph [rankdir=TD, bgcolor="white", pad="0.2", nodesep="0.35",',
        '         ranksep="0.45", size="8.2,9.5!"];',
        '  node [shape=box, style="rounded,filled", fillcolor="#dbeafe",',
        '        color="#1e40af", fontname="Helvetica", fontsize=11,',
        '        fontcolor="#0f172a", margin="0.14,0.10"];',
        '  edge [color="#64748b", arrowsize=0.7];',
        "",
    ]
    for sec in SECTION_IDS:
        lines.append(
            f'  "{sec}" [label="{_dot_label(labels[sec], width=24)}", '
            f'URL="{sec}.md"];'
        )
    lines.append("")
    for a, b in sorted(edges):
        lines.append(f'  "{a}" -> "{b}";')
    lines.append("}")
    dot = WRITEUP / "WeakPathwiseIto.dot"
    svg = WRITEUP / "WeakPathwiseIto.svg"
    dot.write_text("\n".join(lines) + "\n", encoding="utf-8")
    subprocess.run(["dot", "-Tsvg", "-o", str(svg), str(dot)], check=True)
    print(f"overview: {len(raw)} cross-section edges, {len(edges)} after reduction")


def main() -> int:
    WRITEUP.mkdir(parents=True, exist_ok=True)
    mods = all_modules() + ["ROOT"]
    by_sec: dict[str, list[str]] = {s: [] for s in SECTION_IDS}
    for mod in mods:
        if not lean_path(mod).is_file():
            print(f"missing {mod}", file=sys.stderr)
            continue
        by_sec[section_of(mod)].append(mod)
    total = 0
    all_titles: dict[str, str] = {}
    for sec in SECTION_IDS:
        ordered = topo_order(by_sec[sec])
        titles = {m: write_leaf(sec, m) for m in ordered}
        all_titles.update(titles)
        write_barrel(sec, ordered, titles)
        build_section_svg(sec, ordered, titles)
        total += len(ordered)
        print(f"{sec}: {len(ordered)} modules")
    build_overview_svg(by_sec)
    print(f"scaffolded {total} leaves")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
