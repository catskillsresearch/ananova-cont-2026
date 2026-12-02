#!/usr/bin/env python3
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
# Released under Apache-2.0 license as described in file LICENSE.
"""Generate WeakPathwiseItoComparator/Challenge.lean: ONE self-contained, Mathlib-only file.

Palomar compiles the Challenge on its own (only Lean core, Mathlib and Mathlib's pinned
dependencies on the search path), requires its whole import closure to be Mathlib, and caps it
at 1000 lines / 100 KiB. So the Challenge cannot import project modules (earlier layout: the
`Challenge/PartNN` modules, rejected by Palomar with "unknown module prefix").

Method.  Walk the constants reachable from the compared theorems' types in the *Solution*
(exactly the closure Comparator fingerprints, see scripts/StrictCompare.lean.in) and keep the
project constants among them: the definitions and structures the statements need. Their source
declarations are copied verbatim, in import order, each module inside its own `section`; every
other declaration of those modules (lemmas, theorems, unused definitions) is dropped. The six
compared theorems (scripts/challenge_statements.lean.in) are appended with `sorry` proofs.
No supporting theorem is ever replaced by a `sorry` stub: it is either copied with its proof
(only if a copied definition reaches it) or left out.

    python3 scripts/gen_challenge.py          # needs a built Solution (lake build)
"""
from __future__ import annotations

import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIB = "WeakPathwiseIto"
OUT = ROOT / "WeakPathwiseItoComparator" / "Challenge.lean"
STATEMENTS = ROOT / "scripts" / "challenge_statements.lean.in"
RANGES_TEMPLATE = ROOT / "scripts" / "ClosureRanges.lean.in"
CHALLENGE_LINE_LIMIT = 1000
CHALLENGE_BYTE_LIMIT = 100 * 1024
# Modules whose compared theorems are stated in STATEMENTS instead of being copied.
STATEMENT_MODULES = {"Main.Theorem51", "Main.Theorem52", "Main.Proposition53"}
HEADER_OPENS = ["open MeasureTheory Filter Topology Set",
                "open scoped ENNReal NNReal RealInnerProductSpace"]
RESET = "run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}"
DECL_WORDS = {
    "theorem", "lemma", "def", "abbrev", "structure", "inductive", "class", "instance",
    "example", "opaque", "axiom", "noncomputable", "private", "protected", "unsafe", "partial",
    "irreducible_def", "macro", "macro_rules", "notation", "infix", "infixl", "infixr",
    "prefix", "postfix", "syntax", "elab", "initialize",
}
STRUCT_WORDS = {
    "namespace", "end", "section", "variable", "open", "set_option", "universe", "omit",
    "include", "attribute", "local", "scoped", "export", "public", "meta", "import", "module",
}
START_WORDS = DECL_WORDS | STRUCT_WORDS


def closure_ranges() -> dict[str, list[tuple[str, int, int]]]:
    """module -> [(name, startLine, endLine)] for the project constants the statements reach."""
    text = RANGES_TEMPLATE.read_text(encoding="utf-8")
    import json
    cfg = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    targets = ", ".join("`" + n for n in cfg["theorem_names"])
    text = text.replace("@@MODULE@@", cfg["solution_module"]).replace("@@TARGETS@@", targets)
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp) / "Ranges.lean"
        f.write_text(text, encoding="utf-8")
        res = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True,
                             text=True)
    if res.returncode != 0:
        raise SystemExit(res.stdout + res.stderr)
    out: dict[str, list[tuple[str, int, int]]] = {}
    for ln in res.stdout.splitlines():
        parts = ln.split("\t")
        if len(parts) != 4:
            continue
        name, _kind, mod, rng = parts
        if not mod.startswith(LIB + "."):
            raise SystemExit(f"Challenge would need a non-Mathlib module: {mod} ({name})")
        mod = mod[len(LIB) + 1:]
        if rng == "-":
            continue
        a, b = rng.split("-")
        out.setdefault(mod, []).append((name, int(a), int(b)))
    return out


def module_imports(mod: str) -> list[str]:
    text = (ROOT / LIB / (mod.replace(".", "/") + ".lean")).read_text(encoding="utf-8")
    return re.findall(r"^public import " + LIB + r"\.([A-Za-z0-9_.]+)\s*$", text, re.M)


def import_order(needed: set[str]) -> list[str]:
    order: list[str] = []
    seen: set[str] = set()

    def visit(m: str) -> None:
        if m in seen:
            return
        seen.add(m)
        for d in module_imports(m):
            visit(d)
        if m in needed:
            order.append(m)

    for m in sorted(needed):
        visit(m)
    return order


def first_word(chunk: list[str]) -> str:
    """First token of the command in `chunk`, skipping docstrings and attribute lines."""
    text = "\n".join(chunk)
    i = 0
    while True:
        m = re.match(r"\s+", text[i:])
        if m:
            i += m.end()
        if text.startswith("/-", i):
            depth, j = 0, i
            while j < len(text):
                if text.startswith("/-", j):
                    depth += 1
                    j += 2
                elif text.startswith("-/", j):
                    depth -= 1
                    j += 2
                    if depth == 0:
                        break
                else:
                    j += 1
            if text.startswith("/-!", i):
                return "/-!"
            i = j
            continue
        if text.startswith("--", i):
            i = text.find("\n", i) if "\n" in text[i:] else len(text)
            continue
        mi = re.match(r"(?:open|set_option)\b[^\n]*\bin[ \t]*\n", text[i:])
        if mi:
            i += mi.end()
            continue
        if text.startswith("@[", i):
            depth, j = 0, i + 1
            while j < len(text):
                depth += text[j] == "["
                depth -= text[j] == "]"
                j += 1
                if depth == 0:
                    break
            i = j
            continue
        break
    m = re.match(r"[A-Za-z_#]+", text[i:])
    return m.group(0) if m else ""


def split_commands(lines: list[str]) -> list[tuple[int, int]]:
    """Top-level command line spans (1-based inclusive) of a module body."""
    starts: list[int] = []
    depth = 0
    for idx, line in enumerate(lines):
        if depth == 0 and line and not line[0].isspace():
            tok = re.match(r"(/-!|/--|/-|@\[|[A-Za-z_#]+)", line)
            if tok and (tok.group(1) in ("/-!", "/--", "/-", "@[") or tok.group(1) in START_WORDS):
                starts.append(idx)
        j = 0
        while j < len(line):
            if line.startswith("/-", j):
                depth += 1
                j += 2
            elif line.startswith("-/", j) and depth > 0:
                depth -= 1
                j += 2
            elif depth == 0 and line.startswith("--", j):
                break
            else:
                j += 1
    spans = []
    for a, b in zip(starts, starts[1:] + [len(lines)]):
        spans.append((a, b))
    # attach a pure docstring / attribute prefix to the following command
    merged: list[tuple[int, int]] = []
    pending: int | None = None
    for a, b in spans:
        chunk = lines[a:b]
        text = "\n".join(chunk).strip()
        prefix_only = (text.startswith("/--") and text.endswith("-/") and text.count("/-") == 1) \
            or (text.startswith("@[") and text.endswith("]")) \
            or (re.match(r"(?:open|set_option)\b", text) and text.count("\n") == 0
                and text.endswith(" in"))
        if prefix_only:
            pending = a if pending is None else pending
            continue
        merged.append((a if pending is None else pending, b))
        pending = None
    return merged


def module_block(mod: str, ranges: list[tuple[str, int, int]]) -> str:
    path = ROOT / LIB / (mod.replace(".", "/") + ".lean")
    lines = path.read_text(encoding="utf-8").splitlines()
    ns = next(i for i, l in enumerate(lines) if l.strip() == f"namespace {LIB}")
    end = max(i for i, l in enumerate(lines) if l.strip() == f"end {LIB}")
    opens = [l for l in lines[:ns] if re.match(r"^open\b", l)]
    body = lines[ns + 1:end]
    off = ns + 2  # line number (1-based) of body[0]
    out: list[str] = []
    for a, b in split_commands(body):
        chunk = body[a:b]
        w = first_word(chunk)
        if w == "/-!":
            continue
        if w in DECL_WORDS and not (w == "noncomputable" and chunk and
                                   "section" in " ".join(chunk).split("\n")[0]):
            lo, hi = a + off, b + off - 1
            if not any(s <= hi and e >= lo for _, s, e in ranges):
                continue
        elif w == "attribute":
            continue
        out.extend(chunk)
    text = "\n".join(out).strip("\n")
    text = re.sub(r"\n{3,}", "\n\n", text)
    # drop namespaces that lost all their content
    prev = None
    while prev != text:
        prev = text
        text = re.sub(r"^namespace ([A-Za-z0-9_.]+)\n\s*(?:variable[^\n]*\n\s*)*end \1\n", "",
                      text, flags=re.M)
    text = re.sub(r"\n{3,}", "\n\n", text).strip("\n")
    if not text:
        return ""
    extra_opens = [o for o in opens if o not in HEADER_OPENS]
    has_state = extra_opens or re.search(
        r"^(variable|set_option|omit|include|universe|open)\b", text, re.M)
    need_reset = True  # auxiliary-lemma cache must be empty at every library-module boundary
    pre = (RESET + "\n\n") if need_reset else ""
    pre += ("\n".join(extra_opens) + "\n\n") if extra_opens else ""
    if has_state or need_reset:
        text = f"section\n\n{pre}{text}\n\nend"
    return f"-- {LIB}/{mod.replace('.', '/')}.lean\n{text}\n"


HEADER = """/-
Copyright (c) 2026 Lars Warren Ericson
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
meta import Lean.Meta.Tactic.AuxLemma

/-!
# Palomar Challenge (generated by `scripts/gen_challenge.py`; do not edit)

Statement of record, importing Mathlib only, for A. Ananova and R. Cont, *A pathwise Ito formula
for weakly differentiable functions*, arXiv:2608.07365v2. It states the six compared theorems
listed in `comparator.json` with `sorry` proofs; `Solution.lean` supplies the proofs from the
`WeakPathwiseIto/` library. Above the theorems are exactly the definitions and structures
their statements reach (Section 2.2 notions: partitions, quadratic variation, occupation
densities, the Sobolev spaces, the canonical Wiener space and Brownian polar sets, the pathwise
integral and covariation, the Itô integral), copied verbatim from the library in import order,
one `section` per library file. No lemma or theorem is replaced by a stub; the library's
supporting theorems are not part of the statement and are not copied.

Lean caches auxiliary `_proof_N` lemmas per file (`Lean.Meta.mkAuxLemma`), so each library
file's block starts by clearing that cache: the Challenge then regenerates exactly the
auxiliary lemmas of the per-module library build.
-/

@[expose] public section

set_option warn.sorry false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

"""


def wrap_docstrings(text: str, width: int = 100) -> str:
    """Rewrap over-long lines inside docstrings (comments only: no constant changes)."""
    out: list[str] = []
    in_doc = False
    for line in text.split("\n"):
        if line.lstrip().startswith("/--"):
            in_doc = True
        if in_doc and len(line) > width:
            indent = re.match(r"\s*", line).group(0)
            while len(line) > width:
                cut = line.rfind(" ", 0, width)
                out.append(line[:cut])
                line = indent + line[cut + 1:]
        out.append(line)
        if in_doc and line.rstrip().endswith("-/"):
            in_doc = False
    return "\n".join(out)


def main() -> None:
    rng = closure_ranges()
    needed = set(rng) - STATEMENT_MODULES
    parts = [HEADER + f"namespace {LIB}\n"]
    for mod in import_order(needed):
        blk = module_block(mod, rng[mod])
        if blk:
            parts.append(blk)
    parts.append("-- The compared theorems (comparator.json), proved in Solution.lean\nsection\n\n"
                 + STATEMENTS.read_text(encoding="utf-8") + "\nend\n")
    parts.append(f"end {LIB}\n")
    text = "\n".join(parts)
    text = re.sub(r"\n{3,}", "\n\n", text)
    text = wrap_docstrings(text)
    OUT.write_text(text, encoding="utf-8")
    n, b = text.count("\n") + 1, len(text.encode("utf-8"))
    print(f"wrote {OUT.relative_to(ROOT)}: {n} lines, {b} bytes")
    if n >= CHALLENGE_LINE_LIMIT or b >= CHALLENGE_BYTE_LIMIT:
        raise SystemExit("Challenge exceeds Palomar's 1000-line / 100 KiB limit")


if __name__ == "__main__":
    main()
