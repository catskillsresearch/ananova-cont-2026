#!/usr/bin/env python3
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
"""Build the flat Hexagon LaTeX source package ananova-cont-2026-hexagon.zip.

Hexagon compiles an uploaded zip with pdfLaTeX + BibTeX (no shell-escape), wants a
flat archive (no subdirectories, at most 99 files, no file over 4 MB) and timed out
on the edition that printed the Lean listings.  Starting from the generated
arxiv.tex (run scripts/build_pdf.sh first), this script

  * drops every Lean listing: the \\lstinputlisting{lean-listings/...} lines and the
    "Lean 4 source (lines a--b)" labels above the chunks of long files.  Each module
    keeps its bold hyperlink to the .lean file, now pinned to the Palomar Archive
    snapshot commit below;
  * removes the now-unused listings machinery (\\usepackage{listings}, the lstlean
    language, the leanbox style and \\lstset);
  * rewrites the Introduction sentence that said the complete Lean source is
    reproduced, so the Hexagon edition says each module links to its Lean source
    file in the Palomar Archive snapshot instead;
  * rewrites figures/<name>.png to the flat <name>.png;
  * writes hexagon/ananova-cont-2026.tex next to the 9 PNGs and references.bib,
    and zips that directory flat to ananova-cont-2026-hexagon.zip.

arxiv.tex, WeakPathwiseIto.pdf and the Lean sources are not modified.

Usage: python3 scripts/build_hexagon.py
"""
import re
import shutil
import sys
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEX = ROOT / "arxiv.tex"
OUT_DIR = ROOT / "hexagon"
MAIN = "ananova-cont-2026.tex"
ZIP = ROOT / "ananova-cont-2026-hexagon.zip"

ARCHIVE = "https://github.com/PalomarArchive/catskillsresearch--ananova-cont-2026--a46ad9692232"
ARCHIVE_COMMIT = "a6e7a37feee26d0f2d563070c87689a11acff693"
OLD_BLOB = "https://github.com/catskillsresearch/ananova-cont-2026/blob/main/"
NEW_BLOB = f"{ARCHIVE}/blob/{ARCHIVE_COMMIT}/"

FIG_RE = re.compile(r"(\\includegraphics(?:\[[^\]]*\])?\{)figures/([^}]+\.png)\}")
CHUNK_LABEL_RE = re.compile(
    r"^\\noindent\\textcolor\{green!40!black\}\{\\textbf\{Lean 4 source \(lines [^}]*\)\}\}"
    r"\\par\\vspace\{[^}]*\}\n",
    re.M,
)
LISTING_RE = re.compile(r"^\\lstinputlisting\[[^\]]*\]\{lean-listings/module-\d+\.lean\}\n", re.M)
LINK_RE = re.compile(
    r"(\\medskip\\noindent)?\\textbf\{\\href\{" + re.escape(NEW_BLOB) + r"[^}]*\}\{[^}]*\}\}"
    r"(\\\\\*\\nopagebreak)?"
)

OLD_PROSE = (
    "Each subsection has three parts. A green box gives"
)
NEW_PROSE = (
    "Each subsection has two parts. A green box gives"
)
OLD_TAIL = (
    "Last, the complete Lean source is reproduced, with a hyperlink to the file on GitHub "
    "\\cite{gh-ananova-cont-2026}."
)
NEW_TAIL = (
    "Last, a bold hyperlink points to the module's Lean source file in the Palomar Archive "
    "snapshot of the repository at commit \\texttt{" + ARCHIVE_COMMIT[:8] + "} "
    "(\\url{" + ARCHIVE + "/tree/" + ARCHIVE_COMMIT + "}); "
    "the Lean source itself is not printed in this edition."
)


def die(msg: str) -> None:
    sys.exit("build_hexagon: " + msg)


def drop_listings_preamble(tex: str) -> str:
    start = tex.find("% Keyword / tactic / sort colors from the official Lean")
    end_marker = "\\lstset{style=leanbox}\n"
    end = tex.find(end_marker, start)
    if start < 0 or end < 0:
        die("listings preamble block not found")
    tex = tex[:start] + tex[end + len(end_marker) :]
    if tex.count("\\usepackage{listings}\n") != 1:
        die("\\usepackage{listings} not found exactly once")
    return tex.replace("\\usepackage{listings}\n", "")


def main() -> int:
    if not TEX.is_file():
        die("arxiv.tex not found; run scripts/build_pdf.sh first")
    tex = TEX.read_text(encoding="utf-8")

    n_links = tex.count(OLD_BLOB)
    tex = tex.replace(OLD_BLOB, NEW_BLOB)

    tex, n_labels = CHUNK_LABEL_RE.subn("", tex)
    tex, n_lst = LISTING_RE.subn("", tex)

    # The link line no longer needs to be glued to a listing below it.
    tex, n_glue = re.subn(
        r"(\\textbf\{\\href\{" + re.escape(NEW_BLOB) + r"[^}]*\}\{[^}]*\}\})\\\\\*\\nopagebreak",
        r"\1\\par\\smallskip",
        tex,
    )

    tex = drop_listings_preamble(tex)

    for old, new in ((OLD_PROSE, NEW_PROSE), (OLD_TAIL, NEW_TAIL)):
        if tex.count(old) != 1:
            die(f"prose to rewrite not found exactly once: {old[:60]!r}")
        tex = tex.replace(old, new)

    figs: list[str] = []

    def fig(m: re.Match) -> str:
        if m.group(2) not in figs:
            figs.append(m.group(2))
        return m.group(1) + m.group(2) + "}"

    tex, n_fig = FIG_RE.subn(fig, tex)

    for bad in (
        "lean-listings/",
        "figures/",
        "lstinputlisting",
        "lstlisting",
        "Lean 4 source",
        "listings",
        "complete Lean source is reproduced",
        "github.com/catskillsresearch/ananova-cont-2026/blob",
        "\\input{",
        "\\include{",
    ):
        if bad in tex:
            die(f"leftover in Hexagon tex: {bad}")
    if tex.count(NEW_BLOB) != n_links:
        die("file link count changed")

    if OUT_DIR.exists():
        shutil.rmtree(OUT_DIR)
    OUT_DIR.mkdir()
    (OUT_DIR / MAIN).write_text(tex, encoding="utf-8")
    for f in figs:
        shutil.copy2(ROOT / "figures" / f, OUT_DIR / f)
    shutil.copy2(ROOT / "references.bib", OUT_DIR / "references.bib")

    files = sorted(p for p in OUT_DIR.iterdir() if p.is_file())
    if len(files) > 99:
        die(f"{len(files)} files exceeds Hexagon's limit of 99")
    for p in files:
        if p.stat().st_size > 4 * 1024 * 1024:
            die(f"{p.name} is larger than 4 MB")
    with zipfile.ZipFile(ZIP, "w", zipfile.ZIP_DEFLATED) as z:
        for p in files:
            z.write(p, p.name)
    print(
        f"dropped {n_lst} listings and {n_labels} chunk labels; "
        f"retargeted {n_links} file links to the Palomar Archive commit; "
        f"flattened {n_fig} figure references ({len(figs)} PNGs)"
    )
    print(f"wrote {ZIP.relative_to(ROOT)} ({ZIP.stat().st_size} bytes, {len(files)} files)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
