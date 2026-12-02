#!/usr/bin/env bash
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
# Flatten WeakPathwiseIto.md → arxiv.md → arxiv.tex → WeakPathwiseIto.pdf
# (Lean-highlighted), following the ContinuousFOL writeup pipeline.
set -euo pipefail
cd "$(dirname "$0")/.."

TEX="arxiv.tex"
PDF="arxiv.pdf"
OUT="WeakPathwiseIto.pdf"

echo "==> Scaffolding Writeup/ leaves, section SVGs and the section-dependency graph"
python3 scripts/scaffold_writeup.py

echo "==> Flattening WeakPathwiseIto.md note tree (inline Lean, AI prose on)"
python3 scripts/compile_md_tree.py --md-only --lean=inline --ai-prose --root WeakPathwiseIto.md

echo "==> Preparing arxiv_with_code.md"
cp -f arxiv.md arxiv_with_code.md

echo "==> Building arxiv.tex + lean-listings/ + figures/"
python3 scripts/build_arxiv_tex.py

echo "==> Compiling PDF (pdfLaTeX + BibTeX via latexmk)"
command -v bibtex >/dev/null || { echo "BibTeX is required" >&2; exit 1; }
test -s references.bib || { echo "Missing references.bib" >&2; exit 1; }
latexmk -C "$TEX" >/dev/null 2>&1 || true
rm -f arxiv.aux arxiv.out arxiv.toc arxiv.bbl arxiv.blg arxiv.lof
latexmk -pdf -bibtex \
  -pdflatex="pdflatex -interaction=nonstopmode -halt-on-error" \
  -interaction=nonstopmode \
  -halt-on-error \
  "$TEX" || {
  echo "latexmk reported errors; tail of log:" >&2
  tail -n 80 arxiv.log >&2 || true
  exit 1
}

test -s arxiv.bbl || { echo "BibTeX produced no bibliography" >&2; exit 1; }
if grep -Eq 'Citation .* undefined|There were undefined citations|There were undefined references' arxiv.log; then
  echo "Unresolved references/citations: see arxiv.log" >&2
  exit 1
fi

echo "wrote $PDF ($(du -h "$PDF" | cut -f1))"
cp -f "$PDF" "$OUT"
echo "wrote $OUT ($(pdfinfo "$OUT" 2>/dev/null | awk -F: '/Pages/{gsub(/ /,"",$2); print $2}') pages)"
