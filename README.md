[![Lean 4](https://img.shields.io/github/actions/workflow/status/catskillsresearch/ananova-cont-2026/build.yml?label=Lean%204)](https://github.com/catskillsresearch/ananova-cont-2026/actions/workflows/build.yml)
[![Palomar](https://img.shields.io/badge/Palomar-2026--12--03--000043-0f766e.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000043&version=1)

# WeakPathwiseIto: a pathwise Itô formula for weakly differentiable functions in Lean 4

A complete Lean 4 / Mathlib formalization of Anna Ananova and Rama Cont,
*A pathwise Ito formula for weakly differentiable functions*,
arXiv:2608.07365v2 (<https://arxiv.org/abs/2608.07365v2>).
The arXiv listing for this version is under the single subject class
Probability (math.PR), with MSC classes 60J45, 31C40, 60J65, 46E35 and 60H99
(from the arXiv abstract page; the PDF itself does not print an MSC line).

Standalone package. This repo is registered with
[Palomar](https://palomar-registry.org/about) on its own as
[PALOMAR-2026-12-03-000043](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000043&version=1),
version 1 (see `PROVENANCE.md`).

Status: **complete**. Every paper definition is a Lean `def` / `structure` and every
numbered result is a proved `theorem`, with no `sorry`. `#print axioms` on the main
theorems yields only `propext`, `Classical.choice` and `Quot.sound`. See
[`HOLES.md`](HOLES.md) and the live board [`holes.html`](holes.html) (all goals and
subgoals marked done). The writeup is [`WeakPathwiseIto.pdf`](WeakPathwiseIto.pdf).

## Build

```bash
lake exe cache get   # optional, after lake update
lake build
```

Toolchain: Lean `v4.36.0-rc1` (see `lean-toolchain`), Mathlib pin in `lakefile.toml`
(the Carleson project's pin; see `vendor/SOURCES`).

## Layout

| Path | Content |
|------|---------|
| `sources/` | Source paper and evidence-chain PDFs |
| `WeakPathwiseIto/Basic/` | `ℝ^d`, partitions, `C^k_b`, Hessian, oscillation |
| `WeakPathwiseIto/Sobolev/` | §2.1: weak derivatives, `W^{k,p}`, `W^{2+s,p}`, precise representatives, maximal functions; Thm 2.1, Lemma 2.2, Thm 2.3 |
| `WeakPathwiseIto/Bessel/` | §2.2: Bessel kernel / space / capacity, Wiener space, polar sets; Thm 2.6, Thm 2.9 |
| `WeakPathwiseIto/Smooth/` | §3: quadratic variation along partitions, Föllmer integral, covariation; Prop 3.1, Cor 3.2 |
| `WeakPathwiseIto/Occupation/` | §4: discrete occupation densities, seminorm, `𝓦²_{ω,π}` (Def 4.3); Lemma 4.2, Remarks 4.4–4.5 |
| `WeakPathwiseIto/Main/` | §5: weak pathwise integral and covariation, Assumptions 1–2, Itô integral; Thm 5.1, Thm 5.2, Prop 5.3, Remark 5.4 |
| `WeakPathwiseIto/Appendix/` | Lemma A.1, Lemma B.1, Lemma B.2 and the kernel estimates (32)–(35) |
| `WeakPathwiseItoComparator/` | Palomar Challenge (generated) and Solution |
| `vendor/` | brownian-motion (one documented rename), Palomar policy (see `vendor/SOURCES`); Carleson is a Lake git dependency |
| `Writeup/` | Writeup source (one subsection per Lean file) for `WeakPathwiseIto.pdf` |
| `scripts/` | Board, writeup pipeline, Challenge generator, Palomar checks |

## Conventions

* Each paper definition `XXX` is a `def` or `structure` in its own file `XXX.lean`; related
  items `XXX_YYY` (lemmas, auxiliary defs) are `YYY` inside `namespace XXX` in that file.
* Paper theorems, propositions, lemmas and corollaries are `theorem` / `lemma`
  declarations (never `axiom`), one file per numbered result (`Theorem51.lean`, …).

## Board

```bash
python3 scripts/axioms_check.py  # after lake build: #print axioms per subgoal -> holes-axioms.json
python3 scripts/build_holes.py   # refresh HOLES.md, holes-graph.json, holes-edges.txt, holes.html
scripts/serve_holes.sh           # http://127.0.0.1:8770/holes.html
```

## Writeup

The informal proof account is the writeup [`WeakPathwiseIto.pdf`](WeakPathwiseIto.pdf),
built from the Markdown sources in [`Writeup/`](Writeup/) by

```bash
bash scripts/build_pdf.sh
```

The pipeline flattens the Markdown tree (one subsection per Lean module, with GitHub
links, paraphrased paper boxes, Lean-to-English accounts, and pretty-printed listings)
and builds the PDF with pdfLaTeX and BibTeX. The short pandoc builder is kept as
`scripts/build_pdf_short.sh`.

## Palomar packaging

| File | Role |
|------|------|
| [`WeakPathwiseItoComparator/Challenge.lean`](WeakPathwiseItoComparator/Challenge.lean) | statement of record: one self-contained Mathlib-only file (the definitions the statements reach, then the compared theorems with `sorry`; `python3 scripts/gen_challenge.py`) |
| [`WeakPathwiseItoComparator/Solution.lean`](WeakPathwiseItoComparator/Solution.lean) | Imports the library |
| [`comparator.json`](comparator.json) | Compared theorems (Theorem 5.1, Theorem 5.2, Proposition 5.3) |
| [`formalization.yaml`](formalization.yaml) | Palomar project metadata |
| [`PROVENANCE.md`](PROVENANCE.md) | Provenance |

Anna Ananova and Rama Cont did not participate in, review or
endorse this formalization. They have not been contacted about it.
