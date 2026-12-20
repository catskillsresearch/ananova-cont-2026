[![Lean 4](https://img.shields.io/github/actions/workflow/status/catskillsresearch/ananova-cont-2026/build.yml?label=Lean%204)](https://github.com/catskillsresearch/ananova-cont-2026/actions/workflows/build.yml)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-03-000043.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000043&version=2)
[![Zenodo 24782615](https://img.shields.io/badge/Zenodo-24782615-0f766e.svg)](https://zenodo.org/records/24782615) 
[![HAL.science hal-05893023v1](https://img.shields.io/badge/HAL.science-hal--05893023v1-0f766e.svg)](https://hal.science/hal-05893023) 

# WeakPathwiseIto: a pathwise Itô formula for weakly differentiable functions in Lean 4

A complete Lean 4 / Mathlib formalization of Anna Ananova and Rama Cont,
*A pathwise Ito formula for weakly differentiable functions*,
arXiv:2608.07365v3 (<https://arxiv.org/abs/2608.07365v3>), revised from the v2 formalization.
Rama Cont audited and corrected the proof after the formalization, and the authors
acknowledge Lars Warren Ericson in v3.
The arXiv listing for this version is under the single subject class
Probability (math.PR), with MSC classes 60J45, 31C40, 60J65, 46E35 and 60H99
(from the arXiv abstract page; the PDF itself does not print an MSC line).

Standalone package. This repo is registered with
[Palomar](https://palomar-registry.org/about) on its own as
[PALOMAR-2026-12-03-000043](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000043&version=2),
version 2, updating the registration to the new source version arXiv:2608.07365v3 at the
authors' request (same repository, project path and Comparator configuration; see
`PROVENANCE.md`). Version 1 of the same identifier registered the earlier formalization of v2.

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
| `WeakPathwiseIto/Basic/` | `ℝ^d`, partitions, `C^k_b`, Hessian, oscillation |
| `WeakPathwiseIto/Sobolev/` | §2.1: weak derivatives, `W^{k,p}`, `W^{2+s,p}`, precise representatives, maximal functions; Thm 2.1, Lemma 2.2, Thm 2.3 |
| `WeakPathwiseIto/Bessel/` | §2.2: Bessel kernel / space / capacity, Wiener space, polar sets; Thm 2.6, Thm 2.9 |
| `WeakPathwiseIto/Smooth/` | §3: quadratic variation along partitions, Föllmer integral, covariation; Prop 3.1, Cor 3.2 |
| `WeakPathwiseIto/Occupation/` | §4: discrete occupation densities, seminorm, `𝓦²_{ω,π}` (Def 4.3); Lemma 4.2, Remarks 4.4–4.5 |
| `WeakPathwiseIto/Main/` | §5: weak pathwise integral and covariation, mesh summability (16), Assumption 1; Thm 5.1, Thm 5.2 (alternative and original proofs), Cor 5.3, Prop 5.4, Prop 5.5, Remark 5.6 |
| `WeakPathwiseIto/Stochastic/` | Brownian increments and law, general local Itô integral, Doob L^r, von Bahr–Esseen (infrastructure for Prop 5.4 and the original proof of Thm 5.2) |
| `WeakPathwiseIto/Appendix/` | Lemmas A.1, A.2 and C.1, and the Appendix B estimates (35)–(41) |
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
links, AI paraphrase paper boxes citing arXiv:2608.07365v3, Lean-to-English accounts, and pretty-printed listings)
and builds the PDF with pdfLaTeX and BibTeX. The short pandoc builder is kept as
`scripts/build_pdf_short.sh`.

## Palomar packaging

| File | Role |
|------|------|
| [`WeakPathwiseItoComparator/Challenge.lean`](WeakPathwiseItoComparator/Challenge.lean) | statement of record: one self-contained Mathlib-only file (the definitions the statements reach, then the compared theorems with `sorry`; `python3 scripts/gen_challenge.py`) |
| [`WeakPathwiseItoComparator/Solution.lean`](WeakPathwiseItoComparator/Solution.lean) | Imports the library |
| [`comparator.json`](comparator.json) | Compared theorems: Theorem 5.1's change-of-variable identity and the existence and independence of the two limits (`theorem_5_1`, `theorem_5_1_tendsto`, `theorem_5_1_unique`; the weak-Hessian trace and its norm identity, total-variation convergence, and the Stieltjes representation of covariation are library results outside the Comparator selection), Theorem 5.2 in both proofs (`theorem_5_2`, `theorem_5_2_original`), Corollary 5.3, Proposition 5.4, and Proposition 5.5 |
| [`formalization.yaml`](formalization.yaml) | Palomar project metadata |
| [`PROVENANCE.md`](PROVENANCE.md) | Provenance |

Anna Ananova and Rama Cont did not write or review the Lean development. Rama Cont audited and
corrected the paper's proof after the formalization, and v3 acknowledges it; Palomar
`author_endorsement` is `other` (see `formalization.yaml`).

## License and third-party material

No full copy and no verbatim quotations or excerpts (including the acknowledgement) of `arXiv:2608.07365v3` or of any other third-party publication are included in this repository snapshot. All cited publications are referenced by arXiv identifier, DOI, or URL. The writeup's green paper boxes (`scripts/writeup_paper_boxes.py`, the generated `Writeup/*_math.txt` files, and `WeakPathwiseIto.pdf`) are original AI paraphrases written in fresh prose for this repository to present mathematically equivalent summaries of the cited v3 results alongside their Lean counterparts, with attribution to Ananova & Cont (`arXiv:2608.07365v3`). Therefore all original Lean code, scripts, and documentation in this snapshot (including `scripts/writeup_paper_boxes.py`, `Writeup/`, and `WeakPathwiseIto.pdf`) are original work licensed under Apache-2.0, while vendored code under `vendor/` and Lake dependencies retain their own licenses (see [`LICENSE`](LICENSE), [`NOTICE`](NOTICE) and [`PROVENANCE.md`](PROVENANCE.md)).
