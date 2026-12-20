# Provenance

This repository is a standalone Lean 4 / Mathlib formalization of Anna
Ananova and Rama Cont, *A pathwise Ito formula for weakly differentiable functions*,
arXiv:2608.07365v3 (revised from the v2 formalization). It is not a wrapper around, or reimplementation of, an independent
formalization. The arXiv listing for v3 is under the single subject class
Probability (math.PR), with MSC classes 60J45, 31C40, 60J65, 46E35 and 60H99
(from https://arxiv.org/abs/2608.07365v3; the source PDF does not print an MSC line).

**Anna Ananova and Rama Cont did not write or review the Lean development.** Rama Cont
audited and corrected the paper's proof after the formalization of v2, and in the v3
acknowledgements Ananova and Cont thank Lars Warren Ericson for formalizing an earlier
arXiv version of the article in Lean, which uncovered gaps in the proof of Theorem 2.1
and led to revisions. Palomar `author_endorsement`: `other`. The Lean development is
produced by Lars Warren Ericson with AI-agent assistance under his direction and review. No full copy and no verbatim quotations or excerpts (including the acknowledgement) of `arXiv:2608.07365v3` or of any other third-party publication are included in this repository snapshot. All cited publications are referenced by arXiv identifier, DOI, or URL. The writeup's green paper boxes (`scripts/writeup_paper_boxes.py`, the generated `Writeup/*_math.txt` files, and `WeakPathwiseIto.pdf`) are original AI paraphrases written in fresh prose for this repository to present mathematically equivalent summaries of the cited v3 results alongside their Lean counterparts, with attribution to Ananova & Cont (`arXiv:2608.07365v3`). Therefore all original Lean code, scripts, and documentation in this snapshot (including `scripts/writeup_paper_boxes.py`, `Writeup/`, and `WeakPathwiseIto.pdf`) are original work licensed under Apache-2.0, while vendored code under `vendor/` and Lake dependencies retain their own licenses (see `NOTICE`).

Registered with [Palomar](https://palomar-registry.org/about) as
[PALOMAR-2026-12-03-000043](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000043&version=1),
version 1 (formalizing v2). Version 2 of the same identifier, updating the registration to
the new source version arXiv:2608.07365v3 at the authors' request, is being prepared with the
same repository, project path and Comparator configuration path. Packaging follows the Challenge / Solution /
`comparator.json` / `formalization.yaml` pattern.

## Original to this repository

All of `WeakPathwiseIto/` (definitions and theorem statements of the paper),
`WeakPathwiseItoComparator/`, the board data (`HOLES.md`, `holes-graph.json`,
`holes-edges.txt`), `WeakPathwiseIto.md`, and the documentation files were written for
this repository. No paper-specific content (statements, prose, holes, board data,
references) from other formalizations was copied.

## Borrowed unchanged (kept in `vendor/`)

| Path | Source | Commit |
|------|--------|--------|
| `vendor/brownian-motion/` | `catskillsresearch/xodarev2026` `vendor/brownian-motion` (pruned RemyDegenne/brownian-motion `497e5e2`), with one documented rename patch (below) | xodarev2026 `0e1f1f3b0739fdf472511da2207599ab11085660` |
| `vendor/palomar-policy/`, `vendor/PALOMAR_POLICY_PIN` | PalomarRegistry/PalomarPolicy `4edd8c6c26840049501177ee876baa45d4cb998b` (originally copied from `catskillsresearch/xodarev2026` `vendor/` at `0e1f1f3b`; pin synced 2026-12-01) | PalomarPolicy `4edd8c6c26840049501177ee876baa45d4cb998b` |

Details: `vendor/SOURCES`.

**Patch to `vendor/brownian-motion` (2026-11-27).** Like the existing pruning of the copy (items
removed, e.g. those with `sorry`), the copy carries one rename so that it can be
loaded together with the Carleson project: `ENNReal.one_le_toReal` (`p ≠ ⊤` form) is renamed
`ENNReal.one_le_toReal_of_ne_top` at its declaration `BrownianMotion/Auxiliary/ENNReal.lean:29`
and its two uses `BrownianMotion/Auxiliary/ENNReal.lean:35` and
`BrownianMotion/Auxiliary/Jensen.lean:47`. Carleson's
`Carleson/ToMathlib/RealInterpolation/InterpolatedExponents.lean:45` declares
`ENNReal.one_le_toReal` (`a < ⊤` form); Lean rejects two declarations with one name in one
environment. Nothing else in the copy changed; it is still an independent Lake package, so it
stays in `vendor/` rather than being moved into the main body.

**Unfinished proofs removed from `vendor/brownian-motion` (2026-12-02).** Thirteen
declarations whose proofs were `sorry`, together with everything that depended on
them, were deleted from the vendored copy (not commented out). Four unused modules
were removed outright: `Gaussian/IteratedLogarithm.lean`,
`StochasticIntegral/QuadraticVariation.lean`,
`StochasticIntegral/SquareIntegrable.lean` and
`StochasticIntegral/ContinuousSquareIntegrable.lean`. Further lemmas were deleted
from `ClassD.lean`, `Komlos.lean` and `DoobMeyer.lean`. The proved
`ProbabilityTheory.ClassD.doob_meyer` is kept. None of the removed declarations
were in the import closure of `WeakPathwiseIto/` or of the compared
Challenge/Solution theorems. Every removed name is listed in `vendor/FROZEN.txt`.
The Lake dependency `carleson`
(not a committed vendor tree) still contains unfinished proofs in modules this
project does not import.

**Carleson project** (`fpvandoorn/carleson` @ `f7487cc9da4d1e73f009dc0280cd5b958f3e2c78`,
Apache-2.0, F. van Doorn et al. and contributors) is a Lake git dependency, not copied:
`Sobolev/HardyLittlewood.lean` imports `Carleson.ToMathlib.HardyLittlewood` and uses
`globalMaximalFunction`, `laverage_le_globalMaximalFunction`, `hasStrongType_maximalFunction_one`,
`CMB_eq_of_one_lt_q`, `measurable_maximalFunction`.

The Itô integral needed for Proposition 5.4 is a d-dimensional L²_loc integral of ∇F(B).
Proposition 5.4 uses a completed project-local implementation: elementary and L²
integrals in `Main/IsItoIntegral.lean`, `Main/IsL2ItoIntegral.lean` and `Main/ItoL2Theory.lean`, and the
general local Itô integral, localized at `σ_n = inf{t : ∫_0^t |θ|² > n}`, in
`Stochastic/IsGeneralLocalItoIntegral.lean` and `Stochastic/GeneralLocalIto.lean` (v3 drops v2's
`W^{1,2}_loc` hypothesis, so v2's exit-time localization no longer applies).

### Where vendored and upstream code is used

| Use | Source | How |
|---|---|---|
| Brownian motion predicate in `CanonicalWienerSpace.IsLaw` | Mathlib `ProbabilityTheory.IsBrownianReal` (upstreamed from RemyDegenne/brownian-motion) | imported from Mathlib |
| Proof of `CanonicalWienerSpace.exists_isLaw` (`Bessel/WienerLawExists.lean`) | `vendor/brownian-motion`: `ProbabilityTheory.brownian`, `gaussianLimit`, `isBrownianReal_brownian`, `continuous_brownian`, `measurable_brownian` | imported unchanged by the library (`Solution.lean`); the Mathlib-only Challenge does not need it |
| Hardy–Littlewood maximal theorem (`Sobolev/HardyLittlewood.lean`) | Carleson project `Carleson/ToMathlib/HardyLittlewood.lean` @ `f7487cc` | imported unchanged (Lake dependency); our file only bridges the paper's `M_1` to `globalMaximalFunction` |
| Itô integral used by Proposition 5.4 (complete) | project-local `Main/IsItoIntegral.lean`, `Main/IsL2ItoIntegral.lean`, `Main/ItoL2Theory.lean`, `Stochastic/IsGeneralLocalItoIntegral.lean`, `Stochastic/GeneralLocalIto.lean`, `Stochastic/ItoLimit.lean` | written for this formalization: a d-dimensional general local Itô integral (localized by the energy clock). |

## Borrowed unchanged tooling (kept at the path the tooling requires)

These generic Palomar-check scripts resolve the project root as `$(dirname $0)/..`, so they
must live in `scripts/`; they are byte-for-byte copies of
`catskillsresearch/xodarev2026` `scripts/` at `0e1f1f3b0739fdf472511da2207599ab11085660`
(except that the example dependency name in the docstring of `check_module_name_clash.py`
was replaced by `SomeDep` on 2026-12-20):
`check-lean-sources.py`, `check_module_name_clash.py`,
`compare_challenge_solution_strict.sh`, `compare_challenge_solution_types.sh`,
`StrictCompare.lean.in`. Also verbatim: `LICENSE` (Apache-2.0 text) and
`.github/workflows/build.yml` (from xodarev2026 at `0e1f1f3b0739fdf472511da2207599ab11085660`).

## Derived (modified) material, in the main body

| File | Derived from |
|------|--------------|
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | xodarev2026 `0e1f1f3b0739fdf472511da2207599ab11085660` (structure; toolchain and Mathlib pin since moved to the Carleson project's, Carleson added; renamed package) |
| `scripts/build_holes.py`, `holes.html`, `scripts/serve_holes.sh` | Board design of xodarev2026 `scripts/build_holes.py` / `holes.html` / `scripts/serve_holes.sh` at `0e1f1f3b0739fdf472511da2207599ab11085660` (same goal status rules, file formats and embed marker; code rewritten, no data copied). The subgoal axiom check (`scripts/axioms_check.py`, `holes-axioms.json`) is new in this project |
| `scripts/gen_challenge.py` | Technique of xodarev2026 `scripts/gen_challenge.py` at `0e1f1f3b0739fdf472511da2207599ab11085660` (per-module `auxLemmasExt` reset); code rewritten: copies only the definitions the compared statements reach, into one Mathlib-only file |
| `scripts/palomar_preflight.sh` | `catskillsresearch/palomar-preflight` `examples/project-wrapper.sh` at `cd89b1336ad1f189f44dd6facd2634ce8a9a4447`, and lyasoff2016 `scripts/palomar_preflight.sh` at `3376bd2b8c18cab4322ca5b1db46d7fc477eed1a` |
| `AGENTS.md`, `README.md`, `NOTICE`, `COMPARATOR.md`, `formalization.yaml`, `.gitignore` | Structure of the xodarev2026 files at `0e1f1f3b0739fdf472511da2207599ab11085660`; content rewritten for this paper |

## Literature cited (no copies or verbatim quotations or excerpts included)

No full copy and no verbatim quotations or excerpts (including the acknowledgement) of `arXiv:2608.07365v3` or of any other third-party publication are included in this repository snapshot. All cited publications are referenced by arXiv identifier, DOI, or URL. The writeup's green paper boxes (`scripts/writeup_paper_boxes.py`, the generated `Writeup/*_math.txt` files, and `WeakPathwiseIto.pdf`) are original AI paraphrases written in fresh prose for this repository to present mathematically equivalent summaries of the cited v3 results alongside their Lean counterparts, with attribution to Ananova & Cont (`arXiv:2608.07365v3`). Therefore all original Lean code, scripts, and documentation in this snapshot (including `scripts/writeup_paper_boxes.py`, `Writeup/`, and `WeakPathwiseIto.pdf`) are original work licensed under Apache-2.0, while vendored code under `vendor/` and Lake dependencies retain their own licenses. The cited literature:

- Anna Ananova and Rama Cont, *A pathwise Ito formula for weakly differentiable functions*, arXiv:2608.07365v3, <https://arxiv.org/abs/2608.07365v3> (earlier version v2: <https://arxiv.org/abs/2608.07365v2>).
- B. Bojarski and P. Hajłasz, *Pointwise inequalities for Sobolev functions and some applications*, Studia Math. 106 (1993), 77–92, doi:10.4064/sm-106-1-77-92, <https://sites.pitt.edu/~hajlasz/OriginalPublications/BojarskiH-Pointwise-StudiaMath-106-1993-77-92.pdf> — Theorems 1–3 and Lemmas 2–3, followed for Theorem 2.1, Lemma 2.2 and Theorem 2.3 (cited by the paper as [BH93]).
- D. R. Adams, N. G. Meyers and W. P. Ziemer, *Bessel potentials. Inclusion relations among classes of exceptional sets*, Indiana Univ. Math. J. 22 (1973), 873–905.
- D. R. Adams, *On the existence of capacitary strong type estimates in R^n*, Pacific J. Math. 52 (1974), 1–5.
- N. G. Meyers, *A theory of capacities for potentials of functions in Lebesgue classes*, Math. Scand. 26 (1970), 255–292.
- M. Fukushima, *Two topics related to Dirichlet forms: quasi everywhere convergences and additive functionals*, in *Dirichlet Forms*, Lecture Notes in Mathematics 1563, Springer (1993), 21–53.
- M. Fukushima, Y. Oshima and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*, 2nd ed., De Gruyter (2011), Theorem 4.2.1 and Section 4.2 — cited by v3 for the equivalence of Brownian polarity and vanishing Dirichlet-form capacity for Borel sets.
- D. R. Adams and L. I. Hedberg, *Function Spaces and Potential Theory*, Grundlehren der mathematischen Wissenschaften 314, Springer (1996), Sections 2.5–2.6 — cited by v3 for the dual characterisation of Bessel capacity used in the equivalence for Borel sets.
- P. Mörters and Y. Peres, *Brownian Motion*, draft of 25 May 2008, Theorem 8.23 (adapted in `Bessel/SecondMoment.lean`).
