# Introduction

@import "WeakPathwiseIto.svg" {code_block=false, caption="Section dependencies from the Lean import graph: arrows point from a prerequisite section to the section that uses it; edges implied by longer paths are omitted. A few reverse imports (an earlier section importing a later helper) are omitted here so the diagram follows the paper order; they appear in the per-section module graphs."}

This formalization reconstructs, in Lean 4 [@lean4; @gh-lean4] on top of
Mathlib [@mathlib2020; @gh-mathlib4], the proofs in Ananova and Cont,
*A pathwise Ito formula for weakly differentiable functions*, **revised to
arXiv:2608.07365v3** [@AnanovaCont2026v3]
(<https://arxiv.org/abs/2608.07365v3>). Page and section references in the green boxes
are to arXiv:2608.07365v3 (`https://arxiv.org/abs/2608.07365v3`). An earlier version of this library and report formalized v2
[@AnanovaCont2026].

The Lean library `WeakPathwiseIto` follows the paper's section order, and so
does this writeup: after this introduction come the preliminaries (the
shared `Basic/` modules), then §2.1–§5, Appendices A–C, and a final chapter
of stochastic-integration infrastructure. Each chapter opens with a short
orientation and a graph of its Lean modules, followed by one subsection per
Lean file. Each subsection has three parts. A green box gives an original, strictly mathematically equivalent **AI
paraphrase** of the passage of arXiv:2608.07365v3 that the module formalizes,
citing its v3 page, section, theorem, and equation numbers (it is an AI
paraphrase, not a verbatim excerpt from the paper). Only the
library root and the type alias `Basic/Rd`, which no passage of v3 states,
have no box. Next
comes an *AI Lean-to-English translation* of every declaration in the file,
with alignment notes recording readings and proof-route differences. Last,
the complete Lean source is reproduced, with a hyperlink to the file on GitHub
[@gh-ananova-cont-2026].

All results are proved, with no `sorry` and no axiom beyond Lean's standard
`propext`, `Classical.choice` and `Quot.sound`. No counterexample to a
theorem of v3, read with the conventions the authors use, was found.
Readings, added hypotheses and proof routes that differ from the paper are
recorded below and in the module subsections; they are not smoothed over.

## Revision to v3

Rama Cont audited and corrected the paper using the v2 formalization. In the
v3 acknowledgements, Ananova and Cont thank Lars Warren Ericson for formalizing
an earlier arXiv version of the article in Lean, which uncovered gaps in the
proof of Theorem 2.1 and led to revisions. This report is revised to v3. The main changes, and what the
Lean library does about them:

- **Theorem 2.1** now states the second estimate with the term
  $\operatorname{diam}(Q)\,I^1_Q(|\nabla^2f|)(x)$ and with Lebesgue-point
  hypotheses, which is the form the v2 formalization had to use because the
  v2 inequality is false for $d\ge2$. The Lean statement now agrees with the
  paper.
- **§4.2 and Definition 4.3** are rewritten around the seminorm
  $\|\cdot\|_{W^0_{\omega,\pi}}$ and approximating sequences in
  $C^2_b\cap W^{2,1}$ (eq. (8)); the remarks after Definition 4.3 (subspace,
  finite seminorm) and the new parts of Remarks 4.4 (polar points, Brownian
  range, no weak $L^r$ density) and 4.5 (left sums in $d=1$) are formalized.
- **Theorem 5.1** now includes the trace $\mathcal T_{\omega,\pi}(\nabla^2F)$
  of the weak Hessian, eqs. (9)–(15).
- **§5.2**: the v2 Assumption 2 (geometric mesh decay) is replaced by mesh
  summability, eq. (16); the new **Theorem 5.2** (weighted occupation
  measures, eqs. (17)–(20), proved in a new Appendix B) supersedes the v2
  Theorem 5.2, whose Sobolev-trace conclusion becomes **Corollary 5.3** for
  $F\in W^{2,p}\cap W^{2,1}$ (the v2 space $W^{2+,p}$ is gone).
- **Proposition 5.4** (v2 Proposition 5.3) drops the assumption
  $F\in W^{1,2}_{\rm loc}$, so $\nabla F(B)$ is only almost surely square
  integrable in time and the Itô integral must be a *general local* Itô
  integral; this is why the stochastic-integration chapter exists.
- New **Proposition 5.5** (pathwise Riemann sums under Assumption 1, eq.
  (27)), **Remark 5.6**, **Lemma A.2** (eq. (34)), eq. (35) and **Lemma C.1**
  (eq. (42)). The v2 Remark 5.4 and Lemma B.2 are removed from the paper and
  from the library; the v2 Lemma B.1 is now Lemma A.1.

Files were renamed to v3 numbering (for example the v2 eq. (18) file is now
`Main/Theorem51CovariationBound.lean` and the v2 Lemma B.1 steps are
`Appendix/LemmaA1Steps.lean`), and code needed only by v2 results was removed.
Docstrings of relocated files state their v2 origin.

## Sources, software and prior formalizations

No full copy and no verbatim quotations or excerpts (including the acknowledgement) of `arXiv:2608.07365v3` or of any other third-party publication are included in this repository snapshot. All cited publications are referenced by arXiv identifier, DOI, or URL. The writeup's green paper boxes (`scripts/writeup_paper_boxes.py`, the generated `Writeup/*_math.txt` files, and `WeakPathwiseIto.pdf`) are original AI paraphrases written in fresh prose for this repository to present mathematically equivalent summaries of the cited v3 results alongside their Lean counterparts, with attribution to Ananova & Cont (`arXiv:2608.07365v3`). Therefore all original Lean code, scripts, and documentation in this snapshot (including `scripts/writeup_paper_boxes.py`, `Writeup/`, and `WeakPathwiseIto.pdf`) are original work licensed under Apache-2.0, while vendored code under `vendor/` and Lake dependencies retain their own licenses (see `NOTICE` and `PROVENANCE.md`). The cited literature:

- the paper itself, v3 [@AnanovaCont2026v3] and the earlier v2
  [@AnanovaCont2026], cited by arXiv identifier and URL;
- Bojarski–Hajłasz [@BH93], the source of Theorems 2.1 and 2.3, Lemma 2.2
  and the precise representative;
- Stein [@Ste70], cited by the paper for Bessel potentials (Definition 2.4);
- Adams–Meyers–Ziemer [@AM73] and Adams [@Adams1974], cited in connection
  with Bessel capacities (the paper's “[AM71]” at $p=1$ is a mismatch: see
  below);
- Meyers [@Meyers1970], used for the equilibrium measure and the
  $B_{1,2}$–$B_{2,1}$ comparison;
- Fukushima [@Fuk93], cited by the paper for Definition 2.8, and
  Fukushima–Oshima–Takeda [@FOT11], cited by v3 for polarity of Borel sets;
- Mörters–Peres [@MP], *Brownian Motion*, Theorem 8.23, whose second-moment
  argument is adapted in `Bessel/SecondMoment.lean`;
- von Bahr–Esseen [@vonBahrEsseen1965], the moment inequality used in the
  original authors' proof of Theorem 5.2 in place of discrete BDG;
- Kislyakov's survey [@Kislyakov], examined as a stand-in for Carleson 1967
  and not used.

Vendored and Lake dependencies, with pins, are recorded in
`vendor/FROZEN.txt`, `vendor/SOURCES` and `lake-manifest.json`:

- Mathlib at `d888143` [@gh-mathlib4], on Lean v4.36.0-rc1;
- the Carleson project [@gh-carleson], commit `f7487cc`, as a Lake
  dependency, for the Hardy–Littlewood maximal theorem (used in Theorem 5.2, Corollary 5.3,
  Propositions 5.4–5.5 and Lemma C.1; Carleson's 1966 Fourier theorem is not used);
- BrownianMotion [@gh-brownian-motion], vendored at `497e5e2`, with the
  documented rename `ENNReal.one_le_toReal_of_ne_top` to avoid a clash with
  Carleson, for the existence of Wiener measure;
- Kolmogorov extension [@gh-kolmogorov], pin `c20f168`, a requirement of
  BrownianMotion;
- Palomar policy [@gh-palomar-policy], an editorial snapshot only.

The Mathlib-only Challenge in `WeakPathwiseItoComparator/` does not import
the vendored libraries. Challenge/Solution packaging follows the Palomar
policy and Comparator conventions [@gh-palomar-policy; @gh-comparator;
@gh-formalization-yaml]. The v3 formalization is registered as
[PALOMAR-2026-12-03-000043](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000043&version=2)
(version 2, shown on the title page); version 1 of the same identifier
registered the earlier formalization of v2.

## Judgment calls, interpretations and divergences

Statements are meant to have exactly the strength of v3's: no hypothesis is
added or dropped and no conclusion weakened, except where noted here and
justified from the paper's own text or from a checked reference.

**Spaces and representatives.** $\mathbb R^d$ is `EuclideanSpace ℝ (Fin d)`;
Hessians are maps $\mathbb R^d\to L(\mathbb R^d,\mathbb R^d)$, with the
operator norm in the occupation seminorm. For $d=1$ (Remark 4.5),
$\mathbb R$ is identified with $\mathbb R^1$ through the coordinate. Sobolev
spaces are defined from weak derivatives against smooth compactly supported
test functions, with $\|f\|_{W^{k,p}}=\sum_{|\alpha|\le k}\|D^\alpha f\|_{L^p}$.
The Bessel kernel is Stein's subordination integral; the Fourier
characterisation of Definition 2.4 is proved as `besselKernel.fourier_eq`.

**Theorem 2.1** agrees with v3 ($x,y$ Lebesgue points of $f$; for the second
estimate $x$ a Lebesgue point of every component of $\nabla f$). We also
admit closed $Q$ with $x\in\partial Q$, the case used in the proofs of
Theorem 5.1 and Proposition 5.5; at Lebesgue points the averages over
$Q\cap B(x,r)$ still converge to the precise representative.

**Representatives.** Where v3 evaluates a Sobolev function pointwise it uses
the precise representative (3), and so does the Lean code (`preciseRepresentative`).
Any finite-valued Borel representative of a gradient, Hessian or Laplacian
is read as any measurable function of that type that is a weak derivative;
Hessians are fixed strongly measurable versions where a Lean type needs one.
Theorem 5.2's “finite-valued $h\in L^p_{\rm loc}$” is a Borel function
$h:\mathbb R^d\to\mathbb R$ whose truncation to every closed ball is in $L^p$;
“$<\infty$” in (18) is an integrability conjunct; “uniformly in $t$” is
uniform convergence on $[0,T]$; $d\ge1$ is stated where the proof needs it.
Corollary 5.3 allows any standard mollifier $\eta$. Proposition 5.5 adds
`Measurable G` for the paper's “Borel representative”, and lets the polar set
depend on the chosen representative (as the paper's order of quantifiers
does), with independence of the representative a separate theorem.

**Seminorm helpers.** `occupationSeminorm.add_le` assumes a.e.-strong
measurability (for non-measurable integrands Lean's lower integral is merely
superadditive); v3 defines the seminorm for measurable functions.

**Indexing.** Partitions $(\pi_n)_{n\ge1}$ and approximating sequences
$(F_m)_{m\ge1}$ are Lean sequences on $\mathbb N$ whose entry at $0$ is
unconstrained. Eq. (16), Assumption 1, $M_2$ and eq. (8) are imposed for
$n,m\ge1$ only.

**$d=0$.** Lean's `EuclideanSpace ℝ (Fin d)` admits $d=0$. Several lemmas
that the paper states for $d\ge 1$ (volume of balls, heat-kernel bounds,
some occupation integrals) are proved separately in the $d=0$ case, where
$\mathbb R^0$ is a point and the claims are trivial or need a slightly
different identity. This is a gap in our sketch relative to the paper's
silent assumption $d\ge 1$, not a change to a paper statement. Where a
lemma such as `setIntegral_closedBall_eq_ball` needs $d>0$ for the sphere
to be null, that hypothesis is stated.

**Mesh.** The v3 definition of the mesh in Section 3 and the Lean definition
`Partition.mesh` both include the first interval. v3 sets
$|\pi_n| := \sup\{|t_{i + 1}^n - t_i^n|, i = 0, \ldots, m(n)-1 \}$, whose index
starts at $i=0$, so the first interval $[t_0^n,t_1^n]=[0,t_1^n]$ is included;
Lean defines the mesh as the supremum of $t_{i+1}-t_i$ over all $i<m$, which
likewise includes $i=0$. Including the first interval matters: if it were
omitted, a sequence of partitions could satisfy the mesh summability condition
(16) while its first interval kept a fixed positive length and only the later
intervals shrank. Theorem 5.2 and its consequences Corollary 5.3 and
Propositions 5.4 and 5.5 assume (16) with this mesh, so their scope is the
same in v3 and in Lean: the summability condition constrains every interval of
each partition, the first included. For a finite partition the supremum equals
the maximum, so Lean writes the mesh as $\max_i$.

**Corollary 3.2** carries hypothesis (6). Section 3 states that in the
sequel a sequence of partitions is fixed and (6) is assumed, so this is a
standing assumption, not an addition.

**Canonical Wiener space.** $\Omega=C([0,T],\mathbb R^d)$ with its Borel
$\sigma$-algebra, $B$ the coordinate process, and $\mathbb P_x$ the law of
$d$-dimensional Brownian motion from $x$, whose existence is proved from the
vendored BrownianMotion construction. Polar sets (Definition 2.8) refer to
times $t\in(0,T]$ of this $\Omega$.

**Itô integrals.** The paper's Itô integral is $d$-dimensional, against the
joint filtration of $B$, with an integrand $\nabla F(B)$ that need only be
locally square integrable. We define the standard $d$-dimensional $L^2$
integral (`IsL2ItoIntegral`), the $L^2_{\rm loc}$ integral (`IsItoIntegral`)
[@KS91, §3.2.D; @RY99, IV.2], and, for Proposition 5.4, the general local Itô
integral of an integrand with $\int_0^T|\theta|^2<\infty$ a.s.
(`IsGeneralLocalItoIntegral`), localized at
$\sigma_n=\inf\{t:\int_0^t|\theta|^2>n\}$.

**Hardy–Littlewood.** The uncentred maximal theorem is imported from the
Carleson project. Carleson's maximal function averages over all balls
containing $x$; the paper's $M_1$ averages over centred balls of radius
$<1$. A two-lemma bridge in `Sobolev/HardyLittlewood.lean` gives
$M_1 f\le Mf$ and the resulting $L^p$ bound.

**Bessel capacities at $p=1$.** The paper cites “[AM71]” for a comparison
that would include $p=1$. Adams–Meyers–Ziemer [@AM73] treat only $p>1$, and
Adams [@Adams1974] treats only $p>2-\alpha/n$. We prove
$B_{1,2}(A)\le Q\cdot B_{2,1}(A)$ from [@AM73, Cor. 2.2] at $p=2$ with
$k=g_1$, the boundedness principle [@AM73, Thm. 2.3], and Fubini duality,
together with facts from Meyers [@Meyers1970]. This is a change of
reference, not of statement.

**Bessel capacities at $p=1$.** The paper cites “[AM71]” for a comparison
that would include $p=1$. Adams–Meyers–Ziemer [@AM73] treat only $p>1$, and
Adams [@Adams1974] treats only $p>2-\alpha/n$. We prove
$B_{1,2}(A)\le Q\cdot B_{2,1}(A)$ from [@AM73, Cor. 2.2] at $p=2$ with
$k=g_1$, the boundedness principle [@AM73, Thm. 2.3], and Fubini duality,
together with facts from Meyers [@Meyers1970]. This is a change of
reference, not of statement.

**Definition 2.8 and “polar iff $(1,2)$-polar”.** v2 attributed both to
[@Fuk93, p. 25], which contains neither. v3 keeps [@Fuk93] for the
definition and justifies the equivalence for Borel sets via [@FOT11, Thm.
4.2.1] and [@AH96, §§2.5–2.6]. The formalization proves the equivalence for
arbitrary $E\subset\mathbb R^d$ by its own route: Borel hull, Choquet
capacitability of $B_{1,2}$, a finite-energy equilibrium measure (Meyers'
equilibrium measures on shrinking compact neighbourhoods, where Adams–Hedberg
[@AH96, Thm 2.2.7] use minimax) and a second-moment hitting bound following
the skeleton, not the hypotheses, of [@MP, Thm 8.23].

**Remarks 4.4 and 4.5** are stated for $r\in(1,\infty]$ (weak-$*$ at
$r=\infty$). Remark 4.5 reads $F$ as its continuous representative, and
the proviso that both pathwise constructions apply as the hypothesis that the
Davis–Obłój–Siorpaes formula holds with the same pathwise integral.

## Proof routes that differ from the paper

Wherever a Lean proof takes a different route from v3, it verifies the v3
*statement*, not the paper's own argument. Each difference is also recorded
in the alignment notes of the module concerned. The reasons are practical:
Mathlib has Chebyshev's inequality, Borel–Cantelli, Tonelli, dominated
convergence and the second moments of independent Gaussian increments, but no
discrete BDG or von Bahr–Esseen inequality in $L^r$ for $1<r\le2$, no Doob
$L^r$ inequality, no Brownian martingale representation theorem and no
general (non-$L^2$) stochastic integral.

**Theorem 5.2: two proofs.** Both have the same Lean statement (checked by
`rfl`).

- An **alternative proof**, `theorem_5_2` (`Main/Theorem52.lean` and the Appendix B
  files marked “alternative proof”), was developed for this formalization (its novelty in the literature is unknown). It keeps
  eqs. (36)–(38), but replaces the martingale moment inequality (39) and its
  consequence (40) by truncation: each interval reward is cut at level $1$,
  the centred truncated rewards are orthogonal in $L^2$, and the untruncated
  excess has first moment at most $\sum_i\mathbb EY_i^r$. With eq. (16) the
  errors are summable, and Tonelli plus Borel–Cantelli give almost sure
  convergence (Chebyshev suffices; no maximal inequality is needed). The
  martingale step before eq. (41) is replaced in the same way by truncating
  $Mh$ at $K_n=|\pi_n|^{-1}$. Conditional expectations
  $\mathbb E_x[\,\cdot\,|\mathcal F_{t_i}]$ are never formed; they are replaced
  by explicit integrals against the Gaussian density $p_{\Delta t_i}(u)\,du$.
  This route is easier because it reduces every probabilistic estimate to
  bounded variables, where $L^2$ orthogonality of increments, which Mathlib
  supports directly, does the work of the $L^r$ martingale inequality. This
  alternative proof verifies the statement of Theorem 5.2 independently of the
  authors' argument.
- The **original authors' proof**, `theorem_5_2_original`
  (`Main/Theorem52Original.lean`, `Appendix/AppendixBOriginal.lean`), follows
  Appendix B step by step: martingale differences
  $D_i=Y_i-\mathbb E_x[Y_i|\mathcal F_{t_i}]$ with genuine conditional
  expectations, eq. (39), eqs. (40)–(41) and Borel–Cantelli. It required new
  infrastructure: Doob's $L^r$ maximal inequality
  (`Stochastic/DoobLr.lean`) and a discrete martingale moment inequality
  (`Stochastic/VonBahrEsseen.lean`). Eq. (39) is proved with the von
  Bahr–Esseen inequality [@vonBahrEsseen1965]
  $\mathbb E|\sum D_i|^r\le2\sum\mathbb E|D_i|^r$ plus Doob, constant
  $2(r/(r-1))^r$, where the paper uses discrete BDG and
  $(\sum D_i^2)^{r/2}\le\sum|D_i|^r$; von Bahr–Esseen needs only an elementary
  pointwise inequality. The conditional Jensen step becomes
  $\|X-\mathbb E[X|\mathcal G]\|_r\le2\|X\|_r$. It uses none of the alternative
  proof's truncation lemmas, and so verifies the authors' argument.
- **Shared reward and final step.** In both proofs, the first interval reward (`appendix_B.occReward`, feeding `appendix_B.Eq41Statement` and `appendix_B.theorem_5_2_of_eq_41`) integrates $|h|$ (and $h$ in eq. (17)) against the weighted density $\mathcal L^{n,i}_B(z)=c_d(|z-B(t_i)|^{2-d}+|z-B(t_{i+1})|^{2-d})\,\mathbf 1_{Q_{n,i}}(z)$ from equation (7), which is supported on the closed ball $Q_{n,i}$ whose diameter is the Brownian increment from $B(t_i)$ to $B(t_{i+1})$ (set to $0$ when $B(t_i)=B(t_{i+1})$). Both proofs also share the density and localization
  step, which differs from the paper: the approximants $h_j$ are continuous
  with compact support (paper: $C^\infty_c$), with $\sum_j\int|h-h_j|^r<\infty$
  and $F=\sum_j(M|h-h_j|)^r$ in place of $\sum_j\|h-h_j\|_r<\infty$ and
  $G=\sum_jM|h-h_j|$; uniformity in $t$ comes from Pólya's theorem on
  monotone partial sums instead of step-function approximation; localization
  to $L^p_{\rm loc}$ uses boundedness of the path; and (18) is read off (17) at
  $t=T$ for $|h|$. In eq. (38) the kernel comparison is $p_{t_i+s}\le
  C\,p_{16t_i+s}$ with disjoint intervals $(16t_i,16t_{i+1}]$ instead of the
  substitution $s=cu$.

**Proposition 5.4.** The paper identifies the limit of
$J_m=\int\nabla F_m(B)\,dB$ through the martingale representation theorem and
$J(t)=\mathbb E[Y|\mathcal F_t]$. The Lean proof constructs the limit directly:
if continuous $L^2$ integrals have $L^1$-Cauchy terminal values and their
integrands converge $ds\otimes d\mathbb P$-a.e., then they converge uniformly
in probability to the general local integral of the limit integrand
(`Stochastic/ItoLimit.lean`, via Doob's weak-$L^1$ inequality, an energy bound
replacing Lenglart's inequality, and Fatou in probability). Locality of
stopped integrals is proved by discrete dyadic stopping rather than optional
stopping. The $L^1$ Cauchy property of $J_m(T)$ is proved directly by
dominated convergence (bounded transition density, Hardy–Littlewood),
without forming the paper's $Y$, and the a.s. uniformly convergent
subsequence comes from an explicit Borel–Cantelli argument.

**Proposition 5.5.** Eq. (28) is proved by a trapezoid decomposition: with
$E_i=\tilde F(b_{i+1})-\tilde F(b_i)-\tfrac12\langle G(b_i)+G(b_{i+1}),\Delta_iB\rangle$,
$S_n(t)=\tilde F(B(t))-\tilde F(x)-(\text{straddling term})-\tfrac12C_n(t)-\sum E_i$, so only
$\sum|E_i|\to0$ and uniform vanishing of the straddling term are needed. On the
interval straddling the evaluation time $t$ ($t_k^n<t<t_{k+1}^n$), continuity
of $t\mapsto\tilde F(B(t))$ on the compact interval $[0,T]$ (from Proposition 5.4)
and vanishing mesh $|\pi_n|\to0$ show that the straddling increment
$\sum_{t_k^n<t<t_{k+1}^n}(\tilde F(B(t))-\tilde F(B(t_k^n)))$ (at most one term)
tends to $0$ uniformly in $t\in[0,T]$. For the trapezoid errors, the smooth
part vanishes by uniform continuity of $\nabla^2F_m$ and bounded quadratic
variation. On the first interval $[0,t_1^n]$ ($b_0^n=x$, $b_1^n=B(t_1^n)$),
continuity of $\tilde F(B(\cdot))$ at $t=0$ controls $\tilde F(b_1^n)-\tilde F(x)\to0$
and finiteness of $G(x)$ controls $\langle G(x),b_1^n-x\rangle\to0$, while the
right-endpoint gradient term $\langle G(b_1^n),b_1^n-x\rangle$ is controlled
by a Taylor estimate based at the right endpoint $b_1^n$ (`tendsto_first_taylor`,
using Theorem 2.1 and Lemma 2.2 at $b_1^n$), finiteness of the Hessian potential
$\int|\nabla^2F(z)|\,\Phi_d(|z-x|)\,dz<\infty$ at the starting point $x$ (Lemma A.1),
and the weighted right-endpoint convergence $|b_1^n-x|^2 M|\nabla^2F|(b_1^n)\to0$
from Theorem 5.2 eq. (20) applied to $M|\nabla^2F|$ at $t=t_1^n\to0$. The
remaining intervals $i\ge1$ are controlled by the remainder bounds of eq. (30)
and Lemma C.1 along a deterministic subsequence. The paper instead proves
$R_n(F,\cdot)\to\tfrac12\int\Delta F(B)$ and uses $\tau_n(t)$. Lemma C.1's
left-endpoint sums also use the alternative truncation step instead of (39)–(40).

**Other results.** Theorem 5.1 uses a direct covariation bound for $C^2_b$
functions (`Main/Theorem51CovariationBound.lean`) instead of the total-variation
argument with $|A_\omega|\le1$. Lemma A.2 bounds the Gaussian majorant directly
at scale $\tau$ instead of scaling to $\tau=1$. In Remark 4.4, $B_{1,2}(\{x\})=0$
for $d\ge2$ (a one-line citation in the paper) is proved with explicit
truncated-kernel test functions. In Remark 4.5, absolute continuity of $F'$ for
$F\in W^{2,1}(\mathbb R)$ is derived from du Bois-Reymond's lemma and
integration by parts instead of being taken as standard.

## What is new

Relative to the paper, the formalization contributes:

- the identification of the false second estimate of Theorem 2.1 in v2,
  now corrected in v3;
- a second, independent proof of Theorem 5.2 (an alternative proof developed for this formalization, whose novelty in the literature is unknown), and a
  machine-checked version of the authors' Appendix B argument;
- a construction of the general local Itô integral with locality and a
  limit theorem that avoids martingale representation;
- Doob's $L^r$ maximal inequality and the von Bahr–Esseen inequality for
  discrete martingales, which Mathlib lacks;
- a complete proof that $E$ is Brownian-polar if and only if $B_{1,2}(E)=0$,
  for arbitrary $E\subset\mathbb R^d$;
- fully formal proofs of the facts the paper cites from [@BH93], of the
  Hardy–Littlewood bound (via Carleson plus a bridge), and of the existence of
  Wiener measure (via vendored BrownianMotion).

No counterexample to a theorem of v3, as the authors intend it, was found.

## Sources, software and AI assistance

All direct and transitive Lake repositories, with their pinned revisions,
are credited in the bibliography; the exact full hashes are in
`lake-manifest.json`. The formalization source is available on GitHub
[@gh-ananova-cont-2026]. The layout of this writeup and its
Markdown-to-LaTeX pipeline follow the ContinuousFOL (Yaacov–Pedersen 2010)
writeup [@gh-yaacov-pedersen-2010], itself descended from the lyasoff2016
and scott1964 pipelines.

Lars Warren Ericson directed and reviewed the development and takes
responsibility for the mathematical claims. As recorded in
`scripts/ai_model_cards.py`, AI assistance came from Grok Bot
[@ai-grok-bot]. Grok Bot wrote the AI paraphrase paper boxes summarizing the v3 passages and wrote the
mathematical-English module summaries from the Lean source. Following COPE
guidance [@COPE24], no AI system is listed as an author.

Rama Cont audited and corrected the paper using the v2 formalization, and v3
acknowledges it. The Lean development and this report were written
independently of the authors, and the report claims no further endorsement by
them.
