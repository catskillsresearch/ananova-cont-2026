# Introduction

@import "WeakPathwiseIto.svg" {code_block=false, caption="Section dependencies from the Lean import graph: arrows point from a prerequisite section to the section that uses it; edges implied by longer paths are omitted. A few reverse imports (an earlier section importing a later helper) are omitted here so the diagram follows the paper order; they appear in the per-section module graphs."}

This formalization reconstructs, in Lean 4 [@lean4; @gh-lean4] on top of
Mathlib [@mathlib2020; @gh-mathlib4], the proofs in Ananova and Cont
[@AnanovaCont2026], *A pathwise Ito formula for weakly differentiable
functions*, arXiv:2608.07365v2. Page references in the green boxes are to
that arXiv PDF. The PDF itself is in `sources/2608.07365v2.pdf`. The arXiv
listing for this version is under the single subject class Probability
(math.PR), with MSC classes 60J45, 31C40, 60J65, 46E35 and 60H99 (from the
arXiv abstract page; the PDF itself does not print an MSC line).

The Lean library `WeakPathwiseIto` follows the paper's section order, and so
does this writeup: after this introduction come the preliminaries (the
shared `Basic/` modules), then §2.1–§5 and Appendices A–B. Each of those
chapters opens with a short orientation, a graph of the Lean modules
belonging to that chapter, and then one subsection per module. Each module
subsection has three parts. A green box restates, in our own words, the part
of the paper that the module formalizes; it is an *AI paraphrase*, not a
quotation, and is marked as such. Next comes an *AI Lean-to-English
translation* of every definition, theorem, lemma and other declaration in
the Lean file, with proofs sketched as the Lean code carries them out. Last,
the complete Lean source of the module is reproduced, with a hyperlink to
the file on GitHub [@gh-ananova-cont-2026].

The main results are all proved, with no `sorry` and no Lean `axiom` beyond
Lean's standard `propext`, `Classical.choice` and `Quot.sound`. No
counterexample to a theorem of the paper, read with the conventions the
authors use, was found. Divergences, added hypotheses and proofs that the
paper omits or mis-cites are recorded in the notes below and in the relevant
module subsections; they are not smoothed over.

## Sources, software and prior formalizations

The evidence-chain papers gathered for the formalization are in `sources/`:

- the paper itself [@AnanovaCont2026];
- Bojarski–Hajłasz [@BH93], the source of Theorems 2.1 and 2.3, Lemma 2.2
  and the precise representative;
- Stein [@Ste70], cited by the paper for Bessel potentials (Definition 2.4);
- Adams–Meyers–Ziemer [@AM73] and Adams [@Adams1974], cited in connection
  with Bessel capacities (the paper's “[AM71]” at $p=1$ is a mismatch: see
  below);
- Meyers [@Meyers1970], used for the equilibrium measure and the
  $B_{1,2}$–$B_{2,1}$ comparison;
- Fukushima [@Fuk93], cited by the paper for Definition 2.8 and
  “polar iff $(1,2)$-polar”, and checked against the printed text;
- Mörters–Peres [@MP], *Brownian Motion* (draft of 25 May 2008), Theorem 8.23,
  whose second-moment argument is adapted in `Bessel/SecondMoment.lean`;
- Kislyakov's survey [@Kislyakov], examined as a stand-in for Carleson 1967
  and not used.

Vendored and Lake dependencies, with pins, are recorded in
`vendor/FROZEN.txt`, `vendor/SOURCES` and `lake-manifest.json`:

- Mathlib at `d888143` [@gh-mathlib4], on Lean v4.36.0-rc1;
- the Carleson project [@gh-carleson], commit `f7487cc`, as a Lake
  dependency, for the Hardy–Littlewood maximal theorem (used in Appendix C;
  Carleson's 1966 Fourier theorem is not used);
- BrownianMotion [@gh-brownian-motion], vendored at `497e5e2`, with the
  documented rename `ENNReal.one_le_toReal_of_ne_top` to avoid a clash with
  Carleson, for the existence of Wiener measure;
- Kolmogorov extension [@gh-kolmogorov], pin `c20f168`, a requirement of
  BrownianMotion;
- a slice of formal-mathfin [@gh-formal-mathfin], vendored for inspection
  and *not* used in the proofs (the paper's Itô integral does not match its
  API; see below);
- Palomar policy [@gh-palomar-policy], an editorial snapshot only.

The Mathlib-only Challenge in `WeakPathwiseItoComparator/` does not import
the vendored libraries. Challenge/Solution packaging follows the Palomar
policy and Comparator conventions [@gh-palomar-policy; @gh-comparator;
@gh-formalization-yaml]. Palomar registration is recorded on the title page
([PALOMAR-2026-12-03-000043](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000043&version=1),
version 1).

## Judgment calls, interpretations and divergences

Statements are meant to have exactly the strength of the paper's: no
hypothesis is added or dropped and no conclusion weakened, except where
noted here and justified from the paper's own text or from a checked
reference.

**Spaces and representatives.** $\mathbb R^d$ is `EuclideanSpace ℝ (Fin d)`;
Hessians are maps $\mathbb R^d\to L(\mathbb R^d,\mathbb R^d)$, with the
operator norm in the occupation seminorm. For $d=1$ (Remarks 4.5 and 5.4),
$\mathbb R$ is identified with $\mathbb R^1$ through the coordinate. Sobolev
spaces are defined from weak derivatives against smooth compactly supported
test functions, with $\|f\|_{W^{k,p}}=\sum_{|\alpha|\le k}\|D^\alpha f\|_{L^p}$.
The Bessel kernel is Stein's subordination integral; the Fourier
characterisation of Definition 2.4 is proved as `besselKernel.fourier_eq`.

**Theorem 2.1 and Lemma 2.2** quantify over every $Q$ that is a cube or a
ball, as in the paper. Both estimates of Theorem 2.1 additionally assume
that $x,y$ are Lebesgue points of $f$, and the second estimate that $x$ is a
Lebesgue point of every component of $\nabla f$. The paper cites [BH93,
Thm. 1], where $Q$ is an open cube, so the averages over $B(x,r)$ eventually
lie in $Q$. Our `IsCubeOrBall` also admits closed $Q$ with $x\in\partial Q$
— the case the paper uses in Theorem 5.1 — and there the estimate fails
without the Lebesgue-point hypothesis. At a Lebesgue point the averages over
$Q\cap B(x,r)$ converge to the precise representative, which restores the
argument; for the $C^2$ functions to which Theorem 5.1 applies it, every
point is a Lebesgue point.

**Theorem 2.1, second estimate (departure).** The paper's printed second
estimate,
$|\tilde f(y)-\tilde f(x)-\nabla\tilde f(x)(y-x)|\le C_d\bigl(I^2_Q(|\nabla^2 f|)(x)+I^2_Q(|\nabla^2 f|)(y)\bigr)$,
is false for $d\ge 2$ even for smooth $f$. We therefore state it as [BH93,
Thm. 2] with $m=2$, which has the extra term
$\operatorname{diam} Q\cdot I^1_Q(|\nabla^2 f|)(x)$, keeping the
Lebesgue-point hypotheses. The paper uses this estimate only in the proof of
eq. (18) in Theorem 5.1; that identity is true, and we prove it directly
(`Main/Eq18.lean`) from uniform continuity of $\nabla^2 H$ and the
occupation identity $\int\mathcal L^{n,i}_\omega=|b-a|^2$, without the false
estimate, obtaining $C_d=1$. The rest of the proof of Theorem 5.1 follows
the paper.

**Theorem 5.2 and Proposition 5.3, representative of $F$ (added hypothesis).**
Both statements evaluate $F$ pointwise along the path, while $W^{2+,p}$ and
$W^{2,1}$ determine $F$ only up to null sets. Without a convention on the
representative, a counterexample is immediate (modify $F$ at the origin, or
in $d=2$ along a line). We add the hypothesis that $F$ equals its precise
representative at every Lebesgue point. This is the paper's implicit
convention, and it is satisfied by the precise representative of any $F$.

**Section 4.2 seminorm helpers.** `occupationSeminorm.add_le` and the
estimates (10) and (11) carry standing assumptions that the paper leaves
implicit: additivity assumes $f,g$ are a.e.-strongly measurable (for
non-measurable integrands Lean's $\int^-$ is merely superadditive), and
(10), (11) assume $\omega$ is continuous on $[0,T]$ (Section 4.1 takes
$\omega\in C[0,T]$; without continuity the oscillation can vanish vacuously
and (10) fails).

**Indexing.** Partitions $(\pi_n)_{n\ge 1}$ and approximating sequences
$(F_m)_{m\ge 1}$ are Lean sequences on $\mathbb N$ whose entry at $0$ is
unconstrained. Assumptions 1 and 2, and the conditions in eq. (8),
Theorem 5.2 and Lemma B.2, are imposed for $n,m\ge 1$ only. In the
Proposition 5.3 assembly, a strictly increasing subsequence is sometimes
indexed as $\phi(m)=\phi_0(m+1)$ so that the Lean `ℕ`-indexed sequence
starts at a term the paper would call the first.

**$d=0$.** Lean's `EuclideanSpace ℝ (Fin d)` admits $d=0$. Several lemmas
that the paper states for $d\ge 1$ (volume of balls, heat-kernel bounds,
some occupation integrals) are proved separately in the $d=0$ case, where
$\mathbb R^0$ is a point and the claims are trivial or need a slightly
different identity. This is a gap in our sketch relative to the paper's
silent assumption $d\ge 1$, not a change to a paper statement. Where a
lemma such as `setIntegral_closedBall_eq_ball` needs $d>0$ for the sphere
to be null, that hypothesis is stated.

**Mesh.** Section 3 defines the mesh as
$\sup\{|t_{i+1}-t_i|: i=1,\dots,m(n)-1\}$ (omitting the first interval),
while Assumption 1 uses $\max_i$. We use $\max_i$ throughout.

**Corollary 3.2** carries hypothesis (6). Section 3 states that in the
sequel a sequence of partitions is fixed and (6) is assumed, so this is a
standing assumption, not an addition.

**Lemma B.2 typo.** The paper prints an integral whose integrand does not
depend on the integration variable, so the literal reading is $T$ times a
Riemann sum. We state `lemma_B_2` with the Riemann sum (the $p=1$ case of
the Section 4.2 seminorm, which is how Appendix C uses it), and prove
`lemma_B_2_literal` from it. For $T>0$ the two conclusions are equivalent.
The B.2 proof never uses the paper's hypothesis that each $h_m\in L^1$; we
keep the hypothesis because it is in the paper's statement.

**Canonical Wiener space.** $\Omega=C([0,T],\mathbb R^d)$ with its Borel
$\sigma$-algebra, $B$ the coordinate process, and $\mathbb P_x$ the law of
$d$-dimensional Brownian motion from $x$, whose existence is proved from the
vendored BrownianMotion construction. Polar sets (Definition 2.8) refer to
times $t\in(0,T]$ of this $\Omega$.

**Itô integral (Proposition 5.3).** The vendored MathFin integral does not
match the paper: it is scalar, against one real Brownian motion, in that
motion's natural filtration, and wants bounded or path-continuous
integrands. The paper's $\int\nabla F(B)\,dB$ is $d$-dimensional, adapted
to the joint filtration, and for $F\in W^{1,2}_{\mathrm{loc}}$ the integrand
is only locally square integrable. We therefore define `IsItoIntegral` as
the standard $L^2_{\mathrm{loc}}$ Itô integral [@KS91, §3.2.D; @RY99, IV.2]:
the limit in probability of elementary predictable integrals. The Brownian
motion itself is Mathlib's `IsBrownianReal`.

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

**Definition 2.8 and “polar iff $(1,2)$-polar”.** As already stated in the
Abstract, the paper attributes both to [@Fuk93, p. 25], which contains
neither. We keep Definition 2.8 and prove the equivalence for arbitrary
$E\subset\mathbb R^d$. The finite-energy step (P2) is not proved in the
paper; Adams–Hedberg [@AH96, Thm 2.2.7] use minimax, and we use Meyers'
equilibrium measures on shrinking compact neighbourhoods. The
second-moment step (P3) follows the skeleton of [@MP, Thm 8.23] but not
its hypotheses (that theorem is for transient Brownian motion, $d\ge 2$,
and Martin capacity; we need a fixed horizon $T$, every $d$, and $B_{1,2}$).
The adaptation is in `Bessel/SecondMoment.lean`.

**Remark 5.4.** The paper states the sufficient condition
$1+s>d(1/p-1/2)$ and the case $p\ge 2$, and the $d=1$ characterisation and
the non-implication, without proof. The comparison with [@FP00] is informal
and is not formalized. The proof we give is ours: Hölder on compact sets
for $p\ge 2$; for $1<p<2$, the fractional embedding $W^{s,p}\subset
L^{dp/(d-sp)}$ after Di Nezza–Palatucci–Valdinoci [@DNPV12], then
Gagliardo–Nirenberg–Sobolev, with $d=0,1$ handled separately.

**Remark 4.4** is stated for $r\in(1,\infty]$ (weak-$*$ at $r=\infty$). Its
last paragraph (“does not in general characterise all of
$\mathcal W^2_{\omega,\pi}$”) is an informal comment and is not formalized.
**Remark 4.5** makes two readings explicit: $F$ is its continuous
representative, and “whenever both pathwise constructions apply” is the
hypothesis that the Davis–Obłój–Siorpaes formula holds with the same
pathwise integral.

## What is new

Relative to the paper, the formalization contributes:

- a complete, machine-checked proof that $E$ is Brownian-polar in the sense
  of Definition 2.8 if and only if $B_{1,2}(E)=0$, for arbitrary
  $E\subset\mathbb R^d$, filling the incorrect citation of [@Fuk93];
- a complete proof of the sufficient condition in Remark 5.4, which the
  paper states without proof;
- a direct proof of eq. (18) that avoids the false printed form of
  Theorem 2.1's second estimate;
- a custom $d$-dimensional $L^2_{\mathrm{loc}}$ Itô integral, because no
  vendored definition matched the paper;
- fully formal proofs of the “black box” facts the paper cites from
  [@BH93], of the Hardy–Littlewood bound (via Carleson plus a bridge), and
  of the existence of Wiener measure (via vendored BrownianMotion).

No new analytical counterexample to a theorem of the paper, as the authors
intend it, was found.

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
[@ai-grok-bot]. Grok Bot wrote the paraphrased paper boxes and the
mathematical-English module summaries from the Lean source. Following COPE
guidance [@COPE24], no AI system is listed as an author.

Anna Ananova and Rama Cont did not participate in, review or endorse this
formalization. They have not been contacted about it.
