# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
"""Paper paraphrases, module titles, section blurbs and alignment notes
for the WeakPathwiseIto writeup scaffold."""

from __future__ import annotations

SECTION_BLURBS = {
    "Preliminaries": (
        "Shared Lean infrastructure used throughout the formalization: the "
        "space $\\mathbb R^d$, partitions of $[0,T]$, cubes and balls, "
        "bounded $C^k$ functions, classical Hessians, weak $L^r$ convergence, "
        "and the oscillation modulus of Section 4. The library root "
        "`WeakPathwiseIto.lean` re-exports every public module."
    ),
    "Section21": (
        "Paper §2.1 (arXiv pp. 6–7) recalls weak derivatives, the Sobolev "
        "spaces $W^{k,p}$ and $W^{2+s,p}$, precise representatives (eq. (3)), "
        "the truncated maximal function $M_R$, and the pointwise estimates "
        "Theorems 2.1 and 2.3 and Lemma 2.2, following Bojarski–Hajłasz."
    ),
    "Section22": (
        "Paper §2.2 (arXiv pp. 7–8) introduces the Bessel kernel and Bessel "
        "potential spaces, the capacity $B_{\\alpha,p}$, the canonical Wiener "
        "space, and polar sets (Definition 2.8), together with Theorems 2.6 "
        "and 2.9. The equivalence of polarity and $B_{1,2}$-nullity is proved "
        "here; the paper's citation of Fukushima for that equivalence does "
        "not support it (see the Introduction)."
    ),
    "Section3": (
        "Paper §3 (arXiv pp. 9–10) treats continuous paths of finite quadratic "
        "variation along a sequence of partitions, the Föllmer integral, "
        "pathwise covariation, and the $C^2$ change-of-variable formula "
        "(Proposition 3.1, Corollary 3.2)."
    ),
    "Section4": (
        "Paper §4 (arXiv pp. 11–14) defines discrete weighted occupation "
        "densities (eq. (7)), compares them to the weighted occupation "
        "measure (Lemma 4.2), introduces the occupation seminorm and the "
        "path-dependent space $\\mathcal W^2_{\\omega,\\pi}$ (Definition 4.3), "
        "and records Remarks 4.4 and 4.5."
    ),
    "Section5": (
        "Paper §5 (arXiv pp. 15–24) is the main body: the pathwise integral "
        "and covariation (eqs. (15)–(16)), Assumptions 1 and 2, the pathwise "
        "Itô formula in $\\mathcal W^2_{\\omega,\\pi}$ (Theorem 5.1), Sobolev "
        "traces along Brownian paths (Theorem 5.2), identification with the "
        "Itô integral (Proposition 5.3), and Remark 5.4."
    ),
    "Appendix": (
        "Appendices A and B (arXiv pp. 25–36) give $L^q$ estimates for "
        "quadratic Brownian sums (Lemma A.1) and the technical lemmas B.1 "
        "and B.2 on potentials and occupation integrals along Brownian paths, "
        "together with the heat-kernel and profile estimates (32)–(35)."
    ),
}

MODULE_TITLES = {
    "ROOT": "Library root",
    "Basic/Rd": "Euclidean space $\\mathbb R^d$",
    "Basic/Partition": "Partitions of $[0,T]$",
    "Basic/IsCubeOrBall": "Cubes and balls",
    "Basic/ContDiffBounded": "Bounded $C^k$ functions",
    "Basic/SmoothHessian": "The classical Hessian",
    "Basic/WeakLpTendsto": "Weak and weak-$*$ $L^r$ convergence",
    "Basic/FunctionOscillation": "The oscillation modulus",
    "Sobolev/IsWeakDerivative": "Weak derivatives",
    "Sobolev/WeakDerivativeBasic": "Basic facts about weak derivatives",
    "Sobolev/IsWeakGradient": "The weak gradient",
    "Sobolev/IsWeakHessian": "The weak Hessian",
    "Sobolev/MemW": "The Sobolev space $W^{k,p}$",
    "Sobolev/MemWLoc": "The local Sobolev space $W^{k,p}_{\\mathrm{loc}}$",
    "Sobolev/MemW2PlusS": "The space $W^{2+s,p}$",
    "Sobolev/MemW2Plus": "The space $W^{2+,p}$",
    "Sobolev/IsLebesguePoint": "Lebesgue points",
    "Sobolev/PreciseRepresentative": "The precise representative (eq. (3))",
    "Sobolev/LocalMaximalFunction": "The truncated maximal function $M_R$",
    "Sobolev/HardyLittlewood": "The Hardy–Littlewood bound for $M_1$",
    "Sobolev/Theorem21": "Theorem 2.1",
    "Sobolev/Theorem21First": "Theorem 2.1, first estimate: proof steps",
    "Sobolev/Theorem21Second": "Theorem 2.1, second estimate: proof steps",
    "Sobolev/Lemma22": "Lemma 2.2",
    "Sobolev/Theorem23": "Theorem 2.3",
    "Sobolev/Theorem23Steps": "Theorem 2.3: proof steps",
    "Bessel/BesselKernel": "The Bessel kernel (Definition 2.4)",
    "Bessel/BesselSpace": "Bessel potential spaces (Definition 2.5)",
    "Bessel/NonnegPotential": "The potential $g_\\alpha\\star h$ (Definition 2.7)",
    "Bessel/NonnegPotentialBasic": "Basic facts about nonnegative potentials",
    "Bessel/Young": "Young's inequality for Bessel potentials",
    "Bessel/BesselCapacity": "Bessel capacity (Definition 2.7)",
    "Bessel/CanonicalWienerSpace": "Canonical Wiener space",
    "Bessel/WienerLawExists": "Existence of the Wiener law $\\mathbb P_x$",
    "Bessel/IsBrownianPolar": "Polar sets (Definition 2.8)",
    "Bessel/Capacitability": "Choquet capacitability of $B_{1,2}$",
    "Bessel/FiniteEnergy": "Finite-energy measures on compact sets",
    "Bessel/SecondMoment": "Second-moment hitting bound",
    "Bessel/HittingSteps": "Hitting probabilities and excessive functions",
    "Bessel/Theorem26": "Theorem 2.6",
    "Bessel/Theorem26Steps": "Theorem 2.6: proof steps",
    "Bessel/Theorem29": "Theorem 2.9",
    "Bessel/Theorem29Steps": "Theorem 2.9: proof steps",
    "Smooth/DiscreteQuadraticVariation": "Discrete quadratic variation (eq. (5))",
    "Smooth/HasScalarQuadraticVariation": "Scalar quadratic variation along $\\pi$",
    "Smooth/HasQuadraticVariation": "Matrix quadratic variation",
    "Smooth/PathOscillation": "Vanishing path oscillation (eq. (6))",
    "Smooth/FollmerIntegral": "The Föllmer integral",
    "Smooth/PathwiseCovariation": "Pathwise covariation",
    "Smooth/FollmerItoFormula": "Föllmer's $C^2$ Itô formula",
    "Smooth/Proposition31": "Proposition 3.1",
    "Smooth/Corollary32": "Corollary 3.2",
    "Occupation/OccupationConstant": "The dimensional constant $c_d$ (eq. (7))",
    "Occupation/IncrementBall": "Increment balls $Q_i^n$",
    "Occupation/DiscreteOccupationDensity": "Discrete occupation densities (eq. (7))",
    "Occupation/WeightedOccupationMeasure": "The weighted occupation measure",
    "Occupation/Lemma42": "Lemma 4.2",
    "Occupation/DiscreteSeminorm": "The discrete seminorm $\\|h\\|_{n,p,\\omega}$",
    "Occupation/OccupationSeminorm": "The occupation seminorm, (10) and (11)",
    "Occupation/ApproximatingSequence": "Approximating sequences (eq. (8))",
    "Occupation/PathwiseSobolevSpace": "The path-dependent space (Definition 4.3)",
    "Occupation/Remark44": "Remark 4.4",
    "Occupation/DiscreteLocalTime": "Discrete local times of [DOS18]",
    "Occupation/Remark45": "Remark 4.5",
    "Occupation/NormalizedQuadraticDensity": "The density $\\rho_{n,\\omega}$ (eq. (28))",
    "Main/WeakCovariation": "Weak pathwise covariation (eq. (15))",
    "Main/WeakPathwiseIntegral": "The weak pathwise integral (eq. (16))",
    "Main/BalancedPartitions": "Assumption 1 (balanced partitions)",
    "Main/GeometricMeshDecay": "Assumption 2 and the sums (30), (31)",
    "Main/Eq18": "The bound (18) for $C^2_b$ functions",
    "Main/Theorem51": "Theorem 5.1",
    "Main/Theorem51Steps": "Theorem 5.1: proof steps",
    "Main/Theorem52": "Theorem 5.2",
    "Main/Theorem52Steps": "Theorem 5.2: proof steps",
    "Main/Theorem52Mollify": "Theorem 5.2: mollification (Appendix C)",
    "Main/Theorem52PathSteps": "Theorem 5.2: pathwise steps",
    "Main/IsItoIntegral": "The Itô integral",
    "Main/IsL2ItoIntegral": "The $L^2$ Itô integral",
    "Main/IsLocalItoIntegral": "The local Itô integral",
    "Main/IsProgressive": "Progressively measurable integrands",
    "Main/ItoL2Theory": "Martingale and BDG theory for the $L^2$ integral",
    "Main/ItoRiemannSum": "Itô Riemann sums",
    "Main/PartitionEta": "The left grid point $\\eta_n$",
    "Main/ExitTime": "Exit times $\\tau_R$",
    "Main/DoobL2": "Doob's $L^2$ maximal inequality",
    "Main/SmoothItoAt": "The smooth Itô formula at a time $t$",
    "Main/Proposition53": "Proposition 5.3",
    "Main/Proposition53Steps": "Proposition 5.3: route A",
    "Main/Proposition53Proof": "Proposition 5.3: proof steps C–E",
    "Main/Proposition53Assembly": "Proposition 5.3: assembly",
    "Main/Remark54": "Remark 5.4",
    "Main/Remark54DimOne": "Remark 5.4 in dimension one",
    "Main/Remark54NotImplied": "Remark 5.4: the non-implication",
    "Main/Remark54Sufficient": "Remark 5.4: the sufficient condition",
    "Appendix/GaussianMoment": "The Gaussian moment $c_{q,d}$",
    "Appendix/LemmaA1": "Lemma A.1",
    "Appendix/HeatKernel": "The heat kernel and estimates (32), (34), (35)",
    "Appendix/PotentialProfile": "The profile $\\nu$ (eq. (33))",
    "Appendix/LemmaB1": "Lemma B.1",
    "Appendix/LemmaB1Steps": "Lemma B.1: proof steps",
    "Appendix/LemmaB2": "Lemma B.2",
    "Appendix/LemmaB2Steps": "Lemma B.2: proof steps",
}

ALIGNMENT = {
    "Sobolev/Theorem21": (
        "The first estimate carries Lebesgue-point hypotheses on $x,y$ that "
        "the paper leaves implicit when it specialises [BH93, Thm. 1] to "
        "closed cubes and balls (including $x\\in\\partial Q$, the case used "
        "in Theorem 5.1). The second estimate is not formalized as printed: "
        "that inequality is false for $d\\ge 2$ even for smooth $f$. We use "
        "[BH93, Thm. 2] with $m=2$, which has the extra term "
        "$\\operatorname{diam} Q\\cdot I^1_Q(|\\nabla^2 f|)(x)$."
    ),
    "Sobolev/Theorem21Second": (
        "Departure from the paper's printed second estimate of Theorem 2.1, "
        "which is false; we follow [BH93, Thm. 2] with $m=2$. See the "
        "Introduction and the notes under Theorem 2.1. Equation (18), the "
        "only later use of this estimate, is proved directly in `Main/Eq18.lean`."
    ),
    "Sobolev/HardyLittlewood": (
        "The uncentred maximal theorem is imported from the Carleson project, "
        "not from Mathlib at our pin. Carleson's maximal function averages "
        "over all balls containing $x$; the paper's $M_1$ uses centred balls "
        "of radius $<1$. A two-lemma bridge gives $M_1 f\\le Mf$ and the "
        "$L^p$ bound used in Appendix C."
    ),
    "Bessel/BesselCapacity": (
        "The paper cites “[AM71]” for comparisons that would include $p=1$. "
        "Adams–Meyers–Ziemer (1973) treat only $p>1$. The comparison "
        "$B_{1,2}(A)\\le Q\\cdot B_{2,1}(A)$ is proved from [AM73] at $p=2$ "
        "together with Meyers (1970) and Fubini duality. Statement unchanged; "
        "reference changed."
    ),
    "Bessel/IsBrownianPolar": (
        "Definition 2.8 and the equivalence “polar iff $(1,2)$-polar” are "
        "attributed by the paper to [Fuk93, p. 25], which contains neither. "
        "We keep the paper's definition and give a new mechanically checked "
        "proof of the equivalence for arbitrary $E\\subset\\mathbb R^d$ "
        "(`iff_isNull`), via a Borel hull, Choquet capacitability, a "
        "finite-energy equilibrium measure, and a second-moment hitting bound."
    ),
    "Bessel/FiniteEnergy": (
        "The paper gives no proof of this step. Adams–Hedberg use minimax; "
        "we use Meyers' equilibrium measures on shrinking compact "
        "neighbourhoods. Route divergence only; the statement is the one "
        "needed for `iff_isNull`."
    ),
    "Bessel/SecondMoment": (
        "Adapted from Mörters–Peres Theorem 8.23, which is stated for "
        "transient Brownian motion, $d\\ge 2$, and Martin capacity, and "
        "explicitly excludes a fixed horizon. We need a fixed horizon $T$, "
        "every dimension $d$, and Bessel capacity $B_{1,2}$. The skeleton "
        "is kept; the kernel bounds are replaced. In $d=0$ the diagonal is "
        "not Lebesgue-null, and a separate subgoal covers that case (a gap "
        "in our sketch, not a paper divergence)."
    ),
    "Occupation/OccupationSeminorm": (
        "The helpers `add_le` and the estimates (10), (11) carry standing "
        "assumptions the paper leaves implicit: a.e.-strong measurability of "
        "the integrands (without it Lean's $\\int^-$ is merely superadditive) "
        "and continuity of $\\omega$ on $[0,T]$ (as in Section 4.1; otherwise "
        "(10) can fail). These additions were approved."
    ),
    "Main/Eq18": (
        "Departure from the paper's proof of (18), which applied the false "
        "printed second estimate of Theorem 2.1 to each increment. The "
        "identity (18) itself holds and is proved directly from uniform "
        "continuity of $\\nabla^2 H$ and $\\int\\mathcal L^{n,i}_\\omega=|b-a|^2$, "
        "with $C_d=1$."
    ),
    "Main/Theorem52": (
        "Adds the hypothesis that $F$ equals its precise representative at "
        "Lebesgue points. Without a convention on the representative, "
        "pointwise evaluation along the path admits a counterexample "
        "(modify $F$ at the origin). This is the paper's implicit convention "
        "and is satisfied by any precise representative."
    ),
    "Main/Proposition53": (
        "The same precise-representative hypothesis as Theorem 5.2. The Itô "
        "integral is our own `IsItoIntegral` (standard $L^2_{\\mathrm{loc}}$ "
        "integral): vendored MathFin does not match the paper's "
        "$d$-dimensional, merely locally square-integrable integrand. In the "
        "assembly, a subsequence is sometimes indexed as $\\phi(m)=\\phi_0(m+1)$ "
        "so a Lean $\\mathbb N$-indexed sequence starts at the paper's first term."
    ),
    "Main/Remark54": (
        "The paper states the $d=1$ characterisation, the non-implication, "
        "the sufficient condition $1+s>d(1/p-1/2)$ and the case $p\\ge 2$, "
        "without proof. The comparison with [FP00] is informal and is not "
        "formalized. The proofs below are ours."
    ),
    "Main/Remark54Sufficient": (
        "The paper states the sufficient condition without proof. Our route: "
        "Hölder on compact sets for $p\\ge 2$; for $1<p<2$, the fractional "
        "Sobolev embedding of Di Nezza–Palatucci–Valdinoci, then "
        "Gagliardo–Nirenberg–Sobolev; $d=0,1$ are handled separately."
    ),
    "Appendix/LemmaB2": (
        "The paper prints an integral whose integrand does not depend on the "
        "integration variable (literal reading: $T$ times a Riemann sum). We "
        "state `lemma_B_2` with the Riemann sum (the $p=1$ case of the "
        "Section 4.2 seminorm) and prove `lemma_B_2_literal` from it; for "
        "$T>0$ the conclusions are equivalent. The proof never uses the "
        "hypothesis $h_m\\in L^1$; we keep it because it is in the paper's "
        "statement."
    ),
    "Basic/Partition": (
        "Section 3 defines the mesh as $\\sup\\{|t_{i+1}-t_i|:i=1,\\dots,m(n)-1\\}$ "
        "(omitting the first interval), while Assumption 1 uses $\\max_i$. We "
        "use $\\max_i$ throughout."
    ),
    "Occupation/Remark44": (
        "Formalized for $r\\in(1,\\infty]$, with weak-$*$ convergence at "
        "$r=\\infty$. The last paragraph of the remark (that the occupation "
        "density does not in general characterise all of $\\mathcal W^2_{\\omega,\\pi}$) "
        "is an informal comment and is not formalized."
    ),
    "Occupation/Remark45": (
        "Two readings are made explicit: $F$ is its continuous representative, "
        "and “whenever both pathwise constructions apply” is the hypothesis "
        "that the Davis–Obłój–Siorpaes formula holds with the same pathwise "
        "integral (eq. (16))."
    ),
}

def _box(page, ref, text):
    return {"page": page, "ref": ref, "text": text}


PAPER_BOXES: dict[str, list[dict]] = {
    "Basic/Partition": [
        _box(9, "Section 3, partitions and mesh",
             r"A partition of $[0,T]$ is a finite set $\pi=\{0=t_0<t_1<\cdots<t_m=T\}$. "
             r"The mesh $|\pi|$ is the length of the longest interval. The paper's "
             r"Section 3 writes the mesh as a supremum that omits the first interval; "
             r"Assumption 1 uses the maximum over all intervals, and that is the "
             r"definition formalized here.")
    ],
    "Basic/IsCubeOrBall": [
        _box(6, "Section 2.1, cubes or balls $Q$",
             r"The pointwise inequalities of §2.1 are stated for a set $Q$ that is "
             r"either a cube or a ball in $\mathbb R^d$, containing the two points "
             r"under comparison. Both open and closed, Euclidean balls and "
             r"axis-parallel cubes are included.")
    ],
    "Basic/ContDiffBounded": [
        _box(9, "Section 3, $C^k_b$",
             r"The $C^2$ change-of-variable formula is stated for functions that are "
             r"twice continuously differentiable with bounded derivatives, written "
             r"$C^2_b$ in the paper.")
    ],
    "Basic/FunctionOscillation": [
        _box(11, "Section 4, oscillation",
             r"The oscillation of a function $\varphi$ at scale $\delta$ is "
             r"$\mathrm{osc}(\varphi,\delta)=\sup\{\|\varphi(x)-\varphi(y)\|:|x-y|\le\delta\}$, "
             r"used to compare discrete occupation densities with the weighted "
             r"occupation measure.")
    ],
    "Basic/WeakLpTendsto": [
        _box(13, "Remarks 4.4 and 4.5, weak $L^r$ convergence",
             r"Remarks 4.4 and 4.5 speak of weak convergence in $L^r$, read as "
             r"weak-$*$ convergence when $r=\infty$.")
    ],
    "Sobolev/IsWeakDerivative": [
        _box(6, "Section 2.1, weak derivatives",
             r"A locally integrable function $g$ is a weak derivative of $f$ of "
             r"multi-index $\alpha$ if integration by parts against every smooth "
             r"compactly supported test function holds in the usual way.")
    ],
    "Sobolev/MemW": [
        _box(6, "Section 2.1, $W^{k,p}(\\mathbb R^d)$",
             r"The Sobolev space $W^{k,p}(\\mathbb R^d)$ consists of functions in $L^p$ "
             r"all of whose weak derivatives up to order $k$ also lie in $L^p$.")
    ],
    "Sobolev/MemWLoc": [
        _box(23, "Remark 5.4, $W^{1,2}_{\\mathrm{loc}}$",
             r"The additional assumption $F\\in W^{1,2}_{\\mathrm{loc}}(\\mathbb R^d)$ "
             r"in Proposition 5.3 means that $F$ and its weak gradient are locally "
             r"square integrable. In dimension one this is local absolute continuity "
             r"with $F'\\in L^2_{\\mathrm{loc}}(\\mathbb R)$.")
    ],
    "Sobolev/MemW2PlusS": [
        _box(16, "Section 5.2 / Remark 5.4, $W^{2+s,p}$",
             r"The space $W^{2+s,p}(\\mathbb R^d)$ consists of functions in $W^{2,p}$ "
             r"whose weak Hessian belongs to the Slobodeckij (fractional Sobolev) "
             r"space $W^{s,p}$. The union over $s\\in(0,1)$ is written $W^{2+,p}$.")
    ],
    "Sobolev/MemW2Plus": [
        _box(16, "Section 5.2, $W^{2+,p}$",
             r"$W^{2+,p}(\\mathbb R^d)$ is the union of $W^{2+s,p}(\\mathbb R^d)$ over "
             r"$s\\in(0,1)$. Functions in this space, intersected with $W^{2,1}$, are "
             r"the Sobolev class appearing in Theorem 5.2.")
    ],
    "Sobolev/PreciseRepresentative": [
        _box(6, "eq. (3), precise representative",
             r"The precise representative of a locally integrable function $g$ is "
             r"$\\tilde g(x)=\\limsup_{r\\to 0}\\,\\mathrm{avg}_{B(x,r)}g$. At every "
             r"Lebesgue point this coincides with the Lebesgue value of $g$.")
    ],
    "Sobolev/LocalMaximalFunction": [
        _box(6, "Section 2.1, $M_R f$",
             r"The truncated Hardy–Littlewood maximal function is "
             r"$M_R f(x)=\\sup_{r<R}\\,\\mathrm{avg}_{B(x,r)}|f|$.")
    ],
    "Sobolev/Theorem21": [
        _box(6, "Theorem 2.1",
             r"For $f\\in W^{1,1}(\\mathbb R^d)$ and a cube or ball $Q$, the first "
             r"estimate bounds $|\\tilde f(y)-\\tilde f(x)|$ by a constant times the "
             r"sum of the Riesz potentials $I^1_Q(|\\nabla f|)$ at $x$ and at $y$. "
             r"A second, second-order estimate is stated for $f\\in W^{2,1}$. The "
             r"paper cites Bojarski–Hajłasz as the source of both.")
    ],
    "Sobolev/Lemma22": [
        _box(6, "Lemma 2.2",
             r"A comparison of the truncated maximal function on a ball with an "
             r"integral of $|f|$ against a kernel $|x-z|^{-d}$, used in the proofs "
             r"of the pointwise inequalities, following [BH93, Lemma 3].")
    ],
    "Sobolev/Theorem23": [
        _box(6, "Theorem 2.3",
             r"Pointwise estimates in the same spirit as Theorem 2.1, now with the "
             r"maximal function $M_1$ on the right-hand side, again after "
             r"Bojarski–Hajłasz (their Theorem 3).")
    ],
    "Bessel/BesselKernel": [
        _box(7, "Definition 2.4",
             r"The Bessel kernel $g_\\alpha$ on $\\mathbb R^d$ is given by Stein's "
             r"subordination formula, as an integral of Gaussians against a Gamma "
             r"density. It is radial, positive, and integrable, and its Fourier "
             r"transform is $(1+4\\pi^2|\\xi|^2)^{-\\alpha/2}$.")
    ],
    "Bessel/BesselSpace": [
        _box(7, "Definition 2.5",
             r"The Bessel potential space $L^{\\alpha,p}$ consists of functions of "
             r"the form $g_\\alpha\\star f$ with $f\\in L^p$, with the convention "
             r"$g_0\\star f=f$.")
    ],
    "Bessel/BesselCapacity": [
        _box(8, "Definition 2.7",
             r"For $p\\in[1,\\infty]$ and $\\alpha>0$, the Bessel $(\\alpha,p)$-capacity "
             r"of a set $E$ is the infimum of $\|h\|_p^p$ over nonnegative $h$ whose "
             r"potential $g_\\alpha\\star h$ dominates the indicator of $E$. A set is "
             r"$(\\alpha,p)$-polar when this capacity vanishes.")
    ],
    "Bessel/NonnegPotential": [
        _box(8, "Definition 2.7, the potential $g_\\alpha\\star h$",
             r"The potential appearing in the definition of Bessel capacity is the "
             r"convolution $g_\\alpha\\star h$, allowed to take the value $+\\infty$.")
    ],
    "Bessel/CanonicalWienerSpace": [
        _box(8, "Section 2.2, canonical Wiener space",
             r"The canonical space is $\\Omega=C([0,T],\\mathbb R^d)$ with its Borel "
             r"$\\sigma$-algebra, $B$ the coordinate process, and $\\mathbb P_x$ the "
             r"law of $d$-dimensional Brownian motion starting at $x$.")
    ],
    "Bessel/IsBrownianPolar": [
        _box(8, "Definition 2.8",
             r"A set $E\\subset\\mathbb R^d$ is called polar if, for every starting "
             r"point $x$, Brownian motion starting at $x$ almost surely never visits "
             r"$E$ at a positive time. The paper asserts that this is equivalent to "
             r"$E$ being $(1,2)$-polar, citing [Fuk93, p. 25].")
    ],
    "Bessel/Theorem26": [
        _box(7, "Theorem 2.6",
             r"For $k\\in\\mathbb N$ and $1<p<\\infty$, the Sobolev space $W^{k,p}$ "
             r"coincides with the Bessel potential space $L^{k,p}$, with equivalent "
             r"norms.")
    ],
    "Bessel/Theorem29": [
        _box(8, "Theorem 2.9",
             r"A Bessel-potential form of the Hardy–Littlewood maximal inequality: "
             r"the maximal function of a potential is controlled, outside a set of "
             r"small capacity, by a constant times the potential of $|f|$.")
    ],
    "Smooth/HasScalarQuadraticVariation": [
        _box(9, "eq. (5), quadratic variation along $\\pi$",
             r"A continuous path $x$ has (scalar) quadratic variation along a "
             r"sequence of partitions $\\pi=(\\pi_n)$ if the discrete sums of squared "
             r"increments converge, for every $t\\in[0,T]$, to a continuous increasing "
             r"limit $[x]_\\pi(t)$.")
    ],
    "Smooth/HasQuadraticVariation": [
        _box(9, "Section 3, matrix quadratic variation",
             r"In several dimensions the quadratic variation is the $S^d_+$-valued "
             r"path whose entries are obtained by polarization from the scalar "
             r"quadratic variations of the coordinate processes (and of their sums).")
    ],
    "Smooth/PathOscillation": [
        _box(10, "eq. (6)",
             r"Along the sequence $\\pi_n$, the path oscillation on each increment "
             r"is required to vanish as $n\\to\\infty$: the path does not oscillate "
             r"more than the mesh on the intervals of $\\pi_n$. This is assumed "
             r"throughout §3 once it has been stated.")
    ],
    "Smooth/FollmerIntegral": [
        _box(10, "Section 3, Föllmer integral",
             r"The pathwise (Föllmer) integral of a left-endpoint integrand along "
             r"$\\pi$ is the limit of the corresponding Riemann sums, when that "
             r"limit exists.")
    ],
    "Smooth/Proposition31": [
        _box(10, "Proposition 3.1",
             r"For $F\\in C^2_b(\\mathbb R^d)$ and a path of finite quadratic variation "
             r"along $\\pi$ satisfying (6), the Föllmer–Itô formula holds: "
             r"$F(x(t))-F(x(0))$ equals the pathwise integral of $\\nabla F(x)$ plus "
             r"one half of the covariation $[\\nabla F(x),x]_\\pi(t)$.")
    ],
    "Smooth/Corollary32": [
        _box(10, "Corollary 3.2",
             r"Under the same hypotheses as Proposition 3.1, the pathwise integral "
             r"and the covariation exist, and the change-of-variable formula holds "
             r"for every $t\\in[0,T]$.")
    ],
    "Occupation/DiscreteOccupationDensity": [
        _box(11, "eq. (7)",
             r"The discrete weighted occupation density $\\mathcal L^{\\pi_n}_\\omega$ "
             r"is a sum, over the increments of $\\pi_n$, of a normalised indicator "
             r"of the ball (or interval, in $d=1$) with diameter "
             r"$[\\omega(t_i),\\omega(t_{i+1})]$, scaled by the squared increment and "
             r"a dimensional constant $c_d$.")
    ],
    "Occupation/Lemma42": [
        _box(11, "Lemma 4.2",
             r"The discrete occupation densities can be compared to the weighted "
             r"occupation measure $\\mu^T_\\omega$ of the path. Integrals of a "
             r"uniformly continuous test function against $\\mathcal L^{\\pi_n}_\\omega$ "
             r"converge to the integral against $\\mu^T_\\omega$, up to an oscillation "
             r"error that vanishes with the mesh when (6) holds.")
    ],
    "Occupation/OccupationSeminorm": [
        _box(12, "Section 4.2, seminorm, (10), (11)",
             r"The occupation seminorm of a function $h$ along $(\\omega,\\pi)$ is the "
             r"liminf (or limsup, according to the use) of the integrals of $|h|$ "
             r"against the discrete occupation densities. The paper records elementary "
             r"comparisons (10) and (11) with a maximal function and with the discrete "
             r"seminorm.")
    ],
    "Occupation/PathwiseSobolevSpace": [
        _box(13, "Definition 4.3",
             r"The path-dependent Sobolev space $\\mathcal W^2_{\\omega,\\pi}$ consists "
             r"of functions in $W^{2,1}(\\mathbb R^d)$ that admit a smooth approximating "
             r"sequence whose Hessians are Cauchy in the occupation seminorm "
             r"(eq. (8)). It is along this sequence that the pathwise integral and "
             r"covariation of §5 are constructed.")
    ],
    "Occupation/ApproximatingSequence": [
        _box(13, "eq. (8)",
             r"An approximating sequence for $F\\in\\mathcal W^2_{\\omega,\\pi}$ is a "
             r"sequence of smooth functions $F_m$ converging to $F$ in $W^{2,1}$ "
             r"and whose Hessians form a Cauchy sequence in the occupation seminorm.")
    ],
    "Occupation/Remark44": [
        _box(13, "Remark 4.4",
             r"If the discrete occupation densities converge weakly in $L^r$ "
             r"($r\\in(1,\\infty]$, weak-$*$ at infinity) to a density $\\ell_\\omega$, "
             r"then the occupation seminorm becomes the $L^1(\\ell_\\omega\\,dx)$ norm, "
             r"and $W^{2,p}\\subset\\mathcal W^2_{\\omega,\\pi}$ for a conjugate $p$.")
    ],
    "Occupation/Remark45": [
        _box(14, "Remark 4.5",
             r"In dimension one the discrete occupation density coincides almost "
             r"everywhere with the average of the discrete local times of "
             r"Davis–Obłój–Siorpaes. When those local times are uniformly bounded, "
             r"$\\mathcal W^2_{\\omega,\\pi}=W^{2,1}(\\mathbb R)$. Whenever both pathwise "
             r"constructions apply, the resulting formulae agree.")
    ],
    "Occupation/NormalizedQuadraticDensity": [
        _box(25, "eq. (28)",
             r"For a continuous path $\\omega$, the normalised quadratic density "
             r"$\\rho_{n,\\omega}(t)$ equals $|\\omega(t_{i+1})-\\omega(t_i)|^2/(t_{i+1}-t_i)$ "
             r"on each interval of $\\pi_n$. Lemma A.1 estimates its $L^q$ norm along "
             r"Brownian paths.")
    ],
    "Main/WeakCovariation": [
        _box(15, "eq. (15)",
             r"For $F$ in the path-dependent space, the weak covariation "
             r"$[\\nabla F(\\omega),\\omega]_\\pi$ is the limit of the corresponding "
             r"covariations of a smooth approximating sequence.")
    ],
    "Main/WeakPathwiseIntegral": [
        _box(15, "eq. (16)",
             r"The weak pathwise integral $\\int\\nabla F(\\omega)\\,d^\\pi\\omega$ is "
             r"likewise the limit of the Föllmer integrals of the approximating "
             r"sequence.")
    ],
    "Main/BalancedPartitions": [
        _box(19, "Assumption 1 (Balanced partitions)",
             r"The partitions are balanced: the ratio of the longest to the shortest "
             r"interval in each $\\pi_n$ is bounded, uniformly in $n$.")
    ],
    "Main/GeometricMeshDecay": [
        _box(19, "Assumption 2, and (30), (31)",
             r"The meshes decay at least geometrically: $|\\pi_{n+1}|\\le|\\pi_n|/M_2$ "
             r"for some $M_2>1$. This implies summability of the meshes (30) and the "
             r"bound (31) on the sum of reciprocal meshes.")
    ],
    "Main/Eq18": [
        _box(15, "eq. (18), proof of Theorem 5.1",
             r"For $H\\in C^2_b\\cap W^{2,1}$, the covariation of $\\nabla H(\\omega)$ "
             r"with $\\omega$ is bounded by a constant $C_d$ times the occupation "
             r"seminorm of $\\nabla^2 H$. The paper derives this from Theorem 2.1; "
             r"the identity is used to pass to the limit along approximating sequences.")
    ],
    "Main/Theorem51": [
        _box(15, "Theorem 5.1",
             r"If $F\\in\\mathcal W^2_{\\omega,\\pi}$ and $\\omega$ has finite quadratic "
             r"variation along $\\pi$ and satisfies (6), then "
             r"$F(\\omega(t))-F(\\omega(0))=\\int_0^t\\nabla F(\\omega)\\,d^\\pi\\omega+"
             r"\\tfrac12[\\nabla F(\\omega),\\omega]_\\pi(t)$ for every $t\\in[0,T]$. "
             r"The integral and covariation are unique.")
    ],
    "Main/Theorem52": [
        _box(19, "Theorem 5.2",
             r"Let $F\\in W^{2+,p}(\\mathbb R^d)\\cap W^{2,1}(\\mathbb R^d)$ with $p>1$. "
             r"There is a polar set $E$ of starting points such that, for every $x\\notin E$, "
             r"for almost every Brownian path starting at $x$, and for partitions "
             r"satisfying Assumptions 1 and 2, one has $F\\in\\mathcal W^2_{B,\\pi}$.")
    ],
    "Main/Proposition53": [
        _box(19, "Proposition 5.3",
             r"Under the hypotheses of Theorem 5.2, if in addition "
             r"$F\\in W^{1,2}_{\\mathrm{loc}}(\\mathbb R^d)$, then almost surely (outside "
             r"a polar set of starting points) the pathwise integral coincides with "
             r"the Itô integral, and the Föllmer–Protter formula holds along the path.")
    ],
    "Main/Remark54": [
        _box(23, "Remark 5.4",
             r"The assumption $F\\in W^{1,2}_{\\mathrm{loc}}$ is essentially the "
             r"regularity needed to define the classical Itô integral of $\\nabla F(B)$. "
             r"In dimension one it means $F$ is locally absolutely continuous with "
             r"$F'\\in L^2_{\\mathrm{loc}}$. Membership in $W^{2+,p}\\cap W^{2,1}$ does "
             r"not automatically imply $W^{1,2}_{\\mathrm{loc}}$ for every $p>1$ and "
             r"every $d$. A sufficient condition is $1+s>d(1/p-1/2)$ for some "
             r"$s\\in(0,1)$ with $F\\in W^{2+s,p}$; in particular the implication holds "
             r"automatically when $p\\ge 2$. The paper states this without proof.")
    ],
    "Main/Remark54DimOne": [
        _box(23, "Remark 5.4, dimension one",
             r"In dimension one, $F\\in W^{1,2}_{\\mathrm{loc}}(\\mathbb R)$ means that "
             r"$F$ is locally absolutely continuous and $F'\\in L^2_{\\mathrm{loc}}(\\mathbb R)$.")
    ],
    "Main/Remark54NotImplied": [
        _box(23, "Remark 5.4, non-implication",
             r"The stronger regularity $F\\in W^{2+,p}\\cap W^{2,1}$ used for the "
             r"pathwise construction does not automatically yield "
             r"$F\\in W^{1,2}_{\\mathrm{loc}}$ for every $p>1$ and every dimension $d$.")
    ],
    "Main/Remark54Sufficient": [
        _box(23, "Remark 5.4, sufficient condition",
             r"A sufficient Sobolev embedding condition is $1+s>d(1/p-1/2)$ for some "
             r"$s\\in(0,1)$ such that $F\\in W^{2+s,p}(\\mathbb R^d)$. In particular the "
             r"implication $W^{2+s,p}\\subset W^{1,2}_{\\mathrm{loc}}$ holds automatically "
             r"when $p\\ge 2$. The paper states this without a proof.")
    ],
    "Main/IsItoIntegral": [
        _box(19, "Proposition 5.3, the Itô integral",
             r"Proposition 5.3 identifies the pathwise integral with the stochastic "
             r"Itô integral $\\int\\nabla F(B)\\,dB$. The paper treats this as the "
             r"classical integral of a locally square-integrable integrand against "
             r"$d$-dimensional Brownian motion.")
    ],
    "Appendix/LemmaA1": [
        _box(25, "Lemma A.1",
             r"If $\\sum_n|\\pi_n|<\\infty$, then along Brownian motion the $L^q$ norm "
             r"of the normalised quadratic density $\\rho_{n,B}$ converges almost surely "
             r"to $c_{q,d}T$, where $c_{q,d}=\\mathbb E|Z|^{2q}$ for $Z\\sim N(0,I_d)$. "
             r"In particular the norms remain bounded. The proof is a "
             r"Chebyshev–Borel–Cantelli argument on the independent Gaussian increments.")
    ],
    "Appendix/GaussianMoment": [
        _box(25, "Lemma A.1, the moment $c_{q,d}$",
             r"The constant $c_{q,d}$ is the $2q$-moment of a standard $d$-dimensional "
             r"Gaussian, $\\mathbb E|Z|^{2q}$.")
    ],
    "Appendix/HeatKernel": [
        _box(27, "eqs. (32), (34), (35)",
             r"Appendix B records Gaussian heat-kernel bounds used in the proofs of "
             r"Lemmas B.1 and B.2: pointwise comparisons of $p_s$ with a radial "
             r"profile, and integral estimates along a sequence of time steps.")
    ],
    "Appendix/PotentialProfile": [
        _box(27, "eq. (33)",
             r"The radial profile $\\nu$ is $\\nu(r)=1$ for $d=1$, $1+\\log^+(1/r)$ "
             r"for $d=2$, and $r^{2-d}$ (up to the usual normalisation) for $d\\ge 3$.")
    ],
    "Appendix/LemmaB1": [
        _box(28, "Lemma B.1",
             r"For $h\\in L^1(\\mathbb R^d)$ there is a polar set $E$ such that, off $E$, "
             r"the integral of $|h|$ against the profile $\\nu(|\\cdot-x_0|)$ is finite. "
             r"This controls occupation integrals of an $L^1$ function along Brownian "
             r"paths starting outside a polar set.")
    ],
    "Appendix/LemmaB2": [
        _box(29, "Lemma B.2",
             r"Under Assumptions 1 and 2, if $(h_m)\\subset L^1$ is a nonnegative "
             r"sequence with $\\sum_m\\int h_m\\,\\nu(|\\cdot-x_0|)<\\infty$ off a polar "
             r"set, then along almost every Brownian path starting off that set the "
             r"discrete occupation integrals of $h_m$ tend to the continuous integrals, "
             r"and a further polar set can be arranged so that the occupation seminorm "
             r"of the sequence is controlled.")
    ],
    "Main/DoobL2": [
        _box(22, "Proposition 5.3 proof, Doob's inequality",
             r"The identification of the pathwise integral with the Itô integral uses "
             r"an $L^2$ maximal inequality for the stopped martingale of stochastic "
             r"integrals, in the usual way.")
    ],
    "Main/ExitTime": [
        _box(21, "Proposition 5.3 proof, exit times",
             r"The proof localises at the first exit of $B$ from a ball of radius $R$, "
             r"and lets $R\\to\\infty$. Almost every Brownian path is bounded on $[0,T]$, "
             r"so $\\tau_R>T$ for some integer $R$.")
    ],
}
