# Abstract

This is a Lean 4 / Mathlib formalization of Anna Ananova and Rama Cont,
*A pathwise Ito formula for weakly differentiable functions*,
arXiv:2608.07365v2.

The formalization proves, sorry-free and with no added axioms beyond Lean's
standard `propext`, `Classical.choice` and `Quot.sound`, every numbered result
of the paper: the Sobolev pointwise estimates (Theorems 2.1 and 2.3, Lemma 2.2);
the Bessel identification of Sobolev spaces (Theorem 2.6) and the Bessel-potential
maximal inequality (Theorem 2.9); Föllmer's pathwise change of variable for
$C^2$ functions (Proposition 3.1, Corollary 3.2); the occupation-measure
comparison (Lemma 4.2) and the $d=1$ and occupation-density remarks (Remarks 4.4
and 4.5); the pathwise Itô formula in the path-dependent Sobolev space
$\mathcal W^2_{\omega,\pi}$ (Theorem 5.1); Sobolev traces along Brownian paths
outside a polar set of starting points (Theorem 5.2); the identification of the
pathwise integral with the Itô integral (Proposition 5.3); the sufficient Sobolev
embedding in Remark 5.4; and the appendices (Lemmas A.1, B.1 and B.2). All 101
paper goals and all 1302 labelled subgoals on the holes board are complete.

No counterexample to a theorem of the paper, read with the conventions the
authors use, was found. In two places a strictly literal reading would fail
(the second estimate of Theorem 2.1 as printed, and pointwise evaluation of a
Sobolev class representative in Theorem 5.2 and Proposition 5.3). We record both,
and we formalize the statements the paper actually uses: the Bojarski–Hajłasz
form of the second estimate, and the hypothesis that $F$ coincides with its
precise representative at Lebesgue points. Those modelling choices, and every
other divergence or added hypothesis, are listed in the Introduction and in the
module notes below; none is smoothed over.

The paper attributes Definition 2.8 (a set $E$ is polar iff it is almost surely
never hit by Brownian motion, from every starting point) and the equivalence
"polar iff $(1,2)$-polar" to Fukushima [@Fuk93, p. 25]. That reference contains
neither: it defines only $(r,p)$-polar sets, $C_{r,p}(N)=0$, with no
hitting-probability notion. We keep the paper's Definition 2.8 and supply a new,
mechanically checked proof of the equivalence for an arbitrary set
$E\subset\mathbb R^d$, via a Borel-hull lemma, Choquet capacitability of
$B_{1,2}$, an equilibrium-measure finite-energy step, and a second-moment
hitting bound adapted from Mörters–Peres Theorem 8.23. Remark 5.4 is stated in
the paper without proof; we supply a complete proof, using Hölder for $p\ge 2$
and, for $1<p<2$, the fractional Sobolev embedding of Di Nezza–Palatucci–Valdinoci
together with the Gagliardo–Nirenberg–Sobolev inequality.

The library, this writeup and the holes board are at
<https://github.com/catskillsresearch/ananova-cont-2026>.

Anna Ananova and Rama Cont did not participate in, review or
endorse this formalization. They have not been contacted about it.
