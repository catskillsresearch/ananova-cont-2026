# Working notes for the Palomar claims / abstract (draft material, not final text)

These notes collect facts that the claims and abstract must reflect. Final wording is written
only after the polar chain (`IsBrownianPolar.isNull_of_isBrownianPolar`, steps P1–P4) is
closed and verified.

## Definition 2.8 (Brownian-polar) vs [Fuk93]

Approved claims line (source checked: `sources/fukushima1993.pdf`, pp. 24–25):

* Definition 2.8 ($E$ polar iff $\mathbb P_x(B_t\in E$ for some $t>0)=0$ for all $x$) and the
  equivalence "$E$ polar iff $(1,2)$-polar" are attributed to [Fuk93, p. 25]. Fukushima 1993
  contains neither: it defines only $(r,p)$-polar sets, $C_{r,p}(N)=0$ (p. 24), with no hitting-
  probability notion. We keep the paper's Definition 2.8 and give a new, mechanically checked
  proof of the equivalence for arbitrary $E\subset\mathbb R^d$
  (`Bessel.IsBrownianPolar.iff_isNull`), via a Borel-hull lemma, Choquet capacitability, an
  equilibrium-measure finite-energy step, and a second-moment hitting bound adapted from
  Mörters–Peres Thm 8.23.

## P2 (finite-energy measure on a compact set of positive capacity)

* The paper gives no proof. Adams–Hedberg [AH96, Thm 2.2.7] use minimax; we use Meyers'
  equilibrium measures on shrinking compact neighbourhoods (`Bessel/FiniteEnergy.lean`).
  Route divergence only; statement unchanged.

## P3 (finite energy forces hitting with positive probability)

* Reference checked: Mörters–Peres, *Brownian Motion*, draft of 25 May 2008
  (`sources/bmbook.pdf`), Theorem 8.23, statement p. 228, proof pp. 228–230 (lower bound by a
  second-moment / Paley–Zygmund argument). The proof is correct in its own setting (minor soft
  spots: Prop 8.21's harmonic-measure bounds are justified only for cases (1), (3); the final
  "lim" should be a liminf).
* MP Thm 8.23 does NOT cover our setting: it is stated for "transient Brownian motion" (d ≥ 3 with
  T = ∞, exponential killing, or exit from a bounded domain; a fixed horizon is explicitly
  excluded), for d ≥ 2, and for Martin capacity. We need a fixed horizon T, every dimension d,
  and the Bessel capacity B_{1,2}.
* So P3 is our adapted proof (`Bessel/SecondMoment.lean`): MP's skeleton MP1–MP7 is kept
  (occupation variable, first moment, symmetrization, Markov property, kernel bound,
  Paley–Zygmund, compactness); MP2 and MP4–MP5 are replaced by a time window [T/2, T], heat-kernel
  bounds, the subordination bound ∫_0^T p_r ≤ 2e^{T/2} g_1 ⋆ g_1, and Jensen, giving a bound
  uniform in ε. In the spirit of "bad reference, good idea, here's a proof": the paper cites
  [Fuk93] only, and the textbook proof we follow needs this adaptation.
