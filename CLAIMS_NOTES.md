# Working notes for the Palomar claims / abstract (draft material, not final text)

These notes collect facts that the claims and abstract must reflect. Final wording is written
only after the polar chain (`IsBrownianPolar.isNull_of_isBrownianPolar`, steps P1–P4) is
closed and verified.

## Definition 2.8 (Brownian-polar) vs [Fuk93]

* The paper's Definition 2.8 is formalized verbatim (`IsBrownianPolar`, outer probability of the
  hitting event, no Borel hypothesis).
* `IsBrownianPolar.exists_borel_hull_isBrownianPolar`: every polar set lies in a Borel polar set,
  so Definition 2.8 and Fukushima's notion (subset of a Borel set hit with probability zero)
  coincide. Planned claims line: "definitions coincide (Borel-hull lemma); Fukushima's result
  applies".
* PENDING: [Fuk93] (Fukushima, LNM 1563, 1993, pp. 21–53; the paper cites p. 25) is not yet in
  `sources/`; the wording of Fukushima's definition is unchecked against the source.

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
