/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Bessel.CanonicalWienerSpace
public import WeakPathwiseIto.Bessel.BesselCapacity
public import WeakPathwiseIto.Bessel.HittingSteps

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

/-- A polar set for Brownian motion (Definition 2.8), on the canonical space
`Ω = C([0, T], ℝ^d)`: `ℙ_x(B(t) ∈ E for some t > 0) = 0` for all `x ∈ ℝ^d`. -/
def IsBrownianPolar (d : ℕ) (T : ℝ) (S : Set (Rd d)) : Prop :=
  ∀ x, CanonicalWienerSpace.P (T := T) x {ω | ∃ t : Icc (0 : ℝ) T, 0 < (t : ℝ) ∧ ω t ∈ S} = 0

namespace IsBrownianPolar

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Definition 2.8, monotonicity): subsets of polar sets are polar. -/
theorem mono {S S' : Set (Rd d)} (h : S ⊆ S') (hS' : IsBrownianPolar d T S') :
    IsBrownianPolar d T S := by
  intro x
  refine measure_mono_null (fun ω hω => ?_) (hS' x)
  obtain ⟨t, ht, hS⟩ := hω
  exact ⟨t, ht, h hS⟩

/-- **Subgoal** ([Fuk93, Thm 4.2.1], capacity zero gives a.e. non-hitting): a Borel
`(1,2)`-null set is hit during `[0, T]` from Lebesgue-almost every starting point with probability
`0` (`B_{1,2}` is the `1`-order capacity of the Dirichlet form of Brownian motion,
`‖g_1 ⋆ h‖_{H¹} = ‖h‖_2`). -/
theorem ae_hitting_eq_zero_of_isNull {S : Set (Rd d)} (hS : MeasurableSet S)
    (h : besselCapacity.IsNull d 1 2 S) :
    ∀ᵐ y, CanonicalWienerSpace.P (T := T) y {ω | ∃ t : Icc (0 : ℝ) T, ω t ∈ S} = 0 := by
  have := @brownianHitting.exists_open_lintegral_eqPotT_lt
  have := @brownianHitting.hitProb_le_eqPotT
  have := @brownianHitting.measurable_eqPotT
  have := @brownianHitting.ae_eq_zero_of_forall_le
  have := @brownianHitting.hitEvent_mono
  sorry

/-- **Subgoal** (Markov property at a small time `s` and absolute continuity of the law of
`B(s)`): if a Borel set is a.e.-not hit, it is not hit at positive times from any start. -/
theorem of_ae_hitting_eq_zero {S : Set (Rd d)} (hS : MeasurableSet S)
    (h : ∀ᵐ y, CanonicalWienerSpace.P (T := T) y {ω | ∃ t : Icc (0 : ℝ) T, ω t ∈ S} = 0) :
    IsBrownianPolar d T S := by
  have := @brownianHitting.hitPos_eq_iUnion
  have := @brownianHitting.hitAfter_eq_preimage_shift
  have := @brownianHitting.ae_hitting_horizon_mono
  have := @brownianHitting.nullMeasurableSet_hitEvent
  have := @brownianHitting.measure_shift_preimage_eq_zero
  sorry

/-- **Subgoal** ([Fuk93, Thms 4.1.2, 4.2.1], polar sets have capacity zero): for `T > 0`, a polar
set is `(1,2)`-null (if `B_{1,2}(K) > 0` for a compact `K ⊂ S`, the equilibrium potential
`ℙ_y(hit K)` is positive on a set of positive measure; capacitability). -/
theorem isNull_of_isBrownianPolar (hT : 0 < T) {S : Set (Rd d)} (h : IsBrownianPolar d T S) :
    besselCapacity.IsNull d 1 2 S := by
  sorry

/-- **Subgoal** (Definition 2.8, [Fuk93, p. 25]). [Fuk93, p. 25]: `E` is polar iff `E` is `(1, 2)`-polar. -/
theorem iff_isNull (hT : 0 < T) (S : Set (Rd d)) :
    IsBrownianPolar d T S ↔ besselCapacity.IsNull d 1 2 S := by
  have := @mono
  have := @ae_hitting_eq_zero_of_isNull
  have := @of_ae_hitting_eq_zero
  have := @isNull_of_isBrownianPolar
  have := @besselCapacity.exists_isGδ_isNull
  sorry

/-- **Subgoal** (Definition 2.8, countable unions). A countable union of polar sets is polar. -/
theorem iUnion {S : ℕ → Set (Rd d)} (h : ∀ n, IsBrownianPolar d T (S n)) :
    IsBrownianPolar d T (⋃ n, S n) := by
  intro x
  have hset : {ω : CanonicalWienerSpace d T | ∃ t : Icc (0 : ℝ) T, 0 < (t : ℝ) ∧ ω t ∈ ⋃ n, S n} =
      ⋃ n, {ω | ∃ t : Icc (0 : ℝ) T, 0 < (t : ℝ) ∧ ω t ∈ S n} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨t, ht, n, hn⟩
      exact ⟨n, t, ht, hn⟩
    · rintro ⟨n, t, ht, hn⟩
      exact ⟨t, ht, n, hn⟩
  rw [hset]
  exact measure_iUnion_null fun n => h n x

end IsBrownianPolar

end WeakPathwiseIto
