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

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, P1; capacitability of `B_{1,2}`, [AH96, Thm 2.3.11]
via Choquet's theorem): a Borel set of positive `(1,2)`-capacity contains a compact set of
positive capacity. Sketch: `B_{1,2}` is a Choquet capacity (monotone, continuous along increasing
sequences of sets and along decreasing sequences of compact sets), and Choquet's capacitability
theorem makes every Borel set inner regular. -/
theorem exists_isCompact_besselCapacity_ne_zero {A : Set (Rd d)} (hA : MeasurableSet A)
    (hpos : besselCapacity d 1 2 A ≠ 0) :
    ∃ K ⊆ A, IsCompact K ∧ besselCapacity d 1 2 K ≠ 0 := by
  sorry

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, P2; dual definition of capacity, [AH96, Thm 2.2.7]):
a compact set of positive `(1,2)`-capacity carries a nonzero finite measure of finite energy
`∫ (g_1 ⋆ μ)² < ∞`. Sketch: the minimax theorem gives
`B_{1,2}(K)^{1/2} = sup {μ(K) : supp μ ⊂ K, ‖g_1 ⋆ μ‖_2 ≤ 1}`. -/
theorem exists_measure_energy_lt_top {K : Set (Rd d)} (hK : IsCompact K)
    (hpos : besselCapacity d 1 2 K ≠ 0) :
    ∃ μ : Measure (Rd d), IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ μ ≠ 0 ∧
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal (besselKernel d 1 (x - y)) ∂μ) ^ 2 < ⊤ := by
  sorry

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, P3; second-moment method): if a compact `K` carries a
nonzero finite measure of finite energy, Brownian motion hits `K` at positive times with
positive probability from some starting point. Sketch: put
`Z = ∫_0^T ∫ 1_{|B_t - y| < ε} dμ(y) dt / vol(B_ε)`. Then `𝔼_x Z` is bounded below and `𝔼_x Z²`
is bounded above by the energy, since the `T`-truncated Green kernel is dominated by a multiple
of `g_1 ⋆ g_1`. Paley–Zygmund then bounds `ℙ_x(Z > 0)` below uniformly in `ε`, and `ε → 0`
gives `ℙ_x(hit K) > 0`. -/
theorem exists_hitting_pos_of_energy (hT : 0 < T) {K : Set (Rd d)} (hK : IsCompact K)
    {μ : Measure (Rd d)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) (hμ : μ ≠ 0)
    (hE : ∫⁻ x, (∫⁻ y, ENNReal.ofReal (besselKernel d 1 (x - y)) ∂μ) ^ 2 < ⊤) :
    ∃ x, CanonicalWienerSpace.P (T := T) x
      {ω | ∃ t : Icc (0 : ℝ) T, 0 < (t : ℝ) ∧ ω t ∈ K} ≠ 0 := by
  sorry

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, P4; the Borel case): for `T > 0`, a Borel polar set
is `(1,2)`-null. Sketch: otherwise P1 gives a compact `K ⊆ A` of positive capacity and P2 a
finite-energy measure on it. P3 then gives a start `x` from which `K` is hit at positive times
with positive probability, so `A ⊇ K` is not polar (monotonicity). -/
theorem isNull_of_isBrownianPolar_of_measurableSet (hT : 0 < T) {A : Set (Rd d)}
    (hA : MeasurableSet A) (h : IsBrownianPolar d T A) : besselCapacity.IsNull d 1 2 A := by
  have := @exists_isCompact_besselCapacity_ne_zero
  have := @exists_measure_energy_lt_top
  have := @exists_hitting_pos_of_energy
  have := @mono
  sorry

/-- **Subgoal** (P0a; measurable hull + tightness of `ℙ_x` on the Polish space `C([0,T], ℝ^d)`):
an outer-null set of paths `E` is avoided by a compact set of paths `K` with `ℙ_x(Kᶜ) < ε`. Sketch:
take a measurable null hull `M ⊇ E`; `ℙ_x` is inner regular (finite measure on a complete separable
metric space), so `Mᶜ` contains a compact `K` with `ℙ_x(Mᶜ \ K) < ε`, and `Kᶜ ⊆ M ∪ (Mᶜ \ K)`. -/
theorem exists_isCompact_disjoint_compl_lt {x : Rd d} {E : Set (CanonicalWienerSpace d T)}
    (hE : CanonicalWienerSpace.P (T := T) x E = 0) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K, IsCompact K ∧ Disjoint K E ∧ CanonicalWienerSpace.P (T := T) x Kᶜ < ε := by
  have hP := CanonicalWienerSpace.isProbabilityMeasure_P (d := d) (T := T) x
  set M := toMeasurable (CanonicalWienerSpace.P (T := T) x) E with hMdef
  have hM0 : CanonicalWienerSpace.P (T := T) x M = 0 := by
    rw [hMdef, measure_toMeasurable]; exact hE
  -- Step 1: inner regularity (Polish path space) inside the full-measure set `Mᶜ`.
  have hMc : MeasurableSet Mᶜ := (measurableSet_toMeasurable _ E).compl
  obtain ⟨K, hKM, hK, hlt⟩ := hMc.exists_isCompact_sdiff_lt
    (measure_ne_top (CanonicalWienerSpace.P (T := T) x) _) hε
  refine ⟨K, hK, Set.disjoint_left.2 fun ω hωK hωE =>
    hKM hωK (hMdef ▸ subset_toMeasurable (CanonicalWienerSpace.P (T := T) x) _ hωE), ?_⟩
  -- Step 2: `Kᶜ ⊆ M ∪ (Mᶜ \ K)`.
  calc CanonicalWienerSpace.P (T := T) x Kᶜ
      ≤ CanonicalWienerSpace.P (T := T) x (M ∪ (Mᶜ \ K)) := measure_mono fun ω hω => by
        by_cases h : ω ∈ M
        · exact Or.inl h
        · exact Or.inr ⟨h, hω⟩
    _ ≤ CanonicalWienerSpace.P (T := T) x M + CanonicalWienerSpace.P (T := T) x (Mᶜ \ K) :=
        measure_union_le _ _
    _ < ε := by rw [hM0, zero_add]; exact hlt

/-- **Subgoal** (P0b): the time shift `θ_s : C([0,T]) → C([0,T-s])` is continuous (it is
precomposition with `u ↦ u + s`). -/
theorem continuous_shiftPath {s : ℝ} (hs : 0 ≤ s) :
    Continuous (brownianHitting.shiftPath (d := d) (T := T) s hs) :=
  ContinuousMap.continuous_precomp (Z := Rd d)
    (⟨fun u : Icc (0 : ℝ) (T - s) =>
      (⟨u + s, by linarith [u.2.1], by linarith [u.2.2]⟩ : Icc (0 : ℝ) T), by fun_prop⟩ :
      C(Icc (0 : ℝ) (T - s), Icc (0 : ℝ) T))

/-- **Subgoal** (P0c; Markov property at time `s`): for a measurable set of paths `A`,
`ℙ_x(θ_s⁻¹ A) = (P_s φ)(x)` with `φ(z) = ℙ_z(A)`. Sketch: `markov_property` with the whole space as
the past event, `y ↦ ℙ_y(A)` measurable, and the law of `B(s)` under `ℙ_x` is `p_s(· - x)`. -/
theorem measure_shiftPath_preimage_eq_heatSemigroup {s : ℝ} (hs : 0 < s) (hsT : s ≤ T)
    {A : Set (CanonicalWienerSpace d (T - s))} (hA : MeasurableSet A) (x : Rd d) :
    CanonicalWienerSpace.P (T := T) x (brownianHitting.shiftPath s hs.le ⁻¹' A) =
      brownianHitting.heatSemigroup d s (fun z => CanonicalWienerSpace.P (T := T - s) z A) x := by
  have hf : Measurable (A.indicator (1 : CanonicalWienerSpace d (T - s) → ℝ≥0∞)) :=
    measurable_one.indicator hA
  have hθ : Measurable (brownianHitting.shiftPath (d := d) (T := T) s hs.le) :=
    (continuous_shiftPath hs.le).measurable
  -- Step 1: `z ↦ ℙ_z(A)` is measurable.
  have hg : Measurable fun z => CanonicalWienerSpace.P (T := T - s) z A := by
    have := brownianHitting.measurable_lintegral_P (d := d) (T := T - s) hf
    simpa only [lintegral_indicator_one hA] using this
  -- Step 2: Markov property at time `s` (with `A = Ω`), then the law of `B(s)` is `p_s`.
  rw [← brownianHitting.lintegral_B_eq_heatSemigroup hs hsT hg x]
  have h1 := brownianHitting.markov_property hs.le hsT (A := Set.univ) MeasurableSet.univ hf x
  simp only [Measure.restrict_univ, lintegral_indicator_one hA] at h1
  rw [← h1, ← lintegral_indicator_one (hθ hA)]
  refine lintegral_congr fun ω => ?_
  by_cases h : brownianHitting.shiftPath s hs.le ω ∈ A <;> simp [h]

/-- **Subgoal** (P0d; positivity of the heat kernel): if `(P_s g)(x₀) = 0` for one `x₀` then
`g = 0` a.e. (as `p_s > 0`), hence `(P_s g)(x) = 0` for every `x`. -/
theorem heatSemigroup_eq_zero_of_eq_zero {s : ℝ} (hs : 0 < s) {g : Rd d → ℝ≥0∞}
    (hg : Measurable g) {x₀ : Rd d} (h0 : brownianHitting.heatSemigroup d s g x₀ = 0) (x : Rd d) :
    brownianHitting.heatSemigroup d s g x = 0 := by
  have hpos : ∀ z : Rd d, 0 < heatKernel d s z := fun z => by
    unfold heatKernel
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  have hk : ∀ y, Measurable fun z : Rd d =>
      ENNReal.ofReal (heatKernel d s (z - y)) := fun y => by
    unfold heatKernel; fun_prop
  unfold brownianHitting.heatSemigroup at h0 ⊢
  have h0' := (lintegral_eq_zero_iff (f := fun z => ENNReal.ofReal (heatKernel d s (z - x₀)) * g z)
    ((hk x₀).mul hg)).1 h0
  -- Step 1: the kernel is positive, so `g = 0` a.e.
  have hg0 : ∀ᵐ z, g z = 0 := h0'.mono fun z hz => by
    simp only [ Pi.zero_apply, mul_eq_zero] at hz
    rcases hz with h | h
    · exact absurd h (ENNReal.ofReal_pos.2 (hpos _)).ne'
    · exact h
  -- Step 2: hence `P_s g = 0` everywhere.
  rw [lintegral_congr_ae (hg0.mono fun z hz => by
    show ENNReal.ofReal (heatKernel d s (z - x)) * g z = 0
    rw [hz, mul_zero])]
  exact lintegral_zero

/-- **Subgoal** ([Fuk93, Thms 4.1.2, 4.2.1], polar sets have capacity zero): for `T > 0`, a polar
set is `(1,2)`-null (if `B_{1,2}(K) > 0` for a compact `K ⊂ S`, the equilibrium potential
`ℙ_y(hit K)` is positive on a set of positive measure; capacitability). The paper gives no
proof, only [Fuk93, p. 25], so the steps P1–P4 follow Fukushima and Adams–Hedberg.
**Open divergence:** P4 covers Borel sets. Fukushima's polar sets are contained in (nearly)
Borel polar sets, whereas Definition 2.8 as formalized uses the outer measure of the hitting
event for an arbitrary `S`, and we have no proof that such an `S` lies in a Borel polar set. -/
theorem isNull_of_isBrownianPolar (hT : 0 < T) {S : Set (Rd d)} (h : IsBrownianPolar d T S) :
    besselCapacity.IsNull d 1 2 S := by
  have := @isNull_of_isBrownianPolar_of_measurableSet
  sorry

/-- **Subgoal** (Definition 2.8, [Fuk93, p. 25]). [Fuk93, p. 25]: `E` is polar iff `E` is
`(1, 2)`-polar. -/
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
