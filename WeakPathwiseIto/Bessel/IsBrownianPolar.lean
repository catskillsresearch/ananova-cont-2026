/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Bessel.CanonicalWienerSpace
public import WeakPathwiseIto.Bessel.BesselCapacity
public import WeakPathwiseIto.Bessel.HittingSteps
public import WeakPathwiseIto.Bessel.Capacitability
public import WeakPathwiseIto.Bessel.FiniteEnergy
public import WeakPathwiseIto.Bessel.SecondMoment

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

/-- **Subgoal** (Thm 4.2.1 route, A1): for `S ⊆ U` with `U` open,
`ℙ_y(hit S during [0, T]) ≤ e^T e_U(y)` (`hitEvent_mono`, then E4 `hitProb_le_eqPotT`). -/
theorem hitProb_le_of_subset_isOpen {S U : Set (Rd d)} (hSU : S ⊆ U) (hU : IsOpen U)
    (y : Rd d) :
    CanonicalWienerSpace.P (T := T) y (brownianHitting.hitEvent d T S) ≤
      ENNReal.ofReal (Real.exp T) * brownianHitting.eqPotT T U y := by
  exact (measure_mono (brownianHitting.hitEvent_mono hSU)).trans
    (brownianHitting.hitProb_le_eqPotT hU y)

/-- **Subgoal** (Thm 4.2.1 route, A2): for a `(1,2)`-null `S` and `T ≥ 0`, the hitting
probability is dominated by measurable functions of arbitrarily small `L²` norm. Sketch: G2 with
`ε e^{-2T}` gives open `U ⊇ S`; take `g = e^T e_U` (E5 measurable, A1 dominates,
`∫ g² = e^{2T} ∫ e_U² < ε`). -/
theorem exists_measurable_dominating_hitProb (hT : 0 ≤ T) {S : Set (Rd d)}
    (h : besselCapacity.IsNull d 1 2 S) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : Rd d → ℝ≥0∞, Measurable g ∧
      (fun y => CanonicalWienerSpace.P (T := T) y (brownianHitting.hitEvent d T S)) ≤ g ∧
      ∫⁻ y, g y ^ 2 < ε := by
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp T) with hc
  have hc0 : c ^ 2 ≠ 0 := pow_ne_zero _ (by simp [hc, Real.exp_pos])
  have hct : c ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  obtain ⟨U, hU, hSU, hUε⟩ := brownianHitting.exists_open_lintegral_eqPotT_lt hT h
    (ENNReal.div_pos hε.ne' hct)
  refine ⟨fun y => c * brownianHitting.eqPotT T U y,
    (brownianHitting.measurable_eqPotT hU).const_mul c,
    fun y => hitProb_le_of_subset_isOpen hSU hU y, ?_⟩
  have e : ∫⁻ y, (c * brownianHitting.eqPotT T U y) ^ 2 =
      c ^ 2 * ∫⁻ y, brownianHitting.eqPotT T U y ^ 2 := by
    rw [← lintegral_const_mul _ ((brownianHitting.measurable_eqPotT hU).pow_const 2)]
    congr 1 with y; ring
  rw [e]
  calc c ^ 2 * ∫⁻ y, brownianHitting.eqPotT T U y ^ 2 < c ^ 2 * (ε / c ^ 2) :=
        ENNReal.mul_lt_mul_right hc0 hct hUε
    _ = ε := ENNReal.mul_div_cancel hc0 hct

/-- **Subgoal** (Thm 4.2.1 route, B1): no time in `[0, T]` is `≥ s` when `s > T`, so visiting
`S` during `[s, T]` is impossible. -/
theorem hitAfter_eq_empty_of_lt {s : ℝ} (hTs : T < s) (S : Set (Rd d)) :
    {ω : CanonicalWienerSpace d T | ∃ t : Icc (0 : ℝ) T, s ≤ t ∧ ω t ∈ S} = ∅ := by
  ext ω
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro t hst _
  exact absurd (hst.trans t.2.2) (not_le.2 hTs)

/-- **Subgoal** (Thm 4.2.1 route, B2; Markov property at time `s`): if a Borel `S` is a.e. not
hit during `[0, T]`, then for `0 < s ≤ T` and every start `x`, `S` is a.s. not visited during
`[s, T]`. Sketch: P2 rewrites the event as `θ_s⁻¹ hitEvent (T - s) S`; P3 (horizon monotonicity)
gives a.e. non-hitting on `[0, T - s]`; the hitting event is analytic; P5 concludes. -/
theorem measure_hitAfter_eq_zero {S : Set (Rd d)} (hS : MeasurableSet S)
    (h : ∀ᵐ y, CanonicalWienerSpace.P (T := T) y {ω | ∃ t : Icc (0 : ℝ) T, ω t ∈ S} = 0)
    {s : ℝ} (hs : 0 < s) (hsT : s ≤ T) (x : Rd d) :
    CanonicalWienerSpace.P (T := T) x
      {ω | ∃ t : Icc (0 : ℝ) T, s ≤ t ∧ ω t ∈ S} = 0 := by
  rw [brownianHitting.hitAfter_eq_preimage_shift hs.le S]
  have h' := brownianHitting.ae_hitting_horizon_mono (T := T) (T' := T - s) (by linarith)
    (by linarith) hS h
  exact brownianHitting.measure_shift_preimage_eq_zero hs hsT
    (brownianHitting.analyticSet_hitEvent hS) h' x

/-- **Subgoal** ([Fuk93, Thm 4.2.1], capacity zero gives a.e. non-hitting): a
`(1,2)`-null set is hit during `[0, T]` from Lebesgue-almost every starting point with probability
`0` (`B_{1,2}` is the `1`-order capacity of the Dirichlet form of Brownian motion,
`‖g_1 ⋆ h‖_{H¹} = ‖h‖_2`). -/
theorem ae_hitting_eq_zero_of_isNull {S : Set (Rd d)}
    (h : besselCapacity.IsNull d 1 2 S) :
    ∀ᵐ y, CanonicalWienerSpace.P (T := T) y {ω | ∃ t : Icc (0 : ℝ) T, ω t ∈ S} = 0 := by
  -- `T < 0`: no times, so the event is empty.
  rcases lt_or_ge T 0 with hT | hT
  · refine Eventually.of_forall fun y => ?_
    have he : {ω : CanonicalWienerSpace d T | ∃ t : Icc (0 : ℝ) T, ω t ∈ S} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
      intro t _
      exact absurd (t.2.1.trans t.2.2) (not_le.2 hT)
    rw [he, measure_empty]
  -- `T ≥ 0`: G3 with the dominating functions of A2.
  exact brownianHitting.ae_eq_zero_of_forall_le fun ε hε =>
    exists_measurable_dominating_hitProb hT h hε

/-- **Subgoal** (Markov property at a small time `s` and absolute continuity of the law of
`B(s)`): if a Borel set is a.e.-not hit, it is not hit at positive times from any start. -/
theorem of_ae_hitting_eq_zero {S : Set (Rd d)} (hS : MeasurableSet S)
    (h : ∀ᵐ y, CanonicalWienerSpace.P (T := T) y {ω | ∃ t : Icc (0 : ℝ) T, ω t ∈ S} = 0) :
    IsBrownianPolar d T S := by
  intro x
  rw [brownianHitting.hitPos_eq_iUnion]
  refine measure_iUnion_null fun n => ?_
  rcases le_or_gt (1 / ((n : ℝ) + 1)) T with hsT | hTs
  · exact measure_hitAfter_eq_zero hS h (by positivity) hsT x
  · rw [hitAfter_eq_empty_of_lt hTs, measure_empty]

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, P1; capacitability of `B_{1,2}`, [AH96, Thm 2.3.11]
via Choquet's theorem): a Borel set of positive `(1,2)`-capacity contains a compact set of
positive capacity. Sketch: `B_{1,2}` is a Choquet capacity (monotone, continuous along increasing
sequences of sets and along decreasing sequences of compact sets), and Choquet's capacitability
theorem makes every Borel set inner regular. -/
theorem exists_isCompact_besselCapacity_ne_zero {A : Set (Rd d)} (hA : MeasurableSet A)
    (hpos : besselCapacity d 1 2 A ≠ 0) :
    ∃ K ⊆ A, IsCompact K ∧ besselCapacity d 1 2 K ≠ 0 := by
  -- Reduce to a ball (P1.6), then apply Choquet capacitability in the ball (P1.5).
  obtain ⟨R, hR⟩ := besselCapacity.exists_ball_ne_zero hpos
  exact besselCapacity.exists_isCompact_of_ball hA R hR

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, P2; [AH96, Thm 2.2.7] proves it by the dual
definition of capacity and minimax, we instead reuse Meyers' equilibrium measures, see
`Bessel/FiniteEnergy.lean`): a compact set of positive `(1,2)`-capacity carries a nonzero finite
measure of finite energy `∫ (g_1 ⋆ μ)² < ∞`. Sketch: P2.3 gives probability measures `ν_n` on
the neighbourhoods `cthickening (1/(n+1)) K` with energy `≤ B_{1,2}(K)⁻¹`; P2.5 a weak limit `μ`
carried by `K`; P2.6 bounds its energy by `B_{1,2}(K)⁻¹ < ∞`. -/
theorem exists_measure_energy_lt_top {K : Set (Rd d)} (hK : IsCompact K)
    (hpos : besselCapacity d 1 2 K ≠ 0) :
    ∃ μ : Measure (Rd d), IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ μ ≠ 0 ∧
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal (besselKernel d 1 (x - y)) ∂μ) ^ 2 < ⊤ := by
  obtain ⟨ν, hνK, hνE⟩ := besselCapacity.exists_seq_energy_le hK hpos
  obtain ⟨μ, φ, hμK, -, hlim⟩ := besselCapacity.exists_tendsto_of_cthickening hK hνK
  refine ⟨μ, inferInstance, hμK, ?_, ?_⟩
  · intro h0
    have := measure_univ (μ := (μ : Measure (Rd d)))
    rw [h0] at this
    simp at this
  · exact (besselCapacity.energy_le_of_tendsto hlim fun n => hνE (φ n)).trans_lt
      (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hpos))


/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, P3; second-moment method after [MP, Thm 8.23],
adapted to a fixed horizon and `B_{1,2}`, see `Bessel/SecondMoment.lean`): if a compact `K`
carries a nonzero finite measure of finite energy, Brownian motion hits `K` at positive times with
positive probability from some starting point. Sketch: put
`Z = ∫_{T/2}^T ∫ 1_{|B_t - y| < ε} dμ(y) dt / vol(B_ε)`. Then `𝔼_x Z` is bounded below and `𝔼_x Z²`
is bounded above by the energy, since the `T`-truncated Green kernel is dominated by a multiple
of `g_1 ⋆ g_1`. Paley–Zygmund then bounds `ℙ_x(Z > 0)` below uniformly in `ε`, and `ε → 0`
gives `ℙ_x(hit K) > 0`. -/
theorem exists_hitting_pos_of_energy (hT : 0 < T) {K : Set (Rd d)} (hK : IsCompact K)
    {μ : Measure (Rd d)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) (hμ : μ ≠ 0)
    (hE : ∫⁻ x, (∫⁻ y, ENNReal.ofReal (besselKernel d 1 (x - y)) ∂μ) ^ 2 < ⊤) :
    ∃ x, CanonicalWienerSpace.P (T := T) x
      {ω | ∃ t : Icc (0 : ℝ) T, 0 < (t : ℝ) ∧ ω t ∈ K} ≠ 0 := by
  refine ⟨0, fun h0 => brownianHitting.measure_visit_pos hT hK hμK hμ hE 0 ?_⟩
  refine measure_mono_null (fun ω hω => ?_) h0
  obtain ⟨t, ht, hωt⟩ := hω
  exact ⟨t, (half_pos hT).trans_le ht, hωt⟩


/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, P4; the Borel case): for `T > 0`, a Borel polar set
is `(1,2)`-null. Sketch: otherwise P1 gives a compact `K ⊆ A` of positive capacity and P2 a
finite-energy measure on it. P3 then gives a start `x` from which `K` is hit at positive times
with positive probability, so `A ⊇ K` is not polar (monotonicity). -/
theorem isNull_of_isBrownianPolar_of_measurableSet (hT : 0 < T) {A : Set (Rd d)}
    (hA : MeasurableSet A) (h : IsBrownianPolar d T A) : besselCapacity.IsNull d 1 2 A := by
  by_contra hpos
  obtain ⟨K, hKA, hK, hKpos⟩ := exists_isCompact_besselCapacity_ne_zero hA hpos
  obtain ⟨μ, hμf, hμK, hμ0, hE⟩ := exists_measure_energy_lt_top hK hKpos
  obtain ⟨x, hx⟩ := exists_hitting_pos_of_energy hT hK hμK hμ0 hE
  exact hx (mono hKA h x)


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

/-- **Subgoal** (P0; Borel hull, so Definition 2.8 and Fukushima's notion coincide): a polar set
`S` (Definition 2.8, outer probability) is contained in a Borel polar set. Hence "polar" in the
paper's sense is the same as "contained in a Borel polar set" (Fukushima's sense of a polar set
being contained in a nearly Borel set never hit), and [Fuk93, p. 25] applies. Fukushima's exact
wording ([Fuk93] = LNM 1563, pp. 21–53) is not yet checked: the source is not in `sources/`.
Sketch: from `x₀ = 0`, P0a gives compact sets of paths `K_n`, avoiding `S` at positive times, with
`ℙ_0(K_nᶜ) < 1/n`. Let `R = ⋃_{n,m} {ω(t) : ω ∈ K_n, t ≥ 1/(m+1)}` (σ-compact) and `B = Rᶜ`
(a `G_δ`, so Borel), so `S ⊆ B`. For `s = 1/(m+1)` put `A = ⋂_n (θ_s K_n)ᶜ` (Borel). Paths
`θ_s ω`, `ω ∈ K_n`, only visit `R`, so hitting `B` during `[0, T-s]` lies in `A`, and
`ℙ_0(θ_s⁻¹ A) ≤ ℙ_0(K_nᶜ) → 0`. By P0c, `(P_s ℙ_·(A))(0) = 0`; by P0d, `ℙ_x(θ_s⁻¹ A) = 0` for all
`x`, and visiting `B` at times in `[s, T]` lies in `θ_s⁻¹ A`. A union over `m` finishes. -/
theorem exists_borel_hull_isBrownianPolar {S : Set (Rd d)}
    (h : IsBrownianPolar d T S) : ∃ B, MeasurableSet B ∧ S ⊆ B ∧ IsBrownianPolar d T B := by
  set E := {ω : CanonicalWienerSpace d T | ∃ t : Icc (0 : ℝ) T, 0 < (t : ℝ) ∧ ω t ∈ S}
  -- Step 1 (P0a): compact sets of paths from `0` that avoid `S` at positive times.
  have hK : ∀ n : ℕ, ∃ K, IsCompact K ∧ Disjoint K E ∧
      CanonicalWienerSpace.P (T := T) (0 : Rd d) Kᶜ < (n : ℝ≥0∞)⁻¹ := fun n =>
    exists_isCompact_disjoint_compl_lt (h 0) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  choose K hKc hKE hKP using hK
  -- Step 2: the σ-compact set `R` they visit at positive times; `B = Rᶜ`.
  set W : ℕ → Set (Icc (0 : ℝ) T) := fun m => {t | 1 / ((m : ℝ) + 1) ≤ (t : ℝ)} with hWdef
  have hWc : ∀ m, IsCompact (W m) := fun m =>
    (isClosed_le continuous_const continuous_subtype_val).isCompact
  set ev : CanonicalWienerSpace d T × Icc (0 : ℝ) T → Rd d := fun p => p.1 p.2 with hev_def
  have hev : Continuous ev := continuous_eval
  set R : ℕ → ℕ → Set (Rd d) := fun n m => ev '' (K n ×ˢ W m) with hRdef
  have hRc : ∀ n m, IsCompact (R n m) := fun n m => ((hKc n).prod (hWc m)).image hev
  set B := (⋃ n, ⋃ m, R n m)ᶜ with hBdef
  have hBm : MeasurableSet B := (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m =>
    (hRc n m).isClosed.measurableSet).compl
  have hnot : ∀ (n m : ℕ) (ω : CanonicalWienerSpace d T) (t : Icc (0 : ℝ) T), ω ∈ K n →
      1 / ((m : ℝ) + 1) ≤ t → ω t ∉ B := fun n m ω t hω ht hB =>
    hB (mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨m, ⟨(ω, t), ⟨hω, ht⟩, rfl⟩⟩⟩)
  refine ⟨B, hBm, fun y hy hyR => ?_, fun x => ?_⟩
  · simp only [mem_iUnion, hRdef] at hyR
    obtain ⟨n, m, ⟨ω, t⟩, ⟨hω, ht⟩, rfl⟩ := hyR
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht
    exact Set.disjoint_left.1 (hKE n) hω ⟨t, ht0, hy⟩
  -- Step 3: from any `x`, visiting `B` during `[s, T]` is null (`s = 1/(m+1)`).
  rw [brownianHitting.hitPos_eq_iUnion]
  refine measure_iUnion_null fun m => ?_
  set s : ℝ := 1 / ((m : ℝ) + 1) with hsdef
  have hs : 0 < s := by positivity
  by_cases hsT : s ≤ T
  swap
  · refine measure_mono_null (fun ω hω => ?_) measure_empty
    obtain ⟨t, ht, -⟩ := hω
    exact absurd (ht.trans t.2.2) hsT
  rw [brownianHitting.hitAfter_eq_preimage_shift hs.le B]
  set θ := brownianHitting.shiftPath (d := d) (T := T) s hs.le with hθdef
  set A : Set (CanonicalWienerSpace d (T - s)) := ⋂ n, (θ '' K n)ᶜ with hAdef
  have hAm : MeasurableSet A := MeasurableSet.iInter fun n =>
    (((hKc n).image (continuous_shiftPath hs.le)).isClosed.measurableSet).compl
  -- Step 3a: shifted `K_n`-paths only visit `R`, so they never hit `B`.
  have hsub : brownianHitting.hitEvent d (T - s) B ⊆ A := by
    rintro ω' ⟨u, hu⟩
    refine mem_iInter.2 fun n hω' => ?_
    obtain ⟨ω, hω, rfl⟩ := hω'
    exact hnot n m ω ⟨(u : ℝ) + s, by linarith [u.2.1], by linarith [u.2.2]⟩ hω
      (by show s ≤ (u : ℝ) + s; linarith [u.2.1]) hu
  -- Step 3b: from `0`, `θ_s⁻¹ A ⊆ K_nᶜ` for all `n`, so it is null.
  have h0 : CanonicalWienerSpace.P (T := T) (0 : Rd d) (θ ⁻¹' A) = 0 := by
    have hle : ∀ n : ℕ, CanonicalWienerSpace.P (T := T) (0 : Rd d) (θ ⁻¹' A) ≤ (n : ℝ≥0∞)⁻¹ :=
      fun n => (measure_mono (show θ ⁻¹' A ⊆ (K n)ᶜ from
        fun ω hω hωK =>
        (mem_iInter.1 (show θ ω ∈ A from hω) n) ⟨ω, hωK, rfl⟩)).trans (hKP n).le
    by_contra hne
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
    exact (hle n).not_gt hn
  -- Step 3c (P0c, P0d): Markov at time `s`; positivity of `p_s` moves this to every `x`.
  have hg : Measurable fun z => CanonicalWienerSpace.P (T := T - s) z A := by
    have := brownianHitting.measurable_lintegral_P (d := d) (T := T - s)
      (measurable_one.indicator hAm :
        Measurable (A.indicator (1 : CanonicalWienerSpace d (T - s) → ℝ≥0∞)))
    simpa only [lintegral_indicator_one hAm] using this
  rw [measure_shiftPath_preimage_eq_heatSemigroup hs hsT hAm] at h0
  refine measure_mono_null (preimage_mono hsub) ?_
  rw [measure_shiftPath_preimage_eq_heatSemigroup hs hsT hAm]
  exact heatSemigroup_eq_zero_of_eq_zero hs hg h0 x

/-- **Subgoal** ([Fuk93, Thms 4.1.2, 4.2.1], polar sets have capacity zero): for `T > 0`, a polar
set is `(1,2)`-null (if `B_{1,2}(K) > 0` for a compact `K ⊂ S`, the equilibrium potential
`ℙ_y(hit K)` is positive on a set of positive measure; capacitability). The paper gives no
proof, only [Fuk93, p. 25], so the steps P1–P4 follow Fukushima and Adams–Hedberg. P4 covers
Borel sets; P0 (`exists_borel_hull_isBrownianPolar`) puts any polar `S` inside a Borel polar
`B`, so Definition 2.8 agrees with Fukushima's notion, and `S ⊆ B` with `B` null finishes. -/
theorem isNull_of_isBrownianPolar (hT : 0 < T) {S : Set (Rd d)} (h : IsBrownianPolar d T S) :
    besselCapacity.IsNull d 1 2 S := by
  obtain ⟨B, hBm, hSB, hB⟩ := exists_borel_hull_isBrownianPolar h
  have hBn := isNull_of_isBrownianPolar_of_measurableSet hT hBm hB
  exact le_antisymm ((besselCapacity.mono hSB).trans hBn.le) bot_le

/-- **Subgoal** (Definition 2.8, [Fuk93, p. 25]). [Fuk93, p. 25]: `E` is polar iff `E` is
`(1, 2)`-polar. -/
theorem iff_isNull (hT : 0 < T) (S : Set (Rd d)) :
    IsBrownianPolar d T S ↔ besselCapacity.IsNull d 1 2 S := by
  refine ⟨isNull_of_isBrownianPolar hT, fun h => ?_⟩
  obtain ⟨G, hSG, hG, hGn⟩ := besselCapacity.exists_isGδ_isNull h
  exact mono hSG (of_ae_hitting_eq_zero hG.measurableSet (ae_hitting_eq_zero_of_isNull hGn))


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
