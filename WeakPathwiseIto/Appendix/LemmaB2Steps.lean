/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Bessel.IsBrownianPolar
public import WeakPathwiseIto.Occupation.DiscreteSeminorm
public import WeakPathwiseIto.Main.BalancedPartitions
public import WeakPathwiseIto.Main.GeometricMeshDecay
public import WeakPathwiseIto.Appendix.LemmaB1
public import WeakPathwiseIto.Appendix.HeatKernel

/-! # Proof of Lemma B.2, step by step

Following the paper: a subsequence with `∑_k ‖h_{m_k}‖_1 < ∞` and `h̃ := ∑_k h_{m_k}`;
`∫_0^T h̃(B(t)) dt < ∞` a.s. outside a polar set (Lemma B.1 and estimate (36) on each ball `K_R`,
every path lies in some `K_R`); the left Riemann sums `L_n(h) = ∑_i h(B(t_i)) Δ_i` converge to
`∫_0^T h(B(t)) dt` (the terms `A_n(h)` via the Markov property, estimate (35), Assumption 1,
the geometric decay with estimates (45), (34), Tonelli and Lemma B.1 for `G_{h,R}`; the first
interval separately); `‖h‖_{n,1,B} ≤ (1 + M_1) L_n(h) + δ_n h(B(T))`; and
`∫_0^T h_{m_k}(B) → 0` since the sum over `k` is `∫_0^T h̃(B) < ∞`. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace lemma_B_2

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Lemma B.2, the subsequence): since `‖h_m‖_1 → 0`, some subsequence (with indices
`≥ 1`) has `∑_k ‖h_{m_k}‖_1 < ∞`. -/
theorem exists_subseq_summable {h : ℕ → Rd d → ℝ}
    (hL1 : Tendsto (fun m => eLpNorm (h m) 1 volume) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, 1 ≤ φ k) ∧ ∑' k, eLpNorm (h (φ k)) 1 volume < ∞ := by
  have hev : ∀ n, ∀ᶠ k in atTop, eLpNorm (h k) 1 volume ≤ (2⁻¹ : ℝ≥0∞) ^ n ∧ 1 ≤ k :=
    fun n => (hL1.eventually (ge_mem_nhds (ENNReal.pow_pos (by simp) n))).and
      (eventually_ge_atTop 1)
  obtain ⟨φ, hφm, hφ⟩ := extraction_forall_of_eventually hev
  refine ⟨φ, hφm, fun k => (hφ k).2, ?_⟩
  calc ∑' k, eLpNorm (h (φ k)) 1 volume ≤ ∑' k, (2⁻¹ : ℝ≥0∞) ^ k :=
        ENNReal.tsum_le_tsum fun k => (hφ k).1
    _ = (1 - 2⁻¹)⁻¹ := ENNReal.tsum_geometric _
    _ < ∞ := by rw [ENNReal.one_sub_inv_two, inv_inv]; exact ENNReal.ofNat_lt_top

/-- **Subgoal** (Lemma B.2, "every Brownian path belongs to `Ω_R` for some `R`"): a continuous
path on `[0, T]` stays in some ball `K_R = B(0, R)`, `R ≥ 1` an integer. -/
theorem exists_ball_path (ω : CanonicalWienerSpace d T) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ t ∈ Icc 0 T, CanonicalWienerSpace.path ω t ∈ Metric.ball (0 : Rd d) R := by
  refine ⟨⌈‖ω‖⌉₊ + 1, by omega, fun t ht => ?_⟩
  have hp : CanonicalWienerSpace.path ω t = ω ⟨t, ht⟩ := by
    simp [CanonicalWienerSpace.path, CanonicalWienerSpace.B, ht]
  rw [hp, mem_ball_zero_iff]
  calc ‖ω ⟨t, ht⟩‖ ≤ ‖ω‖ := ω.norm_coe_le_norm _
    _ ≤ ⌈‖ω‖⌉₊ := Nat.le_ceil _
    _ < (⌈‖ω‖⌉₊ + 1 : ℕ) := by push_cast; linarith

/-- **Subgoal** (Lemma B.2, B2.36a; Tonelli and the Gaussian law of `B(t)` (M2)): for measurable
`F ≥ 0`, `E_{x₀} ∫_0^T F(B(t)) dt = ∫ F(x) ∫_0^T p_t(x - x₀) dt dx`. -/
theorem lintegral_path_eq_heatKernel (x₀ : Rd d) {F : Rd d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, (∫⁻ t in Ioc 0 T, F (CanonicalWienerSpace.path ω t))
        ∂CanonicalWienerSpace.P (T := T) x₀ =
      ∫⁻ x, F x * ∫⁻ t in Ioc 0 T, ENNReal.ofReal (heatKernel d t (x - x₀)) := by
  rcases le_or_gt T 0 with hT | hT
  · simp [Ioc_eq_empty_of_le hT]
  have := CanonicalWienerSpace.isProbabilityMeasure_P (d := d) (T := T) x₀
  have hB := brownianHitting.measurable_B_uncurry (d := d) hT.le
  have hG : Measurable fun p : ℝ × Rd d =>
      ENNReal.ofReal (heatKernel d p.1 (p.2 - x₀)) * F p.2 :=
    (ENNReal.measurable_ofReal.comp
      (by unfold heatKernel; fun_prop :
        Measurable fun p : ℝ × Rd d => heatKernel d p.1 (p.2 - x₀))).mul
      (hF.comp measurable_snd)
  calc ∫⁻ ω, (∫⁻ t in Ioc 0 T, F (CanonicalWienerSpace.path ω t))
        ∂CanonicalWienerSpace.P (T := T) x₀
      = ∫⁻ t in Ioc 0 T, ∫⁻ ω, F (CanonicalWienerSpace.B t ω)
          ∂CanonicalWienerSpace.P (T := T) x₀ :=
        lintegral_lintegral_swap
          (hF.comp (hB.comp (measurable_snd.prodMk measurable_fst))).aemeasurable
    _ = ∫⁻ t in Ioc 0 T, ∫⁻ x, ENNReal.ofReal (heatKernel d t (x - x₀)) * F x :=
        setLIntegral_congr_fun measurableSet_Ioc fun t ht =>
          brownianHitting.lintegral_B_eq_heatSemigroup ht.1 ht.2 hF x₀
    _ = ∫⁻ x, ∫⁻ t in Ioc 0 T, ENNReal.ofReal (heatKernel d t (x - x₀)) * F x :=
        lintegral_lintegral_swap hG.aemeasurable
    _ = _ := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_mul_const (f := fun t => ENNReal.ofReal (heatKernel d t (x - x₀))) _
          (ENNReal.measurable_ofReal.comp
            (by unfold heatKernel; fun_prop : Measurable fun t : ℝ => heatKernel d t (x - x₀))),
          mul_comm]


/-- **Subgoal** (Lemma B.2, B2.36b; eq. (32) in `ℝ≥0∞` form): for `d ≥ 1`, `w ≠ 0`, `|w| ≤ R`,
`∫_0^T p_t(w) dt ≤ C ν(|w|)` (`heatKernel.integral_le_potentialProfile` and integrability of
`t ↦ p_t(w)` on `(0, T]`). -/
theorem lintegral_heatKernel_le_potentialProfile (hd : 1 ≤ d) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ w : Rd d, w ≠ 0 → ‖w‖ ≤ R →
      ∫⁻ t in Ioc 0 T, ENNReal.ofReal (heatKernel d t w) ≤
        C * ENNReal.ofReal (potentialProfile d ‖w‖) := by
  obtain ⟨C', hC'⟩ := heatKernel.integral_le_potentialProfile (d := d) T R
  refine ⟨(max C' 0).toNNReal, fun w hw hwR => ?_⟩
  have hν : 0 ≤ potentialProfile d ‖w‖ := by
    unfold potentialProfile
    split_ifs
    · exact zero_le_one
    · exact add_nonneg zero_le_one (le_max_left _ _)
    · exact Real.rpow_nonneg (norm_nonneg _) _
  rw [← ofReal_integral_eq_lintegral_ofReal (heatKernel.integrableOn_Ioc hd hw T)]
  · calc ENNReal.ofReal (∫ t in Ioc 0 T, heatKernel d t w)
        ≤ ENNReal.ofReal (C' * potentialProfile d ‖w‖) := ENNReal.ofReal_le_ofReal (hC' w hw hwR)
      _ ≤ ENNReal.ofReal (max C' 0 * potentialProfile d ‖w‖) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hν)
      _ = _ := by rw [ENNReal.ofReal_mul (le_max_right _ _)]; rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have : (0 : ℝ) < t := ht.1
    unfold heatKernel
    positivity


/-- **Subgoal** (Lemma B.2, estimate (36)): for `d ≥ 1`,
`E_{x₀} ∫_0^T f(B(t)) 1_{K_R}(B(t)) dt = ∫_{K_R} f(x) ∫_0^T p_t(x - x₀) dt dx
≤ C_R ∫_{K_R} f(x) ν(|x - x₀|) dx` (Gaussian law of `B(t)` and eq. (32)). -/
theorem lintegral_path_indicator_le_potential (hd : 1 ≤ d) (x₀ : Rd d) (R : ℕ) :
    ∃ C : ℝ≥0, ∀ f : Rd d → ℝ≥0∞, Measurable f →
      ∫⁻ ω, (∫⁻ t in Ioc 0 T, (Metric.ball (0 : Rd d) R).indicator f
          (CanonicalWienerSpace.path ω t)) ∂CanonicalWienerSpace.P (T := T) x₀ ≤
        C * ∫⁻ x in Metric.ball (0 : Rd d) R,
          f x * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) := by
  obtain ⟨C, hC⟩ := lintegral_heatKernel_le_potentialProfile (T := T) hd (R + ‖x₀‖)
  refine ⟨C, fun f hf => ?_⟩
  have : Nontrivial (Rd d) := ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, by simp⟩⟩
  rw [lintegral_path_eq_heatKernel x₀ (hf.indicator measurableSet_ball),
    ← lintegral_indicator measurableSet_ball,
    ← lintegral_const_mul' (C : ℝ≥0∞) _ ENNReal.coe_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton x₀)] with x hx
  by_cases hxK : x ∈ Metric.ball (0 : Rd d) R
  · simp only [indicator_of_mem hxK]
    have hw : x - x₀ ≠ 0 := sub_ne_zero.2 hx
    have hwR : ‖x - x₀‖ ≤ R + ‖x₀‖ :=
      (norm_sub_le _ _).trans (by have := mem_ball_zero_iff.1 hxK; linarith)
    calc f x * ∫⁻ t in Ioc 0 T, ENNReal.ofReal (heatKernel d t (x - x₀))
        ≤ f x * (C * ENNReal.ofReal (potentialProfile d ‖x - x₀‖)) :=
          mul_le_mul' le_rfl (hC _ hw hwR)
      _ = C * (f x * ENNReal.ofReal (potentialProfile d ‖x - x₀‖)) := by ring
  · simp [indicator_of_notMem hxK]


/-- **Subgoal** (Lemma B.2, P0.a; Lemma B.1 for `[0, ∞]`-valued `f`): for measurable `f`
with `∫ f < ∞`, there is a polar `E` with `∫ f(x) ν(|x - x₀|) dx < ∞` for `x₀ ∉ E`
(B.1 applied to `f.toReal`). -/
theorem exists_polar_lintegral_potential_lt_top {f : Rd d → ℝ≥0∞} (hf : Measurable f)
    (hfi : ∫⁻ x, f x < ∞) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x₀ ∉ E,
      ∫⁻ x, f x * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) < ∞ := by
  have hi := integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfi.ne
  have hae : ∀ᵐ x, f x < ∞ := ae_lt_top hf hfi.ne
  obtain ⟨E, hE, hb⟩ := lemma_B_1.proof T hi
  refine ⟨E, hE, fun x₀ hx₀ => ?_⟩
  refine lt_of_eq_of_lt (lintegral_congr_ae (hae.mono fun x hx => ?_)) (hb x₀ hx₀)
  show f x * _ = ‖(f x).toReal‖ₑ * _
  rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]

/-- **Subgoal** (Lemma B.2, P0.b; estimate (36) and Markov): for `d ≥ 1`, if
`∫_{K_R} f ν(|x - x₀|) < ∞` then `∫_0^T 1_{K_R} f(B(t)) dt < ∞` `P_{x₀}`-almost surely. -/
theorem ae_lintegral_path_ball_lt_top (hd : 1 ≤ d) (x₀ : Rd d) (R : ℕ) {f : Rd d → ℝ≥0∞}
    (hf : Measurable f) (hfin : ∫⁻ x in Metric.ball (0 : Rd d) R,
      f x * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) < ∞) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀,
      ∫⁻ t in Ioc 0 T, (Metric.ball (0 : Rd d) R).indicator f
        (CanonicalWienerSpace.path ω t) < ∞ := by
  rcases le_or_gt T 0 with hT | hT
  · exact Eventually.of_forall fun ω => by simp [Ioc_eq_empty_of_le hT]
  obtain ⟨C, hC⟩ := lintegral_path_indicator_le_potential (T := T) hd x₀ R
  have hB := brownianHitting.measurable_B_uncurry (d := d) hT.le
  have hm : Measurable fun ω : CanonicalWienerSpace d T => ∫⁻ t in Ioc 0 T,
      (Metric.ball (0 : Rd d) R).indicator f (CanonicalWienerSpace.path ω t) :=
    ((hf.indicator measurableSet_ball).comp hB).lintegral_prod_left'
  refine ae_lt_top hm ?_
  exact ((hC f hf).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin)).ne

/-- **Subgoal** (Lemma B.2, P0.c): on `Ω_R` (the path stays in `K_R`),
`∫_0^T f(B) = ∫_0^T 1_{K_R} f(B)`. -/
theorem lintegral_path_eq_indicator_ball (ω : CanonicalWienerSpace d T) (R : ℕ) (f : Rd d → ℝ≥0∞)
    (hω : ∀ t ∈ Icc 0 T, CanonicalWienerSpace.path ω t ∈ Metric.ball (0 : Rd d) R) :
    ∫⁻ t in Ioc 0 T, f (CanonicalWienerSpace.path ω t) =
      ∫⁻ t in Ioc 0 T, (Metric.ball (0 : Rd d) R).indicator f
        (CanonicalWienerSpace.path ω t) := by
  refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [indicator_of_mem (hω t ⟨ht.1.le, ht.2⟩)]

/-- **Subgoal** (Lemma B.2, P0.d; `d = 0`): `ℝ^0` is a point, so `∫ f < ∞` forces `f(0) < ∞` and
`∫_0^T f(B(t)) dt = T f(0) < ∞` for every path. -/
theorem lintegral_path_lt_top_of_dim_zero (hd : d = 0) {f : Rd d → ℝ≥0∞} (hfi : ∫⁻ x, f x < ∞)
    (ω : CanonicalWienerSpace d T) :
    ∫⁻ t in Ioc 0 T, f (CanonicalWienerSpace.path ω t) < ∞ := by
  subst hd
  have hconst : ∀ x : Rd 0, f x = f 0 := fun x => congrArg f (Subsingleton.elim x 0)
  have hpos : (volume : Measure (Rd 0)) univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (NeZero.ne _)
  have h0 : f 0 ≠ ∞ := by
    intro htop
    have : ∫⁻ x, f x = ∞ := by
      rw [lintegral_congr fun x => hconst x, lintegral_const, htop, ENNReal.top_mul hpos]
    exact hfi.ne this
  rw [lintegral_congr fun t => hconst _, lintegral_const]
  exact ENNReal.mul_lt_top h0.lt_top (by simp)

/-- **Subgoal** (Lemma B.2, first claim): for measurable `f ≥ 0` with `∫ f < ∞` (the paper's
`h̃`), `∫_0^T f(B(t)) dt < ∞` almost surely for every starting point outside a polar set
`E⁰ = ⋃_R E⁰_R` (Lemma B.1 for `f 1_{K_R}` and estimate (36)). -/
theorem exists_polar_lintegral_path_lt_top {f : Rd d → ℝ≥0∞} (hf : Measurable f)
    (hfi : ∫⁻ x, f x < ∞) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x₀ ∉ E,
      ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀,
        ∫⁻ t in Ioc 0 T, f (CanonicalWienerSpace.path ω t) < ∞ := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · exact ⟨∅, fun x => by simp, fun x₀ _ =>
      Eventually.of_forall (lintegral_path_lt_top_of_dim_zero hd hfi)⟩
  obtain ⟨E, hE, hb⟩ := exists_polar_lintegral_potential_lt_top (T := T) hf hfi
  refine ⟨E, hE, fun x₀ hx₀ => ?_⟩
  have hR : ∀ R : ℕ, ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀,
      ∫⁻ t in Ioc 0 T, (Metric.ball (0 : Rd d) R).indicator f
        (CanonicalWienerSpace.path ω t) < ∞ := fun R =>
    ae_lintegral_path_ball_lt_top hd x₀ R hf ((setLIntegral_le_lintegral _ _).trans_lt (hb x₀ hx₀))
  filter_upwards [ae_all_iff.2 hR] with ω hω
  obtain ⟨R, _, hRω⟩ := exists_ball_path ω
  rw [lintegral_path_eq_indicator_ball ω R f hRω]
  exact hω R

/-- **Subgoal** (Lemma B.2, B2.Ma; P3.2b and M2 on rectangles): for `0 < s < t ≤ T`,
`P_{x₀}(B(s) ∈ A, B(t) ∈ A') = ∫_A p_s(x - x₀) ∫_{A'} p_{t-s}(y - x) dy dx`. -/
theorem measure_pair_mem_prod (x₀ : Rd d) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {A A' : Set (Rd d)} (hA : MeasurableSet A) (hA' : MeasurableSet A') :
    CanonicalWienerSpace.P (T := T) x₀ {ω | (CanonicalWienerSpace.path ω s,
        CanonicalWienerSpace.path ω t) ∈ A ×ˢ A'} =
      ∫⁻ x in A, ENNReal.ofReal (heatKernel d s (x - x₀)) *
        ∫⁻ y in A', ENNReal.ofReal (heatKernel d (t - s) (y - x)) := by
  have hT : 0 ≤ T := hs.le.trans (hst.le.trans ht)
  have hB := brownianHitting.measurable_B_uncurry (d := d) hT
  have hBm : ∀ r, Measurable (CanonicalWienerSpace.B (d := d) (T := T) r) := fun r =>
    hB.comp (measurable_const.prodMk measurable_id)
  have hS : MeasurableSet {ω : CanonicalWienerSpace d T | (CanonicalWienerSpace.path ω s,
      CanonicalWienerSpace.path ω t) ∈ A ×ˢ A'} := ((hBm s).prodMk (hBm t)) (hA.prod hA')
  have hPf : Measurable (brownianHitting.heatSemigroup d (t - s) (A'.indicator 1)) := by
    refine Measurable.lintegral_prod_right' (f := fun p : Rd d × Rd d =>
      ENNReal.ofReal (heatKernel d (t - s) (p.2 - p.1)) * A'.indicator 1 p.2) ?_
    exact (ENNReal.measurable_ofReal.comp (by unfold heatKernel; fun_prop)).mul
      ((measurable_one.indicator hA').comp measurable_snd)
  rw [← lintegral_indicator_one hS]
  have e1 : ∀ ω : CanonicalWienerSpace d T, {ω : CanonicalWienerSpace d T |
      (CanonicalWienerSpace.path ω s, CanonicalWienerSpace.path ω t) ∈ A ×ˢ A'}.indicator
        (1 : CanonicalWienerSpace d T → ℝ≥0∞) ω =
      A.indicator (1 : Rd d → ℝ≥0∞) (CanonicalWienerSpace.B s ω) *
        A'.indicator (1 : Rd d → ℝ≥0∞) (CanonicalWienerSpace.B t ω) := by
    intro ω
    by_cases h1 : CanonicalWienerSpace.B s ω ∈ A <;>
      by_cases h2 : CanonicalWienerSpace.B t ω ∈ A' <;>
      simp [indicator, CanonicalWienerSpace.path, h1, h2]
  simp_rw [e1]
  rw [brownianHitting.lintegral_B_mul_B_eq hs.le hst ht (measurable_one.indicator hA)
    (measurable_one.indicator hA') x₀,
    brownianHitting.lintegral_B_eq_heatSemigroup
      (g := fun x => A.indicator 1 x * brownianHitting.heatSemigroup d (t - s) (A'.indicator 1) x)
      hs (hst.le.trans ht) ((measurable_one.indicator hA).mul hPf) x₀]
  unfold brownianHitting.heatSemigroup
  rw [← lintegral_indicator hA]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ A
  · simp only [indicator_of_mem hx, Pi.one_apply, one_mul]
    congr 1
    rw [← lintegral_indicator hA']
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ A' <;> simp [indicator, hy]
  · simp [indicator_of_notMem hx]


/-- **Subgoal** (Lemma B.2, B2.Mb; the joint density of `(B(s), B(t))`): for `0 < s < t ≤ T` and
measurable `F ≥ 0` on `ℝ^d × ℝ^d`,
`E_{x₀} F(B(s), B(t)) = ∫ p_s(x - x₀) ∫ p_{t-s}(y - x) F(x, y) dy dx`. Sketch: the law of
`(B(s), B(t))` and the measure `p_s(x - x₀) dx ⊗ p_{t-s}(y - x) dy` are finite and agree on
rectangles (B2.Ma), a π-system generating the product σ-algebra. -/
theorem lintegral_pair_eq (x₀ : Rd d) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {F : Rd d × Rd d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (CanonicalWienerSpace.path ω s, CanonicalWienerSpace.path ω t)
        ∂CanonicalWienerSpace.P (T := T) x₀ =
      ∫⁻ x, ENNReal.ofReal (heatKernel d s (x - x₀)) *
        ∫⁻ y, ENNReal.ofReal (heatKernel d (t - s) (y - x)) * F (x, y) := by
  have := CanonicalWienerSpace.isProbabilityMeasure_P (d := d) (T := T) x₀
  have hT : 0 ≤ T := hs.le.trans (hst.le.trans ht)
  have hB := brownianHitting.measurable_B_uncurry (d := d) hT
  have hBm : ∀ r, Measurable (CanonicalWienerSpace.B (d := d) (T := T) r) := fun r =>
    hB.comp (measurable_const.prodMk measurable_id)
  set φ : CanonicalWienerSpace d T → Rd d × Rd d := fun ω =>
    (CanonicalWienerSpace.path ω s, CanonicalWienerSpace.path ω t) with hφdef
  have hφ : Measurable φ := (hBm s).prodMk (hBm t)
  set k₁ : Rd d → ℝ≥0∞ := fun x => ENNReal.ofReal (heatKernel d s (x - x₀)) with hk₁
  set k₂ : Rd d × Rd d → ℝ≥0∞ := fun p => ENNReal.ofReal (heatKernel d (t - s) (p.2 - p.1))
    with hk₂
  have hk₁m : Measurable k₁ := ENNReal.measurable_ofReal.comp (by unfold heatKernel; fun_prop)
  have hk₂m : Measurable k₂ := ENNReal.measurable_ofReal.comp (by unfold heatKernel; fun_prop)
  set ρ : Rd d × Rd d → ℝ≥0∞ := fun p => k₁ p.1 * k₂ p with hρ
  have hρm : Measurable ρ := (hk₁m.comp measurable_fst).mul hk₂m
  set ν : Measure (Rd d × Rd d) := (volume : Measure (Rd d × Rd d)).withDensity ρ
  -- integrals against `ν` are iterated integrals
  have hint : ∀ G : Rd d × Rd d → ℝ≥0∞, Measurable G →
      ∫⁻ p, G p ∂ν = ∫⁻ x, k₁ x * ∫⁻ y, k₂ (x, y) * G (x, y) := by
    intro G hG
    rw [lintegral_withDensity_eq_lintegral_mul _ hρm hG, Measure.volume_eq_prod,
      lintegral_prod _ (hρm.mul hG).aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_const_mul (k₁ x) (f := fun y => k₂ (x, y) * G (x, y))
      ((hk₂m.comp measurable_prodMk_left).mul (hG.comp measurable_prodMk_left))]
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply, hρ, mul_assoc]
  -- rectangles
  have hrect : ∀ A A' : Set (Rd d), MeasurableSet A → MeasurableSet A' →
      (CanonicalWienerSpace.P (T := T) x₀).map φ (A ×ˢ A') = ν (A ×ˢ A') := by
    intro A A' hA hA'
    rw [Measure.map_apply hφ (hA.prod hA')]
    change CanonicalWienerSpace.P (T := T) x₀ {ω | (CanonicalWienerSpace.path ω s,
      CanonicalWienerSpace.path ω t) ∈ A ×ˢ A'} = _
    rw [measure_pair_mem_prod x₀ hs hst ht hA hA',
      ← lintegral_indicator_one (hA.prod hA'), hint _ (measurable_one.indicator (hA.prod hA')),
      ← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, ← lintegral_indicator hA']
      congr 1
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ A' <;> simp [indicator, hx, hy, hk₂]
    · rw [indicator_of_notMem hx]
      have h0 : ∀ y, (A ×ˢ A').indicator (1 : Rd d × Rd d → ℝ≥0∞) (x, y) = 0 := fun y =>
        indicator_of_notMem (fun h : (x, y) ∈ A ×ˢ A' => hx h.1) _
      simp [h0]
  have huniv : (CanonicalWienerSpace.P (T := T) x₀).map φ univ = ν univ := by
    rw [← univ_prod_univ]; exact hrect _ _ MeasurableSet.univ MeasurableSet.univ
  have : IsFiniteMeasure ν := ⟨by rw [← huniv]; exact measure_lt_top _ _⟩
  have hmap : (CanonicalWienerSpace.P (T := T) x₀).map φ = ν := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ huniv
    rintro _ ⟨A, hA, A', hA', rfl⟩
    exact hrect A A' hA hA'
  calc ∫⁻ ω, F (CanonicalWienerSpace.path ω s, CanonicalWienerSpace.path ω t)
        ∂CanonicalWienerSpace.P (T := T) x₀
      = ∫⁻ p, F p ∂((CanonicalWienerSpace.P (T := T) x₀).map φ) :=
        (lintegral_map hF hφ).symm
    _ = _ := by rw [hmap, hint F hF]


/-- **Subgoal** (Lemma B.2, Markov property and the joint density of `(B(s), B(t))`): for
`0 < s < t ≤ T`, on `Ω_R = {B([0, T]) ⊂ K_R}`,
`E_{x₀}[1_{Ω_R} |h(B(s)) - h(B(t))|]
≤ ∫_{K_R} ∫_{K_R} |h(x) - h(y)| p_s(x - x₀) p_{t-s}(y - x) dy dx`. -/
theorem lintegral_indicator_increment_le (x₀ : Rd d) (R : ℕ) {h : Rd d → ℝ} (hh : Measurable h)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    ∫⁻ ω, {ω : CanonicalWienerSpace d T | ∀ u ∈ Icc 0 T,
        CanonicalWienerSpace.path ω u ∈ Metric.ball (0 : Rd d) R}.indicator
        (fun ω => ‖h (CanonicalWienerSpace.path ω s) - h (CanonicalWienerSpace.path ω t)‖ₑ) ω
        ∂CanonicalWienerSpace.P (T := T) x₀ ≤
      ∫⁻ x in Metric.ball (0 : Rd d) R, ∫⁻ y in Metric.ball (0 : Rd d) R,
        ‖h x - h y‖ₑ * ENNReal.ofReal (heatKernel d s (x - x₀)) *
          ENNReal.ofReal (heatKernel d (t - s) (y - x)) := by
  set K := Metric.ball (0 : Rd d) R
  set F : Rd d × Rd d → ℝ≥0∞ := fun p =>
    K.indicator (1 : Rd d → ℝ≥0∞) p.1 * K.indicator (1 : Rd d → ℝ≥0∞) p.2 * ‖h p.1 - h p.2‖ₑ
    with hFdef
  have hF : Measurable F :=
    (((measurable_one.indicator measurableSet_ball).comp measurable_fst).mul
      ((measurable_one.indicator measurableSet_ball).comp measurable_snd)).mul
      ((hh.comp measurable_fst).sub (hh.comp measurable_snd)).enorm
  have hsI : s ∈ Icc 0 T := ⟨hs.le, hst.le.trans ht⟩
  have htI : t ∈ Icc 0 T := ⟨hs.le.trans hst.le, ht⟩
  calc _ ≤ ∫⁻ ω, F (CanonicalWienerSpace.path ω s, CanonicalWienerSpace.path ω t)
        ∂CanonicalWienerSpace.P (T := T) x₀ := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ∀ u ∈ Icc 0 T, CanonicalWienerSpace.path ω u ∈ K
        · rw [indicator_of_mem (show ω ∈ {ω : CanonicalWienerSpace d T | ∀ u ∈ Icc 0 T,
              CanonicalWienerSpace.path ω u ∈ K} from hω)]
          simp [hFdef, indicator_of_mem (hω s hsI), indicator_of_mem (hω t htI)]
        · rw [indicator_of_notMem (show ω ∉ {ω : CanonicalWienerSpace d T | ∀ u ∈ Icc 0 T,
              CanonicalWienerSpace.path ω u ∈ K} from hω)]
          exact bot_le
    _ = ∫⁻ x, ENNReal.ofReal (heatKernel d s (x - x₀)) *
          ∫⁻ y, ENNReal.ofReal (heatKernel d (t - s) (y - x)) * F (x, y) :=
        lintegral_pair_eq x₀ hs hst ht hF
    _ = _ := by
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ K
        · rw [indicator_of_mem hx, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_indicator measurableSet_ball]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ K
          · simp only [hFdef, indicator_of_mem hx, indicator_of_mem hy, Pi.one_apply, one_mul,
              indicator_of_mem (show y ∈ Metric.ball (0 : Rd d) R from hy)]
            ring
          · simp [hFdef, indicator_of_notMem hy,
              indicator_of_notMem (show y ∉ Metric.ball (0 : Rd d) R from hy)]
        · simp [hFdef, indicator_of_notMem hx,
            indicator_of_notMem (show x ∉ Metric.ball (0 : Rd d) R from hx)]


/-- **Subgoal** (Lemma B.2, estimate (35) under Assumption 1): the left Riemann sums of
`∫_0^T p_t(x - x₀) dt` over the intervals not starting at `0` are bounded by `C ν(|x - x₀|)`,
uniformly in `n ≥ 1`. -/
theorem sum_heatKernel_le_potential {π : ℕ → Partition T} (_hT : 0 < T)
    (h1 : BalancedPartitions π) :
    ∃ C : ℝ, ∀ n, 1 ≤ n → ∀ x₀ x : Rd d, x ≠ x₀ →
      ∑ i ∈ Finset.univ.filter (fun i : Fin (π n).m => 1 ≤ (i : ℕ)),
          heatKernel d ((π n).left i) (x - x₀) * ((π n).right i - (π n).left i) ≤
        C * potentialProfile d ‖x - x₀‖ := by
  obtain ⟨M₁, hM₁⟩ := h1
  have hint : ∃ C' : ℝ, ∀ w : Rd d, w ≠ 0 →
      ∫ s in Ioc 0 T, heatKernel d s w ≤ C' * potentialProfile d ‖w‖ := by
    rcases Nat.lt_or_ge 2 d with hd | hd
    · exact heatKernel.integral_le_potentialProfile_of_two_lt hd T
    · interval_cases d
      · exact ⟨0, fun w hw => (hw (Subsingleton.elim _ _)).elim⟩
      · exact heatKernel.integral_le_potentialProfile_one T
      · exact heatKernel.integral_le_potentialProfile_two T
  obtain ⟨C', hC'⟩ := hint
  set K : ℝ := max (1 + M₁) 1 with hKdef
  have hK1 : 1 ≤ K := le_max_right _ _
  refine ⟨K ^ ((d : ℝ) / 2) * C', fun n hn x₀ x hx => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (hx (Subsingleton.elim _ _)).elim
  have hw : x - x₀ ≠ 0 := sub_ne_zero.2 hx
  have hratio : 1 + (π n).mesh / (π n).minGap ≤ K :=
    (by linarith [hM₁ n hn] : 1 + (π n).mesh / (π n).minGap ≤ 1 + M₁).trans (le_max_left _ _)
  have hK : ∀ i, 0 < (π n).left i → (π n).right i ≤ K * (π n).left i := fun i hi =>
    ((π n).right_le_mul_left i hi).trans (mul_le_mul_of_nonneg_right hratio hi.le)
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (π n).m)), i ∉ Finset.univ.filter
      (fun i : Fin (π n).m => 1 ≤ (i : ℕ)) →
      0 ≤ heatKernel d ((π n).left i) (x - x₀) * ((π n).right i - (π n).left i) := by
    intro i _ _
    have hl : 0 ≤ (π n).left i := ((π n).t_mem _).1
    refine mul_nonneg ?_ (sub_nonneg.2 ((π n).left_lt_right i).le)
    unfold heatKernel
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  calc _ ≤ ∑ i : Fin (π n).m, heatKernel d ((π n).left i) (x - x₀) *
          ((π n).right i - (π n).left i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) hnn
    _ ≤ K ^ ((d : ℝ) / 2) * ∫ s in Ioc 0 T, heatKernel d s (x - x₀) :=
        heatKernel.riemannSum_le_integral (π n) hd hw hK1 hK
    _ ≤ K ^ ((d : ℝ) / 2) * (C' * potentialProfile d ‖x - x₀‖) :=
        mul_le_mul_of_nonneg_left (hC' _ hw) (Real.rpow_nonneg (by linarith) _)
    _ = _ := by ring


/-- **Subgoal** (Lemma B.2, B2.5a; Assumption 2): the meshes `δ_n = |π_{n+1}|` are positive and
decay geometrically, `M δ_{n+1} ≤ δ_n` with `M > 1`. -/
theorem exists_geom_mesh {π : ℕ → Partition T} (h2 : GeometricMeshDecay π) :
    ∃ M : ℝ, 1 < M ∧ ∀ n, 0 < (π (n + 1)).mesh ∧ M * (π (n + 2)).mesh ≤ (π (n + 1)).mesh := by
  obtain ⟨M, hM, hM'⟩ := h2
  refine ⟨M, hM, fun n => ⟨?_, (GeometricMeshDecay.mesh_succ hM hM' (n := n + 1) (by omega)).2⟩⟩
  rcases n with _ | n
  · obtain ⟨hp, hle⟩ := GeometricMeshDecay.mesh_succ hM hM' (n := 1) le_rfl
    have : 0 < M * (π 2).mesh := mul_pos (by linarith) hp
    simpa using this.trans_le hle
  · exact (GeometricMeshDecay.mesh_succ hM hM' (n := n + 1) (by omega)).1

/-- **Subgoal** (Lemma B.2, B2.5b; estimate (34)): for geometrically decaying `δ_n`,
`∑_{n : δ_n ≥ s} δ_n⁻¹ ≤ (M/(M-1)) / s`. -/
theorem tsum_inv_indicator_le {δ : ℕ → ℝ} {M : ℝ} (hM : 1 < M) (hδ : ∀ n, 0 < δ n)
    (hdec : ∀ n, M * δ (n + 1) ≤ δ n) {s : ℝ} (hs : 0 < s) :
    ∑' n, ENNReal.ofReal (if s ≤ δ n then (δ n)⁻¹ else 0) ≤ ENNReal.ofReal (M / (M - 1) / s) := by
  have hM1 : 0 < M - 1 := by linarith
  set a : ℕ → ℝ := fun n => if s ≤ δ n then (δ n)⁻¹ else 0 with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => by
    simp only [ha]; split_ifs
    · exact inv_nonneg.2 (hδ n).le
    · exact le_rfl
  have key : ∀ N, ∑ n ∈ Finset.range N, a n ≤ (M - 1)⁻¹ / δ N ∧
      ∑ n ∈ Finset.range N, a n ≤ M / (M - 1) / s := by
    intro N
    induction N with
    | zero => simp; exact ⟨by have := hδ 0; positivity, by positivity⟩
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hN := hδ N
      have hN1 := hδ (N + 1)
      by_cases hsN : s ≤ δ N
      · have haN : a N = (δ N)⁻¹ := by simp [ha, hsN]
        rw [haN]
        have hK : (M - 1)⁻¹ / δ N + (δ N)⁻¹ = M / (M - 1) / δ N := by
          field_simp; ring
        constructor
        · calc _ ≤ (M - 1)⁻¹ / δ N + (δ N)⁻¹ := by linarith [ih.1]
            _ = M / (M - 1) / δ N := hK
            _ ≤ M / (M - 1) / (M * δ (N + 1)) := by
                gcongr; exact hdec N
            _ = (M - 1)⁻¹ / δ (N + 1) := by
                field_simp
        · calc _ ≤ (M - 1)⁻¹ / δ N + (δ N)⁻¹ := by linarith [ih.1]
            _ = M / (M - 1) / δ N := hK
            _ ≤ M / (M - 1) / s := by gcongr
      · have haN : a N = 0 := by simp [ha, hsN]
        rw [haN, add_zero]
        refine ⟨ih.1.trans ?_, ih.2⟩
        have : δ (N + 1) ≤ δ N := by nlinarith [hdec N]
        gcongr
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => ha0 n]
  exact ENNReal.ofReal_le_ofReal (key N).2

/-- **Subgoal** (Lemma B.2, B2.5c.1; Brownian scaling `s = |z|² u`):
`∫_0^∞ p_s(z) / s ds = |z|^{-d} ∫_0^∞ (2πu)^{-d/2} e^{-1/(2u)} / u du`. -/
theorem lintegral_heatKernel_div_eq_scaled (z : Rd d) (hz : z ≠ 0) :
    ∫⁻ s in Ioi 0, ENNReal.ofReal (heatKernel d s z / s) =
      ENNReal.ofReal (1 / ‖z‖ ^ d) *
        ∫⁻ u in Ioi 0, ENNReal.ofReal ((2 * Real.pi * u) ^ (-(d : ℝ) / 2) *
          Real.exp (-1 / (2 * u)) / u) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  set a := ‖z‖ ^ 2 with ha
  have ha0 : 0 < a := by positivity
  set f : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator fun s => ENNReal.ofReal (heatKernel d s z / s) with hf
  have hfm : Measurable f := by
    refine Measurable.indicator ?_ measurableSet_Ioi
    unfold heatKernel; fun_prop
  have hmap := Real.map_volume_mul_left ha0.ne'
  have h1 : ∫⁻ u, f (a * u) = ENNReal.ofReal (a⁻¹) * ∫⁻ s, f s := by
    rw [← lintegral_map hfm (measurable_const_mul a), hmap, lintegral_smul_measure,
      abs_of_pos (inv_pos.2 ha0), smul_eq_mul]
  have hfa : ∀ u, f (a * u) = (Ioi (0:ℝ)).indicator (fun u => ENNReal.ofReal (1 / ‖z‖ ^ d) *
      ENNReal.ofReal (a⁻¹) * ENNReal.ofReal ((2 * Real.pi * u) ^ (-(d : ℝ) / 2) *
          Real.exp (-1 / (2 * u)) / u)) u := by
    intro u
    by_cases hu : 0 < u
    · have hau : 0 < a * u := mul_pos ha0 hu
      simp only [hf, indicator_of_mem (show a * u ∈ Ioi (0:ℝ) from hau),
        indicator_of_mem (show u ∈ Ioi (0:ℝ) from hu)]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold heatKernel
      have e1 : (2 * Real.pi * (a * u)) ^ (-(d : ℝ) / 2) =
          ‖z‖ ^ (-(d:ℝ)) * (2 * Real.pi * u) ^ (-(d : ℝ) / 2) := by
        rw [show 2 * Real.pi * (a * u) = a * (2 * Real.pi * u) by ring,
          Real.mul_rpow ha0.le (by positivity), ha, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
        congr 2; push_cast; ring
      have e2 : -‖z‖ ^ 2 / (2 * (a * u)) = -1 / (2 * u) := by
        rw [ha]; field_simp
      rw [e1, e2, Real.rpow_neg hr.le, Real.rpow_natCast]
      field_simp
    · have hau : ¬ 0 < a * u := fun h => hu (pos_of_mul_pos_right h ha0.le)
      simp [hf, hau, hu]
  have h2 : ∫⁻ s in Ioi 0, ENNReal.ofReal (heatKernel d s z / s) = ∫⁻ s, f s := by
    rw [hf, lintegral_indicator measurableSet_Ioi]
  rw [h2]
  have h3 := h1
  simp_rw [hfa] at h3
  rw [lintegral_indicator measurableSet_Ioi,
    lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)] at h3
  have hc0 : ENNReal.ofReal a⁻¹ ≠ 0 := by simpa using inv_pos.2 ha0
  refine (ENNReal.mul_right_inj hc0 ENNReal.ofReal_ne_top).1 ?_
  rw [← h3, mul_comm (ENNReal.ofReal (1 / ‖z‖ ^ d)), mul_assoc]

/-- **Subgoal** (Lemma B.2, B2.5c.2; estimate (45)): for `d ≥ 1`,
`∫_0^∞ (2πu)^{-d/2} e^{-1/(2u)} / u du < ∞`. -/
theorem lintegral_profile_lt_top (hd : 1 ≤ d) :
    ∫⁻ u in Ioi 0, ENNReal.ofReal ((2 * Real.pi * u) ^ (-(d : ℝ) / 2) *
      Real.exp (-1 / (2 * u)) / u) < ∞ := by
  set q : ℝ → ℝ := fun u => (2 * Real.pi * u) ^ (-(d : ℝ) / 2) * Real.exp (-1 / (2 * u)) / u with hq
  have hpi : 0 < 2 * Real.pi := by positivity
  set c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hqform : ∀ u, 0 < u → q u = c * u ^ (-(d : ℝ) / 2) * Real.exp (-1 / (2 * u)) / u := by
    intro u hu
    simp only [hq, hc]
    rw [Real.mul_rpow hpi.le hu.le]
  rw [hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · -- bounded on (0, 1]
    set n := d + 1
    set K : ℝ := c * 2 ^ n * (n.factorial : ℝ)
    calc ∫⁻ u in Ioc 0 1, ENNReal.ofReal (q u) ≤ ∫⁻ _ in Ioc (0:ℝ) 1, ENNReal.ofReal K := by
          refine setLIntegral_mono' measurableSet_Ioc fun u hu => ENNReal.ofReal_le_ofReal ?_
          obtain ⟨hu0, hu1⟩ := hu
          rw [hqform u hu0]
          set x := 1 / (2 * u) with hx
          have hx0 : 0 ≤ x := by positivity
          have hux : u⁻¹ = 2 * x := by rw [hx]; field_simp
          have h1 : u ^ (-(d : ℝ) / 2) ≤ u ^ (-(d : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by
              have : (0:ℝ) ≤ d := by positivity
              linarith)
          have h2 : u ^ (-(d : ℝ)) = (2 * x) ^ d := by
            rw [Real.rpow_neg hu0.le, Real.rpow_natCast, ← inv_pow, hux]
          have hexp : x ^ n / n.factorial ≤ Real.exp x := Real.pow_div_factorial_le_exp x hx0 n
          have hexp' : x ^ n * Real.exp (-x) ≤ n.factorial := by
            rw [div_le_iff₀ (by positivity)] at hexp
            rw [Real.exp_neg]
            calc x ^ n * (Real.exp x)⁻¹ ≤ Real.exp x * n.factorial * (Real.exp x)⁻¹ := by gcongr
              _ = n.factorial := by field_simp
          have hem : Real.exp (-1 / (2 * u)) = Real.exp (-x) := by rw [hx, neg_div]
          rw [hem, div_eq_mul_inv, hux]
          calc c * u ^ (-(d : ℝ) / 2) * Real.exp (-x) * (2 * x)
              ≤ c * (2 * x) ^ d * Real.exp (-x) * (2 * x) := by
                gcongr; exact h1.trans h2.le
            _ = c * 2 ^ n * (x ^ n * Real.exp (-x)) := by simp only [n]; ring_nf
            _ ≤ K := by simp only [K]; gcongr
      _ < ∞ := by
          rw [setLIntegral_const, Real.volume_Ioc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · -- integrable tail on (1, ∞)
    have hint : IntegrableOn (fun u : ℝ => c * u ^ (-(d : ℝ) / 2 - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by
        have : (1:ℝ) ≤ d := by exact_mod_cast hd
        linarith) one_pos).const_mul c
    calc ∫⁻ u in Ioi 1, ENNReal.ofReal (q u)
        ≤ ∫⁻ u in Ioi 1, ENNReal.ofReal (c * u ^ (-(d : ℝ) / 2 - 1)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun u (hu : 1 < u) =>
            ENNReal.ofReal_le_ofReal ?_
          have hu0 : 0 < u := one_pos.trans hu
          rw [hqform u hu0, Real.rpow_sub hu0, Real.rpow_one]
          have he : Real.exp (-1 / (2 * u)) ≤ 1 := Real.exp_le_one_iff.2 (by
            rw [neg_div]; exact neg_nonpos.2 (by positivity))
          have hp : 0 ≤ u ^ (-(d : ℝ) / 2) := by positivity
          calc c * u ^ (-(d : ℝ) / 2) * Real.exp (-1 / (2 * u)) / u
              ≤ c * u ^ (-(d : ℝ) / 2) * 1 / u := by gcongr
            _ = c * (u ^ (-(d : ℝ) / 2) / u) := by ring
      _ < ∞ := hint.lintegral_lt_top

/-- **Subgoal** (Lemma B.2, geometric decay with estimates (45) and (34)):
`∑_n δ_n⁻¹ ∫_0^{δ_n} p_s(z) ds ≤ ∫_0^T p_s(z) M_3 / s ds ≤ C / |z|^d` for `z ≠ 0`. -/
theorem tsum_avg_heatKernel_le {π : ℕ → Partition T} (_hT : 0 < T)
    (h2 : GeometricMeshDecay π) :
    ∃ C : ℝ, ∀ z : Rd d, z ≠ 0 →
      ∑' n, ENNReal.ofReal ((π (n + 1)).mesh⁻¹ *
          ∫ s in (0 : ℝ)..(π (n + 1)).mesh, heatKernel d s z) ≤
        ENNReal.ofReal (C / ‖z‖ ^ d) := by
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    exact ⟨0, fun z hz => absurd (by ext i; exact i.elim0) hz⟩
  obtain ⟨M, hM, hgeom⟩ := exists_geom_mesh h2
  set δ : ℕ → ℝ := fun n => (π (n + 1)).mesh with hδdef
  have hδ : ∀ n, 0 < δ n := fun n => (hgeom n).1
  have hdec : ∀ n, M * δ (n + 1) ≤ δ n := fun n => (hgeom n).2
  set J := ∫⁻ u in Ioi 0, ENNReal.ofReal ((2 * Real.pi * u) ^ (-(d : ℝ) / 2) *
      Real.exp (-1 / (2 * u)) / u) with hJ
  have hJt : J ≠ ∞ := (lintegral_profile_lt_top hd).ne
  set K := M / (M - 1) with hK
  have hK0 : 0 ≤ K := div_nonneg (by linarith) (by linarith)
  refine ⟨K * J.toReal, fun z hz => ?_⟩
  have hpm : Measurable fun s : ℝ => heatKernel d s z := by unfold heatKernel; fun_prop
  have hp0 : ∀ s : ℝ, 0 < s → 0 ≤ heatKernel d s z := fun s hs => by unfold heatKernel; positivity
  set g : ℕ → ℝ → ℝ≥0∞ := fun n s =>
    ENNReal.ofReal (if s ≤ δ n then (δ n)⁻¹ else 0) * ENNReal.ofReal (heatKernel d s z) with hg
  have hgm : ∀ n, Measurable (g n) := fun n => by
    refine (ENNReal.measurable_ofReal.comp (Measurable.ite measurableSet_Iic measurable_const
      measurable_const)).mul (ENNReal.measurable_ofReal.comp hpm)
  have step1 : ∀ n, ENNReal.ofReal ((π (n + 1)).mesh⁻¹ *
      ∫ s in (0 : ℝ)..(π (n + 1)).mesh, heatKernel d s z) ≤ ∫⁻ s in Ioi 0, g n s := by
    intro n
    change ENNReal.ofReal ((δ n)⁻¹ * ∫ s in (0 : ℝ)..δ n, heatKernel d s z) ≤ _
    rw [intervalIntegral.integral_of_le (hδ n).le, ENNReal.ofReal_mul (inv_nonneg.2 (hδ n).le)]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 (δ n))] fun s => heatKernel d s z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hp0 s hs.1
    rw [integral_eq_lintegral_of_nonneg_ae hnn hpm.aestronglyMeasurable]
    calc ENNReal.ofReal (δ n)⁻¹ * ENNReal.ofReal (∫⁻ s in Ioc 0 (δ n),
          ENNReal.ofReal (heatKernel d s z)).toReal
        ≤ ENNReal.ofReal (δ n)⁻¹ * ∫⁻ s in Ioc 0 (δ n), ENNReal.ofReal (heatKernel d s z) := by
          gcongr; exact ENNReal.ofReal_toReal_le
      _ = ∫⁻ s in Ioc 0 (δ n), g n s := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
          simp [hg, hs.2]
      _ ≤ ∫⁻ s in Ioi 0, g n s := lintegral_mono_set Ioc_subset_Ioi_self
  calc ∑' n, ENNReal.ofReal ((π (n + 1)).mesh⁻¹ *
          ∫ s in (0 : ℝ)..(π (n + 1)).mesh, heatKernel d s z)
      ≤ ∑' n, ∫⁻ s in Ioi 0, g n s := ENNReal.tsum_le_tsum step1
    _ = ∫⁻ s in Ioi 0, ∑' n, g n s := (lintegral_tsum fun n => (hgm n).aemeasurable).symm
    _ ≤ ∫⁻ s in Ioi 0, ENNReal.ofReal K * ENNReal.ofReal (heatKernel d s z / s) := by
          refine setLIntegral_mono' measurableSet_Ioi fun s (hs : 0 < s) => ?_
          simp only [hg]
          rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_mul hK0, mul_div_assoc',
            ← div_mul_eq_mul_div,
            ENNReal.ofReal_mul (div_nonneg hK0 hs.le)]
          gcongr
          exact tsum_inv_indicator_le hM hδ hdec hs
    _ = ENNReal.ofReal K * (ENNReal.ofReal (1 / ‖z‖ ^ d) * J) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_heatKernel_div_eq_scaled z hz]
    _ = ENNReal.ofReal (K * J.toReal / ‖z‖ ^ d) := by
          rw [← ENNReal.ofReal_toReal hJt, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hK0]
          simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
          congr 1; ring

/-- **Subgoal** (Lemma B.2, An.1; pathwise): `|A_n(h)| ≤ ∑_{i ≥ 1} ∫_{t_i}^{t_{i+1}}
|h(ω(t_i)) - h(ω(t))| dt` (triangle inequality for sums and integrals). -/
theorem enorm_sum_integral_increment_le (Q : Partition T) (ω : ℝ → Rd d) (h : Rd d → ℝ) :
    ‖∑ i ∈ Finset.univ.filter (fun i : Fin Q.m => 1 ≤ (i : ℕ)),
        ∫ t in Q.left i..Q.right i, (h (ω (Q.left i)) - h (ω t))‖ₑ ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin Q.m => 1 ≤ (i : ℕ)),
        ∫⁻ t in Ioc (Q.left i) (Q.right i), ‖h (ω (Q.left i)) - h (ω t)‖ₑ := by
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [intervalIntegral.integral_of_le (Q.left_lt_right i).le]
  exact enorm_integral_le_lintegral_enorm _


/-- **Subgoal** (Lemma B.2, An.2a; `Ω_R` is an event): `{ω | B([0, T]) ⊂ B_R}` is Borel
(it is open in `C([0, T], ℝ^d)`, `[0, T]` being compact). -/
theorem measurableSet_ballPaths (R : ℝ) : MeasurableSet {ω : CanonicalWienerSpace d T |
    ∀ u ∈ Icc 0 T, CanonicalWienerSpace.path ω u ∈ Metric.ball (0 : Rd d) R} := by
  have : {ω : CanonicalWienerSpace d T | ∀ u ∈ Icc 0 T,
      CanonicalWienerSpace.path ω u ∈ Metric.ball (0 : Rd d) R} =
      {ω : CanonicalWienerSpace d T | MapsTo ω univ (Metric.ball (0 : Rd d) R)} := by
    ext ω
    simp only [mem_ofPred_eq, MapsTo, mem_univ, true_implies, CanonicalWienerSpace.path,
      CanonicalWienerSpace.B]
    constructor
    · intro h u
      have := h u u.2
      rwa [dite_eq_left u.2] at this
    · intro h u hu
      rw [dite_eq_left hu]
      exact @h ⟨u, hu⟩
  rw [this]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ Metric.isOpen_ball).measurableSet

/-- **Subgoal** (Lemma B.2, An.2b; joint measurability for Tonelli): for measurable `h` and
fixed `a`, `(t, ω) ↦ |h(B(a)) - h(B(t))|` is measurable. -/
theorem measurable_increment_uncurry (hT : 0 ≤ T) {h : Rd d → ℝ} (hh : Measurable h) (a : ℝ) :
    Measurable fun p : ℝ × CanonicalWienerSpace d T =>
      ‖h (CanonicalWienerSpace.path p.2 a) - h (CanonicalWienerSpace.path p.2 p.1)‖ₑ := by
  have hB := brownianHitting.measurable_B_uncurry (d := d) hT
  have ha : Measurable fun p : ℝ × CanonicalWienerSpace d T => CanonicalWienerSpace.B a p.2 :=
    hB.comp (measurable_const.prodMk measurable_snd)
  exact ((hh.comp ha).sub (hh.comp hB)).enorm

/-- **Subgoal** (Lemma B.2, An.2; An.1, Tonelli and the increment bound): for one partition `Q`,
`E_{x₀}[1_{Ω_R} |A(h)|] ≤ ∑_{i ≥ 1} ∫_{t_i}^{t_{i+1}} ∫_{K_R} ∫_{K_R} |h(x) - h(y)|
p_{t_i}(x - x₀) p_{t - t_i}(y - x) dy dx dt` (`t_i > 0` for `i ≥ 1`). -/
theorem lintegral_An_le (Q : Partition T) (x₀ : Rd d) (R : ℕ) {h : Rd d → ℝ}
    (hh : Measurable h) :
    ∫⁻ ω, {ω : CanonicalWienerSpace d T | ∀ u ∈ Icc 0 T,
        CanonicalWienerSpace.path ω u ∈ Metric.ball (0 : Rd d) R}.indicator
        (fun ω => ‖∑ i ∈ Finset.univ.filter (fun i : Fin Q.m => 1 ≤ (i : ℕ)),
          ∫ t in Q.left i..Q.right i, (h (CanonicalWienerSpace.path ω (Q.left i)) -
            h (CanonicalWienerSpace.path ω t))‖ₑ) ω
        ∂CanonicalWienerSpace.P (T := T) x₀ ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin Q.m => 1 ≤ (i : ℕ)),
        ∫⁻ t in Ioc (Q.left i) (Q.right i), ∫⁻ x in Metric.ball (0 : Rd d) R,
          ∫⁻ y in Metric.ball (0 : Rd d) R, ‖h x - h y‖ₑ *
            ENNReal.ofReal (heatKernel d (Q.left i) (x - x₀)) *
              ENNReal.ofReal (heatKernel d (t - Q.left i) (y - x)) := by
  set S := {ω : CanonicalWienerSpace d T | ∀ u ∈ Icc 0 T,
    CanonicalWienerSpace.path ω u ∈ Metric.ball (0 : Rd d) R} with hSdef
  have hS : MeasurableSet S := measurableSet_ballPaths (R : ℝ)
  have hT : 0 ≤ T := (Q.t_mem 0).2.trans' (Q.t_mem 0).1
  set g : Fin Q.m → ℝ × CanonicalWienerSpace d T → ℝ≥0∞ := fun i p =>
    ‖h (CanonicalWienerSpace.path p.2 (Q.left i)) - h (CanonicalWienerSpace.path p.2 p.1)‖ₑ
    with hg
  have hgm : ∀ i, Measurable (g i) := fun i => measurable_increment_uncurry hT hh (Q.left i)
  set f : Fin Q.m → CanonicalWienerSpace d T → ℝ≥0∞ := fun i ω =>
    ∫⁻ t in Ioc (Q.left i) (Q.right i), g i (t, ω) with hf
  have hfm : ∀ i, Measurable (f i) := fun i => (hgm i).lintegral_prod_left'
  have hpos : ∀ i : Fin Q.m, 1 ≤ (i : ℕ) → 0 < Q.left i := fun i hi => by
    rw [← Q.t_zero]
    exact Q.strictMono (by rw [Fin.lt_def]; simp; omega)
  calc _ ≤ ∫⁻ ω, S.indicator (fun ω => ∑ i ∈ Finset.univ.filter
        (fun i : Fin Q.m => 1 ≤ (i : ℕ)), f i ω) ω ∂CanonicalWienerSpace.P (T := T) x₀ :=
        lintegral_mono fun ω => indicator_le_indicator
          (enorm_sum_integral_increment_le Q (CanonicalWienerSpace.path ω) h)
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin Q.m => 1 ≤ (i : ℕ)),
          ∫⁻ ω in S, f i ω ∂CanonicalWienerSpace.P (T := T) x₀ := by
        rw [lintegral_indicator hS, lintegral_finsetSum _ fun i _ => hfm i]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi1 : 1 ≤ (i : ℕ) := (Finset.mem_filter.1 hi).2
        simp only [hf]
        have := CanonicalWienerSpace.isProbabilityMeasure_P (d := d) (T := T) x₀
        rw [lintegral_lintegral_swap (f := fun ω t => g i (t, ω))
          (((hgm i).comp measurable_swap).aemeasurable :)]
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        rw [← lintegral_indicator hS]
        exact lintegral_indicator_increment_le x₀ R hh (hpos i hi1) ht.1
          (ht.2.trans (Q.t_mem i.succ).2)

/-- **Subgoal** (Lemma B.2, An.3; Assumption 1 on one interval): for `d ≥ 1`, `w ≠ 0` and
`0 < a ≤ δ ≤ M a`, `∫_0^a p_u(w) du ≤ M a · δ⁻¹ ∫_0^δ p_u(w) du`. -/
theorem lintegral_Ioc_heatKernel_le_avg (hd : 0 < d) {w : Rd d} (hw : w ≠ 0) {a δ M : ℝ}
    (ha : 0 < a) (haδ : a ≤ δ) (hδ : δ ≤ M * a) :
    ∫⁻ u in Ioc 0 a, ENNReal.ofReal (heatKernel d u w) ≤
      ENNReal.ofReal (M * a) * ENNReal.ofReal (δ⁻¹ * ∫ u in (0 : ℝ)..δ, heatKernel d u w) := by
  have hδ0 : 0 < δ := ha.trans_le haδ
  have hfi := heatKernel.integrableOn_Ioc hd hw δ
  have hp : ∀ u ∈ Ioc (0 : ℝ) δ, 0 ≤ heatKernel d u w := fun u hu => by
    have : (0 : ℝ) < u := hu.1
    unfold heatKernel; positivity
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 δ)] fun u => heatKernel d u w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using hp u hu
  have hI : 0 ≤ ∫ u in (0 : ℝ)..δ, heatKernel d u w := by
    rw [intervalIntegral.integral_of_le hδ0.le]
    exact setIntegral_nonneg measurableSet_Ioc hp
  calc ∫⁻ u in Ioc 0 a, ENNReal.ofReal (heatKernel d u w)
      ≤ ∫⁻ u in Ioc 0 δ, ENNReal.ofReal (heatKernel d u w) :=
        lintegral_mono_set (Ioc_subset_Ioc_right haδ)
    _ = ENNReal.ofReal (∫ u in Ioc 0 δ, heatKernel d u w) :=
        (ofReal_integral_eq_lintegral_ofReal hfi hnn).symm
    _ = ENNReal.ofReal (δ * (δ⁻¹ * ∫ u in (0 : ℝ)..δ, heatKernel d u w)) := by
        rw [intervalIntegral.integral_of_le hδ0.le, ← mul_assoc, mul_inv_cancel₀ hδ0.ne',
          one_mul]
    _ ≤ ENNReal.ofReal (M * a * (δ⁻¹ * ∫ u in (0 : ℝ)..δ, heatKernel d u w)) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hδ (mul_nonneg (inv_nonneg.2 hδ0.le) hI))
    _ = _ := ENNReal.ofReal_mul (by linarith)


/-- **Subgoal** (Lemma B.2, An.4b; time shift): `∫_{(a,b]} F(t - a) dt = ∫_{(0,b-a]} F(u) du`. -/
theorem lintegral_Ioc_comp_sub (F : ℝ → ℝ≥0∞) (a b : ℝ) :
    ∫⁻ t in Ioc a b, F (t - a) = ∫⁻ u in Ioc 0 (b - a), F u := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  conv_rhs => rw [← lintegral_sub_right_eq_self _ a]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Ioc a b
  · have : t - a ∈ Ioc 0 (b - a) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [indicator_of_mem ht, indicator_of_mem this]
  · have : t - a ∉ Ioc 0 (b - a) := fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [indicator_of_notMem ht, indicator_of_notMem this]

/-- **Subgoal** (Lemma B.2, An.4c): for `y ≠ x`, `C / |y - x|^d` in `[0, ∞]` is
`C / edist(x, y)^d`. -/
theorem ofReal_div_norm_pow_eq (C : ℝ) (x y : Rd d) (hxy : y ≠ x) :
    ENNReal.ofReal (C / ‖y - x‖ ^ d) = ENNReal.ofReal C / edist x y ^ (d : ℝ) := by
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  rw [edist_dist, dist_comm, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg hpos.le (by positivity),
    Real.rpow_natCast, ENNReal.ofReal_div_of_pos (by positivity)]

/-- **Subgoal** (Lemma B.2, An.4d): the potential profile `ν(r)` is nonnegative for `r ≥ 0`. -/
theorem potentialProfile_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ potentialProfile d r := by
  unfold potentialProfile
  split_ifs
  · exact zero_le_one
  · exact add_nonneg zero_le_one (le_max_left _ _)
  · exact Real.rpow_nonneg hr _

/-- **Subgoal** (Lemma B.2, An.4e; one partition, An.3 on each interval with `δ = |π|`, `M = M_1`):
`∑_{i ≥ 1} p_{t_i}(x - x₀) ∫_{t_i}^{t_{i+1}} p_{t - t_i}(y - x) dt ≤
M_1 (∑_{i ≥ 1} p_{t_i}(x - x₀) Δ_i) · |π|⁻¹ ∫_0^{|π|} p_u(y - x) du`. -/
theorem sum_kernel_le_avg (hd : 0 < d) (Q : Partition T) {M₁ : ℝ} (hQ : Q.mesh / Q.minGap ≤ M₁)
    (x₀ x y : Rd d) (hyx : y ≠ x) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin Q.m => 1 ≤ (i : ℕ)),
        ENNReal.ofReal (heatKernel d (Q.left i) (x - x₀)) *
          ∫⁻ t in Ioc (Q.left i) (Q.right i),
            ENNReal.ofReal (heatKernel d (t - Q.left i) (y - x)) ≤
      ENNReal.ofReal M₁ * ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i : Fin Q.m => 1 ≤ (i : ℕ)),
          heatKernel d (Q.left i) (x - x₀) * (Q.right i - Q.left i)) *
        ENNReal.ofReal (Q.mesh⁻¹ * ∫ u in (0 : ℝ)..Q.mesh, heatKernel d u (y - x)) := by
  set A := ENNReal.ofReal (Q.mesh⁻¹ * ∫ u in (0 : ℝ)..Q.mesh, heatKernel d u (y - x))
  have hw : y - x ≠ 0 := sub_ne_zero.2 hyx
  have hp : ∀ s w, 0 ≤ s → 0 ≤ heatKernel d s w := fun s w hs => by
    unfold heatKernel
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hgap : ∀ i, 0 < Q.right i - Q.left i := fun i => sub_pos.2 (Q.left_lt_right i)
  have hmin : ∀ i : Fin Q.m, 0 < Q.minGap ∧ Q.minGap ≤ Q.right i - Q.left i := fun i => by
    have : Nonempty (Fin Q.m) := ⟨i⟩
    obtain ⟨l, hl⟩ := exists_eq_ciInf_of_finite (f := fun i => Q.right i - Q.left i)
    refine ⟨?_, ciInf_le (f := fun i => Q.right i - Q.left i) (Set.finite_range _).bddBelow i⟩
    rw [Partition.minGap, ← hl]; exact hgap l
  have hM : ∀ i : Fin Q.m, 0 ≤ M₁ := fun i =>
    (div_nonneg Q.mesh_nonneg (hmin i).1.le).trans hQ
  have hstep : ∀ i ∈ Finset.univ.filter (fun i : Fin Q.m => 1 ≤ (i : ℕ)),
      ENNReal.ofReal (heatKernel d (Q.left i) (x - x₀)) *
        ∫⁻ t in Ioc (Q.left i) (Q.right i),
          ENNReal.ofReal (heatKernel d (t - Q.left i) (y - x)) ≤
      ENNReal.ofReal M₁ * A * ENNReal.ofReal (heatKernel d (Q.left i) (x - x₀) *
        (Q.right i - Q.left i)) := by
    intro i _
    rw [lintegral_Ioc_comp_sub (fun u => ENNReal.ofReal (heatKernel d u (y - x)))]
    have hδ : Q.mesh ≤ M₁ * (Q.right i - Q.left i) := by
      have h1 : Q.mesh ≤ M₁ * Q.minGap := (div_le_iff₀ (hmin i).1).1 hQ
      exact h1.trans (mul_le_mul_of_nonneg_left (hmin i).2 (hM i))
    have key := lintegral_Ioc_heatKernel_le_avg hd hw (hgap i) (Q.gap_le_mesh i) hδ
    calc ENNReal.ofReal (heatKernel d (Q.left i) (x - x₀)) *
          ∫⁻ u in Ioc 0 (Q.right i - Q.left i), ENNReal.ofReal (heatKernel d u (y - x))
        ≤ ENNReal.ofReal (heatKernel d (Q.left i) (x - x₀)) *
            (ENNReal.ofReal (M₁ * (Q.right i - Q.left i)) * A) := by gcongr
      _ = _ := by
        rw [ENNReal.ofReal_mul (hM i), ENNReal.ofReal_mul
          (hp (Q.left i) (x - x₀) (Q.t_mem i.castSucc).1)]
        ring
  calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin Q.m => 1 ≤ (i : ℕ)),
        ENNReal.ofReal M₁ * A * ENNReal.ofReal (heatKernel d (Q.left i) (x - x₀) *
          (Q.right i - Q.left i)) := Finset.sum_le_sum hstep
    _ = _ := by
        rw [← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
          (f := fun i => heatKernel d (Q.left i) (x - x₀) * (Q.right i - Q.left i)) fun i _ =>
          mul_nonneg (hp (Q.left i) (x - x₀) (Q.t_mem i.castSucc).1) (hgap i).le]
        ring

/-- **Subgoal** (Lemma B.2, An.4a; estimate (35), An.3 and the geometric decay bound): for
`x ≠ x₀` and `y ≠ x`, `∑_n ∑_{i ≥ 1} p_{t_i}(x - x₀) ∫_{t_i}^{t_{i+1}} p_{t - t_i}(y - x) dt
≤ C ν(|x - x₀|) / |x - y|^d` (partitions `π_{n+1}`). -/
theorem tsum_kernel_le {π : ℕ → Partition T} (hT : 0 < T) (h1 : BalancedPartitions π)
    (h2 : GeometricMeshDecay π) :
    ∃ C : ℝ≥0, ∀ x₀ x y : Rd d, x ≠ x₀ → y ≠ x →
      ∑' n, ∑ i ∈ Finset.univ.filter (fun i : Fin (π (n + 1)).m => 1 ≤ (i : ℕ)),
        ENNReal.ofReal (heatKernel d ((π (n + 1)).left i) (x - x₀)) *
          ∫⁻ t in Ioc ((π (n + 1)).left i) ((π (n + 1)).right i),
            ENNReal.ofReal (heatKernel d (t - (π (n + 1)).left i) (y - x)) ≤
        C * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) / edist x y ^ (d : ℝ) := by
  obtain ⟨C1, hC1⟩ := sum_heatKernel_le_potential (d := d) hT h1
  obtain ⟨M₁, hM₁⟩ := h1
  obtain ⟨C2, hC2⟩ := tsum_avg_heatKernel_le (d := d) hT h2
  refine ⟨(max M₁ 0 * max C1 0 * max C2 0).toNNReal, fun x₀ x y hx hyx => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (hx (Subsingleton.elim _ _)).elim
  set ν := potentialProfile d ‖x - x₀‖ with hνdef
  have hν : 0 ≤ ν := potentialProfile_nonneg (norm_nonneg _)
  have hC : ((max M₁ 0 * max C1 0 * max C2 0).toNNReal : ℝ≥0∞) =
      ENNReal.ofReal (max M₁ 0 * max C1 0 * max C2 0) := rfl
  calc _ ≤ ∑' n, ENNReal.ofReal M₁ * ENNReal.ofReal (C1 * ν) *
        ENNReal.ofReal ((π (n + 1)).mesh⁻¹ *
          ∫ u in (0 : ℝ)..(π (n + 1)).mesh, heatKernel d u (y - x)) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        refine (sum_kernel_le_avg hd (π (n + 1)) (hM₁ (n + 1) (by omega)) x₀ x y hyx).trans ?_
        gcongr
        exact hC1 (n + 1) (by omega) x₀ x hx
    _ = ENNReal.ofReal M₁ * ENNReal.ofReal (C1 * ν) * ∑' n, ENNReal.ofReal
          ((π (n + 1)).mesh⁻¹ * ∫ u in (0 : ℝ)..(π (n + 1)).mesh, heatKernel d u (y - x)) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal M₁ * ENNReal.ofReal (C1 * ν) * ENNReal.ofReal (C2 / ‖y - x‖ ^ d) := by
        gcongr
        exact hC2 _ (sub_ne_zero.2 hyx)
    _ = ENNReal.ofReal M₁ * ENNReal.ofReal (C1 * ν) * ENNReal.ofReal C2 /
          edist x y ^ (d : ℝ) := by
        rw [ofReal_div_norm_pow_eq C2 x y hyx, mul_div_assoc]
    _ ≤ _ := by
        refine ENNReal.div_le_div_right ?_ _
        rw [hC, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ max M₁ 0 * max C1 0 * max C2 0)]
        calc ENNReal.ofReal M₁ * ENNReal.ofReal (C1 * ν) * ENNReal.ofReal C2
            ≤ ENNReal.ofReal (max M₁ 0) * ENNReal.ofReal (max C1 0 * ν) *
                ENNReal.ofReal (max C2 0) :=
              mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _))
                (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hν)))
                (ENNReal.ofReal_le_ofReal (le_max_left _ _))
          _ = _ := by
              rw [← ENNReal.ofReal_mul (le_max_right M₁ 0),
                ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ max M₁ 0 * (max C1 0 * ν))]
              congr 1; ring

/-- **Subgoal** (Lemma B.2, N.1; An.2 with Tonelli):
`E_{x₀}[1_{Ω_R} |A(h)|] ≤ ∫_{K_R} ∫_{K_R} |h(x) - h(y)|
∑_{i ≥ 1} p_{t_i}(x - x₀) ∫_{t_i}^{t_{i+1}} p_{t - t_i}(y - x) dt dy dx`. -/
theorem lintegral_An_le_kernel (Q : Partition T) (x₀ : Rd d) (R : ℕ) {h : Rd d → ℝ}
    (hh : Measurable h) :
    ∫⁻ ω, {ω : CanonicalWienerSpace d T | ∀ u ∈ Icc 0 T,
        CanonicalWienerSpace.path ω u ∈ Metric.ball (0 : Rd d) R}.indicator
        (fun ω => ‖∑ i ∈ Finset.univ.filter (fun i : Fin Q.m => 1 ≤ (i : ℕ)),
          ∫ t in Q.left i..Q.right i, (h (CanonicalWienerSpace.path ω (Q.left i)) -
            h (CanonicalWienerSpace.path ω t))‖ₑ) ω
        ∂CanonicalWienerSpace.P (T := T) x₀ ≤
      ∫⁻ x in Metric.ball (0 : Rd d) R, ∫⁻ y in Metric.ball (0 : Rd d) R, ‖h x - h y‖ₑ *
        ∑ i ∈ Finset.univ.filter (fun i : Fin Q.m => 1 ≤ (i : ℕ)),
          ENNReal.ofReal (heatKernel d (Q.left i) (x - x₀)) *
            ∫⁻ t in Ioc (Q.left i) (Q.right i),
              ENNReal.ofReal (heatKernel d (t - Q.left i) (y - x)) := by
  refine (lintegral_An_le Q x₀ R hh).trans (le_of_eq ?_)
  set K := Metric.ball (0 : Rd d) (R : ℝ)
  have hk : Measurable fun p : ℝ × Rd d => ENNReal.ofReal (heatKernel d p.1 p.2) := by
    unfold heatKernel; fun_prop
  have hhe : Measurable fun p : Rd d × Rd d => ‖h p.1 - h p.2‖ₑ :=
    ((hh.comp measurable_fst).sub (hh.comp measurable_snd)).enorm
  have hG : ∀ a : ℝ, Measurable fun q : (ℝ × Rd d) × Rd d =>
      ‖h q.1.2 - h q.2‖ₑ * ENNReal.ofReal (heatKernel d a (q.1.2 - x₀)) *
        ENNReal.ofReal (heatKernel d (q.1.1 - a) (q.2 - q.1.2)) := fun a =>
    ((hhe.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
      (hk.comp (measurable_const.prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_const)))).mul
      (hk.comp (((measurable_fst.comp measurable_fst).sub measurable_const).prodMk
        (measurable_snd.sub (measurable_snd.comp measurable_fst))))
  have hT' : ∀ a b : ℝ, Measurable fun q : (Rd d × Rd d) × ℝ =>
      ENNReal.ofReal (heatKernel d (q.2 - a) (q.1.2 - q.1.1)) := fun a b =>
    hk.comp ((measurable_snd.sub measurable_const).prodMk
      ((measurable_snd.comp measurable_fst).sub (measurable_fst.comp measurable_fst)))
  have hF : ∀ i : Fin Q.m, Measurable fun p : Rd d × Rd d => ‖h p.1 - h p.2‖ₑ *
      (ENNReal.ofReal (heatKernel d (Q.left i) (p.1 - x₀)) *
        ∫⁻ t in Ioc (Q.left i) (Q.right i),
          ENNReal.ofReal (heatKernel d (t - Q.left i) (p.2 - p.1))) := fun i =>
    hhe.mul ((hk.comp (measurable_const.prodMk (measurable_fst.sub measurable_const))).mul
      (hT' (Q.left i) (Q.right i)).lintegral_prod_right')
  have hi : ∀ i : Fin Q.m, ∫⁻ t in Ioc (Q.left i) (Q.right i), ∫⁻ x in K, ∫⁻ y in K,
      ‖h x - h y‖ₑ * ENNReal.ofReal (heatKernel d (Q.left i) (x - x₀)) *
        ENNReal.ofReal (heatKernel d (t - Q.left i) (y - x)) =
      ∫⁻ x in K, ∫⁻ y in K, ‖h x - h y‖ₑ *
        (ENNReal.ofReal (heatKernel d (Q.left i) (x - x₀)) *
          ∫⁻ t in Ioc (Q.left i) (Q.right i),
            ENNReal.ofReal (heatKernel d (t - Q.left i) (y - x))) := by
    intro i
    rw [lintegral_lintegral_swap ((hG (Q.left i)).lintegral_prod_right').aemeasurable]
    refine lintegral_congr fun x => ?_
    have hGx : Measurable fun q : ℝ × Rd d =>
        ‖h x - h q.2‖ₑ * ENNReal.ofReal (heatKernel d (Q.left i) (x - x₀)) *
          ENNReal.ofReal (heatKernel d (q.1 - Q.left i) (q.2 - x)) :=
      by unfold heatKernel; fun_prop
    rw [lintegral_lintegral_swap (f := fun t y => ‖h x - h y‖ₑ *
      ENNReal.ofReal (heatKernel d (Q.left i) (x - x₀)) *
        ENNReal.ofReal (heatKernel d (t - Q.left i) (y - x))) hGx.aemeasurable]
    refine lintegral_congr fun y => ?_
    rw [← mul_assoc, ← lintegral_const_mul]
    unfold heatKernel; fun_prop
  rw [Finset.sum_congr rfl fun i _ => hi i,
    ← lintegral_finsetSum _ fun i _ => (hF i).lintegral_prod_right']
  refine lintegral_congr fun x => ?_
  simp only
  rw [← lintegral_finsetSum (f := fun i y => ‖h x - h y‖ₑ *
      (ENNReal.ofReal (heatKernel d (Q.left i) (x - x₀)) *
        ∫⁻ t in Ioc (Q.left i) (Q.right i),
          ENNReal.ofReal (heatKernel d (t - Q.left i) (y - x)))) _
      fun i _ => (hF i).comp measurable_prodMk_left]
  refine lintegral_congr fun y => ?_
  rw [Finset.mul_sum]

/-- **Subgoal** (Lemma B.2, N.2; no measurability needed): `∑_n ∫ f_n ≤ ∫ ∑_n f_n` in `[0, ∞]`. -/
theorem tsum_lintegral_le_lintegral_tsum {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℕ → α → ℝ≥0∞) :
    ∑' n, ∫⁻ a, f n a ∂μ ≤ ∫⁻ a, ∑' n, f n a ∂μ := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hfin : ∀ s : Finset ℕ, ∑ n ∈ s, ∫⁻ a, f n a ∂μ ≤ ∫⁻ a, ∑ n ∈ s, f n a ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (add_le_add le_rfl ih).trans ?_
      simp only [Finset.sum_insert ha]
      exact le_lintegral_add _ _
  exact (hfin s).trans (lintegral_mono fun a => ENNReal.sum_le_tsum s)

/-- **Subgoal** (Lemma B.2, `∑_n E[1_{Ω_R} |A_n(h)|] ≤ C_R ∫_{K_R} G_{h,R}(x) ν(|x - x₀|) dx`),
with `A_n(h) = ∑_{i ≥ 1} ∫_{t_i}^{t_{i+1}} (h(B(t_i)) - h(B(t))) dt` and
`G_{h,R}(x) = 1_{K_R}(x) ∫_{K_R} |h(x) - h(y)| / |x - y|^d dy`. -/
theorem tsum_lintegral_An_le {π : ℕ → Partition T} (hT : 0 < T) (h1 : BalancedPartitions π)
    (h2 : GeometricMeshDecay π) (x₀ : Rd d) (R : ℕ) :
    ∃ C : ℝ≥0, ∀ h : Rd d → ℝ, Measurable h → 0 ≤ h →
      ∑' n, ∫⁻ ω, {ω : CanonicalWienerSpace d T | ∀ u ∈ Icc 0 T,
          CanonicalWienerSpace.path ω u ∈ Metric.ball (0 : Rd d) R}.indicator
          (fun ω => ‖∑ i ∈ Finset.univ.filter (fun i : Fin (π (n + 1)).m => 1 ≤ (i : ℕ)),
            ∫ t in (π (n + 1)).left i..(π (n + 1)).right i,
              (h (CanonicalWienerSpace.path ω ((π (n + 1)).left i)) -
                h (CanonicalWienerSpace.path ω t))‖ₑ) ω
          ∂CanonicalWienerSpace.P (T := T) x₀ ≤
        C * ∫⁻ x in Metric.ball (0 : Rd d) R, (∫⁻ y in Metric.ball (0 : Rd d) R,
          ‖h x - h y‖ₑ / edist x y ^ (d : ℝ)) * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) := by
  obtain ⟨C, hC⟩ := tsum_kernel_le (d := d) hT h1 h2
  refine ⟨C, fun h hh _ => ?_⟩
  set K := Metric.ball (0 : Rd d) (R : ℝ)
  set S : ℕ → Rd d → Rd d → ℝ≥0∞ := fun n x y =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin (π (n + 1)).m => 1 ≤ (i : ℕ)),
      ENNReal.ofReal (heatKernel d ((π (n + 1)).left i) (x - x₀)) *
        ∫⁻ t in Ioc ((π (n + 1)).left i) ((π (n + 1)).right i),
          ENNReal.ofReal (heatKernel d (t - (π (n + 1)).left i) (y - x)) with hS
  have hae : ∀ᵐ x ∂(volume : Measure (Rd d)).restrict K, ∀ y, y ≠ x → x ≠ x₀ := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      exact Eventually.of_forall fun x y hyx => absurd (Subsingleton.elim y x) hyx
    · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      have h0 : ∀ᵐ x : Rd d, x ∉ ({x₀} : Set (Rd d)) :=
        measure_eq_zero_iff_ae_notMem.1 (measure_singleton x₀)
      filter_upwards [ae_restrict_of_ae h0] with x hx y _ using hx
  have hpt : ∀ x, (∀ y, y ≠ x → x ≠ x₀) → ∀ y, ‖h x - h y‖ₑ * ∑' n, S n x y ≤
      ‖h x - h y‖ₑ / edist x y ^ (d : ℝ) *
        ((C : ℝ≥0∞) * ENNReal.ofReal (potentialProfile d ‖x - x₀‖)) := by
    intro x hx y
    by_cases hyx : y = x
    · subst hyx; simp
    · calc ‖h x - h y‖ₑ * ∑' n, S n x y
          ≤ ‖h x - h y‖ₑ * ((C : ℝ≥0∞) * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) /
              edist x y ^ (d : ℝ)) := by
            gcongr
            exact hC x₀ x y (hx y hyx) hyx
        _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have hCν : ∀ x : Rd d, (C : ℝ≥0∞) * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) ≠ ⊤ :=
    fun x => ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  calc _ ≤ ∑' n, ∫⁻ x in K, ∫⁻ y in K, ‖h x - h y‖ₑ * S n x y :=
        ENNReal.tsum_le_tsum fun n => lintegral_An_le_kernel (π (n + 1)) x₀ R hh
    _ ≤ ∫⁻ x in K, ∑' n, ∫⁻ y in K, ‖h x - h y‖ₑ * S n x y := tsum_lintegral_le_lintegral_tsum _ _
    _ ≤ ∫⁻ x in K, ∫⁻ y in K, ∑' n, ‖h x - h y‖ₑ * S n x y :=
        lintegral_mono fun x => tsum_lintegral_le_lintegral_tsum _ _
    _ = ∫⁻ x in K, ∫⁻ y in K, ‖h x - h y‖ₑ * ∑' n, S n x y := by
        simp only [ENNReal.tsum_mul_left]
    _ ≤ ∫⁻ x in K, ∫⁻ y in K, ‖h x - h y‖ₑ / edist x y ^ (d : ℝ) *
          ((C : ℝ≥0∞) * ENNReal.ofReal (potentialProfile d ‖x - x₀‖)) := by
        refine lintegral_mono_ae (hae.mono fun x hx => ?_)
        exact lintegral_mono fun y => hpt x hx y
    _ = ∫⁻ x in K, (C : ℝ≥0∞) * ((∫⁻ y in K, ‖h x - h y‖ₑ / edist x y ^ (d : ℝ)) *
          ENNReal.ofReal (potentialProfile d ‖x - x₀‖)) := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_mul_const' _ _ (hCν x)]
        ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.coe_ne_top

/-- **Subgoal** (Lemma B.2, R.1; Assumption 2): `|π_n| → 0`. -/
theorem tendsto_mesh_zero {π : ℕ → Partition T} (hT : 0 < T) (h2 : GeometricMeshDecay π) :
    Tendsto (fun n => (π n).mesh) atTop (𝓝 0) := by
  exact (tendsto_add_atTop_iff_nat 1).1 (h2.summable_mesh hT).tendsto_atTop_zero

/-- **Subgoal** (Lemma B.2, R.4; pathwise, additivity of the integral over the partition):
`∑_i g(t_i) Δ_i - ∫_0^T g = ∑_i ∫_{t_i}^{t_{i+1}} (g(t_i) - g(t)) dt` for `g ∈ L¹(0, T]`. -/
theorem riemannSum_sub_integral_eq (Q : Partition T) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 T)) :
    ∑ i : Fin Q.m, g (Q.left i) * (Q.right i - Q.left i) - ∫ t in Ioc 0 T, g t =
      ∑ i : Fin Q.m, ∫ t in Q.left i..Q.right i, (g (Q.left i) - g t) := by
  have hT : 0 ≤ T := by have := (Q.t_mem 0).2; rwa [Q.t_zero] at this
  have hii : ∀ i, IntervalIntegrable g volume (Q.left i) (Q.right i) := by
    intro i
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Q.left_lt_right i).le]
    exact hg.mono_set (Ioc_subset_Ioc (Q.t_mem _).1 (Q.t_mem _).2)
  set a : ℕ → ℝ := fun k => if h : k < Q.m + 1 then Q.t ⟨k, h⟩ else T with ha
  have hal : ∀ i : Fin Q.m, a i = Q.left i := fun i => by
    simp only [ha, Partition.left, dite_eq_left (show (i : ℕ) < Q.m + 1 by omega)]; rfl
  have har : ∀ i : Fin Q.m, a (i + 1) = Q.right i := fun i => by
    simp only [ha, Partition.right, dite_eq_left (show (i : ℕ) + 1 < Q.m + 1 by omega)]; rfl
  have hsplit : ∫ t in Ioc 0 T, g t = ∑ i : Fin Q.m, ∫ t in Q.left i..Q.right i, g t := by
    have h1 : ∑ i : Fin Q.m, ∫ t in Q.left i..Q.right i, g t =
        ∑ k ∈ Finset.range Q.m, ∫ t in a k..a (k + 1), g t := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => ∫ t in a k..a (k + 1), g t)]
      exact Finset.sum_congr rfl fun i _ => by rw [hal, har]
    rw [h1, intervalIntegral.sum_integral_adjacent_intervals fun k hk => by
      have := hii ⟨k, hk⟩; rwa [← hal ⟨k, hk⟩, ← har ⟨k, hk⟩] at this]
    have h0 : a 0 = 0 := by simp [ha, Q.t_zero]
    have hm : a Q.m = T := by
      simp only [ha, dite_eq_left (Nat.lt_succ_self Q.m)]
      exact Q.t_last
    rw [h0, hm, intervalIntegral.integral_of_le hT]
  rw [hsplit, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hii i),
    intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- **Subgoal** (Lemma B.2, R.5; continuity of the primitive): for `G ∈ L¹(ℝ)` and `s_n → 0`,
`∫_0^{s_n} G → 0`. -/
theorem tendsto_primitive_zero {G : ℝ → ℝ} (hG : Integrable G) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..s n, G t) atTop (𝓝 0) := by
  have hc := intervalIntegral.continuous_primitive (μ := volume) (f := G)
    (fun a b => hG.intervalIntegrable) 0
  have := (hc.tendsto 0).comp hs
  simp only [intervalIntegral.integral_same] at this
  exact this

/-- **Subgoal** (Lemma B.2, R.6; the first interval): for `g ≥ 0` in `L¹(0, T]`,
`|∫_0^{t_1} (g(0) - g(t)) dt| ≤ g(0) |π| + ∫_0^{|π|} 1_{(0,T]} g`. -/
theorem abs_first_interval_le (Q : Partition T) {g : ℝ → ℝ} (hg0 : ∀ t, 0 ≤ g t)
    (hg : IntegrableOn g (Ioc 0 T)) :
    |∑ i ∈ Finset.univ.filter (fun i : Fin Q.m => ¬ 1 ≤ (i : ℕ)),
        ∫ t in Q.left i..Q.right i, (g (Q.left i) - g t)| ≤
      g 0 * Q.mesh + ∫ t in (0 : ℝ)..Q.mesh, (Ioc 0 T).indicator g t := by
  set G := (Ioc 0 T).indicator g with hGdef
  have hGi : Integrable G := (integrable_indicator_iff measurableSet_Ioc).2 hg
  have hG0 : ∀ t, 0 ≤ G t := fun t => indicator_nonneg (fun t _ => hg0 t) t
  set B := g 0 * Q.mesh + ∫ t in (0 : ℝ)..Q.mesh, G t
  have hB : ∀ i ∈ Finset.univ.filter (fun i : Fin Q.m => ¬ 1 ≤ (i : ℕ)),
      |∫ t in Q.left i..Q.right i, (g (Q.left i) - g t)| ≤ B := by
    intro i hi
    have hi0 : (i : ℕ) = 0 := by simp at hi; omega
    have hl : Q.left i = 0 := by
      simp only [Partition.left]
      rw [show i.castSucc = 0 from Fin.ext (by simp [hi0]), Q.t_zero]
    have hr : Q.right i ≤ Q.mesh := by have := Q.gap_le_mesh i; rw [hl] at this; linarith
    have hrT : Q.right i ≤ T := (Q.t_mem _).2
    have hr0 : 0 ≤ Q.right i := hl ▸ (Q.left_lt_right i).le
    rw [hl]
    calc |∫ t in (0 : ℝ)..Q.right i, (g 0 - g t)|
        ≤ ∫ t in (0 : ℝ)..Q.right i, (g 0 + G t) := by
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le hr0 ?_
            (intervalIntegrable_const.add hGi.intervalIntegrable)
          refine Eventually.of_forall fun t ht => ?_
          have hG : G t = g t :=
            indicator_of_mem (show t ∈ Ioc 0 T from ⟨ht.1, ht.2.trans hrT⟩) g
          rw [hG, Real.norm_eq_abs]
          exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hg0 0), abs_of_nonneg (hg0 t)])
      _ = g 0 * Q.right i + ∫ t in (0 : ℝ)..Q.right i, G t := by
          rw [intervalIntegral.integral_add intervalIntegrable_const hGi.intervalIntegrable,
            intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ ≤ B := add_le_add (mul_le_mul_of_nonneg_left hr (hg0 0))
          (intervalIntegral.integral_mono_interval le_rfl hr0 hr
            (Eventually.of_forall hG0) hGi.intervalIntegrable)
  have hcard : (Finset.univ.filter (fun i : Fin Q.m => ¬ 1 ≤ (i : ℕ))).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => Fin.ext (by simp at ha hb; omega)
  have hBnn : 0 ≤ B := add_nonneg (mul_nonneg (hg0 0) Q.mesh_nonneg)
    (intervalIntegral.integral_nonneg Q.mesh_nonneg fun t _ => hG0 t)
  calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin Q.m => ¬ 1 ≤ (i : ℕ)),
        |∫ t in Q.left i..Q.right i, (g (Q.left i) - g t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (Finset.univ.filter (fun i : Fin Q.m => ¬ 1 ≤ (i : ℕ))).card • B :=
        Finset.sum_le_card_nsmul _ _ _ hB
    _ ≤ 1 • B := nsmul_le_nsmul_left hBnn hcard
    _ = B := one_nsmul B

/-- **Subgoal** (Lemma B.2, R.2; Lemma B.1 for `G_{h,R}`, `R ∈ ℕ`): under the regularity
hypothesis there is a polar `E` with `∫_{K_R} G_{h,R}(x) ν(|x - x₀|) dx < ∞` for every `R`
and `x₀ ∉ E`
(`G_{h,R} ∈ L¹` by the hypothesis on the compact `B̄_R`; `E = ⋃_R E_{h,R}`). -/
theorem exists_polar_lintegral_G_lt_top {h : Rd d → ℝ} (hm : Measurable h)
    (hreg : ∀ K : Set (Rd d), IsCompact K →
      ∫⁻ x in K, ∫⁻ y in K, ‖h x - h y‖ₑ / edist x y ^ (d : ℝ) < ⊤) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x₀ ∉ E, ∀ R : ℕ,
      ∫⁻ x in Metric.ball (0 : Rd d) R, (∫⁻ y in Metric.ball (0 : Rd d) R,
        ‖h x - h y‖ₑ / edist x y ^ (d : ℝ)) * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) < ∞ := by
  have hk : Measurable fun p : Rd d × Rd d => ‖h p.1 - h p.2‖ₑ / edist p.1 p.2 ^ (d : ℝ) :=
    ((hm.comp measurable_fst).sub (hm.comp measurable_snd)).enorm.div
      (measurable_edist.pow_const _)
  have hper : ∀ R : ℕ, ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x₀ ∉ E,
      ∫⁻ x in Metric.ball (0 : Rd d) R, (∫⁻ y in Metric.ball (0 : Rd d) R,
        ‖h x - h y‖ₑ / edist x y ^ (d : ℝ)) * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) < ∞ := by
    intro R
    set K := Metric.ball (0 : Rd d) (R : ℝ)
    set F : Rd d → ℝ≥0∞ := K.indicator fun x => ∫⁻ y in K, ‖h x - h y‖ₑ / edist x y ^ (d : ℝ)
      with hF
    have hFm : Measurable F := (hk.lintegral_prod_right').indicator measurableSet_ball
    have hFi : ∫⁻ x, F x < ∞ := by
      rw [hF, lintegral_indicator measurableSet_ball]
      refine lt_of_le_of_lt ?_ (hreg _ (isCompact_closedBall (0 : Rd d) R))
      calc ∫⁻ x in K, ∫⁻ y in K, ‖h x - h y‖ₑ / edist x y ^ (d : ℝ)
          ≤ ∫⁻ x in K, ∫⁻ y in Metric.closedBall (0 : Rd d) R,
              ‖h x - h y‖ₑ / edist x y ^ (d : ℝ) :=
            lintegral_mono fun x => lintegral_mono_set Metric.ball_subset_closedBall
        _ ≤ _ := lintegral_mono_set Metric.ball_subset_closedBall
    obtain ⟨E, hE, hb⟩ := exists_polar_lintegral_potential_lt_top (T := T) hFm hFi
    refine ⟨E, hE, fun x₀ hx₀ => lt_of_eq_of_lt ?_ (hb x₀ hx₀)⟩
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, hF, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hF, indicator_of_notMem hx, zero_mul]
  choose E hE hb using hper
  exact ⟨⋃ R, E R, IsBrownianPolar.iUnion hE,
    fun x₀ hx₀ R => hb R x₀ fun h => hx₀ (mem_iUnion.2 ⟨R, h⟩)⟩

/-- **Subgoal** (Lemma B.2, R.3a): `ω ↦ 1_{Ω_R}(ω) |A(h)(ω)|` is measurable. -/
theorem measurable_indicator_An (hT : 0 ≤ T) (Q : Partition T) (R : ℕ) {h : Rd d → ℝ}
    (hm : Measurable h) :
    Measurable fun ω => {ω : CanonicalWienerSpace d T | ∀ u ∈ Icc 0 T,
        CanonicalWienerSpace.path ω u ∈ Metric.ball (0 : Rd d) R}.indicator
        (fun ω => ‖∑ i ∈ Finset.univ.filter (fun i : Fin Q.m => 1 ≤ (i : ℕ)),
          ∫ t in Q.left i..Q.right i, (h (CanonicalWienerSpace.path ω (Q.left i)) -
            h (CanonicalWienerSpace.path ω t))‖ₑ) ω := by
  have hB := brownianHitting.measurable_B_uncurry (d := d) hT
  refine Measurable.indicator ?_ (measurableSet_ballPaths (R : ℝ))
  refine Measurable.enorm (Finset.measurable_sum _ fun i _ => ?_)
  have hf : Measurable fun p : ℝ × CanonicalWienerSpace d T =>
      h (CanonicalWienerSpace.B (Q.left i) p.2) - h (CanonicalWienerSpace.B p.1 p.2) :=
    (hm.comp (hB.comp (measurable_const.prodMk measurable_snd))).sub (hm.comp hB)
  have := (StronglyMeasurable.integral_prod_left
    (μ := (volume : Measure ℝ).restrict (Ioc (Q.left i) (Q.right i)))
    (f := fun t ω => h (CanonicalWienerSpace.B (Q.left i) ω) - h (CanonicalWienerSpace.B t ω))
    hf.stronglyMeasurable).measurable
  convert this using 2 with ω
  rw [intervalIntegral.integral_of_le (Q.left_lt_right i).le]
  rfl

/-- **Subgoal** (Lemma B.2, R.3; `A_n(h) → 0` a.s.): if `∫_{K_R} G_{h,R} ν(|x - x₀|) < ∞` for
every `R`, then `|A_n(h)| → 0` `P_{x₀}`-a.s. (`∑_n E[1_{Ω_R}|A_{n+1}|] < ∞`, Tonelli, and every path
lies in some `Ω_R`). -/
theorem ae_tendsto_An_zero {π : ℕ → Partition T} (hT : 0 < T) (h1 : BalancedPartitions π)
    (h2 : GeometricMeshDecay π) {h : Rd d → ℝ} (hm : Measurable h) (h0 : 0 ≤ h) (x₀ : Rd d)
    (hfin : ∀ R : ℕ, ∫⁻ x in Metric.ball (0 : Rd d) R, (∫⁻ y in Metric.ball (0 : Rd d) R,
        ‖h x - h y‖ₑ / edist x y ^ (d : ℝ)) * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) < ∞) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, Tendsto (fun n =>
      ‖∑ i ∈ Finset.univ.filter (fun i : Fin (π n).m => 1 ≤ (i : ℕ)),
        ∫ t in (π n).left i..(π n).right i, (h (CanonicalWienerSpace.path ω ((π n).left i)) -
          h (CanonicalWienerSpace.path ω t))‖ₑ) atTop (𝓝 0) := by
  have hR : ∀ R : ℕ, ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, Tendsto (fun n =>
      {ω : CanonicalWienerSpace d T | ∀ u ∈ Icc 0 T,
        CanonicalWienerSpace.path ω u ∈ Metric.ball (0 : Rd d) R}.indicator
        (fun ω => ‖∑ i ∈ Finset.univ.filter (fun i : Fin (π (n + 1)).m => 1 ≤ (i : ℕ)),
          ∫ t in (π (n + 1)).left i..(π (n + 1)).right i,
            (h (CanonicalWienerSpace.path ω ((π (n + 1)).left i)) -
              h (CanonicalWienerSpace.path ω t))‖ₑ) ω) atTop (𝓝 0) := by
    intro R
    obtain ⟨C, hC⟩ := tsum_lintegral_An_le hT h1 h2 x₀ R
    have hsum := (hC h hm h0).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (hfin R))
    have hmeas := fun n => measurable_indicator_An hT.le (π (n + 1)) R hm
    rw [← lintegral_tsum fun n => (hmeas n).aemeasurable] at hsum
    filter_upwards [ae_lt_top (Measurable.tsum hmeas) hsum.ne] with ω hω
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  filter_upwards [ae_all_iff.2 hR] with ω hω
  obtain ⟨R, _, hRω⟩ := exists_ball_path ω
  have := hω R
  simp only [indicator_of_mem (show ω ∈ {ω : CanonicalWienerSpace d T | ∀ u ∈ Icc 0 T,
    CanonicalWienerSpace.path ω u ∈ Metric.ball (0 : Rd d) R} from hRω)] at this
  exact (tendsto_add_atTop_iff_nat 1).1 this

/-- **Subgoal** (Lemma B.2, convergence of the Riemann sums): for measurable finite `h ≥ 0` with
`∫_K ∫_K |h(x) - h(y)| / |x - y|^d < ∞` on compacts, outside a polar set
`E_h = ⋃_R E_{h,R}` (Lemma B.1 for `G_{h,R}`), almost surely, if `∫_0^T h(B) < ∞` then
`L_n(h) = ∑_i h(B(t_i)) Δ_i → ∫_0^T h(B(t)) dt` (`A_n(h) → 0` by Tonelli; the first interval
contributes `t_1 h(x₀) - ∫_0^{t_1} h(B) → 0`). -/
theorem exists_polar_tendsto_riemannSum {π : ℕ → Partition T} (hT : 0 < T)
    (h1 : BalancedPartitions π) (h2 : GeometricMeshDecay π) {h : Rd d → ℝ} (hm : Measurable h)
    (h0 : 0 ≤ h) (hreg : ∀ K : Set (Rd d), IsCompact K →
      ∫⁻ x in K, ∫⁻ y in K, ‖h x - h y‖ₑ / edist x y ^ (d : ℝ) < ⊤) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x₀ ∉ E,
      ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀,
        ∫⁻ t in Ioc 0 T, ENNReal.ofReal (h (CanonicalWienerSpace.path ω t)) < ∞ →
        Tendsto (fun n => ∑ i : Fin (π n).m,
            ENNReal.ofReal (h (CanonicalWienerSpace.path ω ((π n).left i))) *
              ENNReal.ofReal ((π n).right i - (π n).left i)) atTop
          (𝓝 (∫⁻ t in Ioc 0 T, ENNReal.ofReal (h (CanonicalWienerSpace.path ω t)))) := by
  obtain ⟨E, hE, hfin⟩ := exists_polar_lintegral_G_lt_top (T := T) hm hreg
  refine ⟨E, hE, fun x₀ hx₀ => ?_⟩
  filter_upwards [ae_tendsto_An_zero hT h1 h2 hm h0 x₀ (hfin x₀ hx₀)] with ω hA hI
  set g : ℝ → ℝ := fun t => h (CanonicalWienerSpace.path ω t) with hgdef
  have hg0 : ∀ t, 0 ≤ g t := fun t => h0 _
  have hgm : Measurable g := hm.comp
    ((brownianHitting.measurable_B_uncurry (d := d) hT.le).comp
      (measurable_id.prodMk measurable_const))
  have hgi : IntegrableOn g (Ioc 0 T) :=
    ⟨hgm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hg0)).2 hI⟩
  have hIeq : ∫⁻ t in Ioc 0 T, ENNReal.ofReal (h (CanonicalWienerSpace.path ω t)) =
      ENNReal.ofReal (∫ t in Ioc 0 T, g t) :=
    (ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)).symm
  have hLeq : ∀ n, ∑ i : Fin (π n).m,
      ENNReal.ofReal (h (CanonicalWienerSpace.path ω ((π n).left i))) *
        ENNReal.ofReal ((π n).right i - (π n).left i) =
      ENNReal.ofReal (∑ i : Fin (π n).m, g ((π n).left i) * ((π n).right i - (π n).left i)) := by
    intro n
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (hg0 _) (sub_pos.2 ((π n).left_lt_right i)).le]
    exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_mul (hg0 _)).symm
  rw [hIeq]
  refine (ENNReal.tendsto_ofReal ?_).congr fun n => (hLeq n).symm
  set G := (Ioc 0 T).indicator g
  have hGi : Integrable G := (integrable_indicator_iff measurableSet_Ioc).2 hgi
  have hmesh := tendsto_mesh_zero hT h2
  have hfirst : Tendsto (fun n => ∑ i ∈ Finset.univ.filter (fun i : Fin (π n).m => ¬ 1 ≤ (i : ℕ)),
      ∫ t in (π n).left i..(π n).right i, (g ((π n).left i) - g t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (a := fun n => g 0 * (π n).mesh +
      ∫ t in (0 : ℝ)..(π n).mesh, G t) ?_
    · rw [Real.norm_eq_abs]; exact abs_first_interval_le (π n) hg0 hgi
    · simpa using (tendsto_const_nhds.mul hmesh).add (tendsto_primitive_zero hGi hmesh)
  have hAr : Tendsto (fun n => ∑ i ∈ Finset.univ.filter (fun i : Fin (π n).m => 1 ≤ (i : ℕ)),
      ∫ t in (π n).left i..(π n).right i, (g ((π n).left i) - g t)) atTop (𝓝 0) :=
    tendsto_zero_iff_enorm_tendsto_zero.2 hA
  refine tendsto_sub_nhds_zero_iff.1 ?_
  have hsum := hAr.add hfirst
  rw [add_zero] at hsum
  refine Tendsto.congr (fun n => ?_) hsum
  rw [riemannSum_sub_integral_eq (π n) hgi, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (π n).m => 1 ≤ (i : ℕ))]

/-- **Subgoal** (Lemma B.2, Assumption 1, right endpoints): if `|π| / |π|_ ≤ M_1` then
`∑ h(ω(t_{i+1})) Δ_i ≤ M_1 ∑ h(ω(t_i)) Δ_i + |π| h(ω(T))` (shift the index;
`Δ_i ≤ |π| ≤ M_1 Δ_{i+1}`, and the last right endpoint is `T`). -/
theorem sum_right_le_riemannSum {M₁ : ℝ} (Q : Partition T) (h : Q.mesh / Q.minGap ≤ M₁)
    (f : Rd d → ℝ≥0∞)
    (ω : ℝ → Rd d) :
    ∑ i : Fin Q.m, f (ω (Q.right i)) * ENNReal.ofReal (Q.right i - Q.left i) ≤
      ENNReal.ofReal M₁ * ∑ i : Fin Q.m, f (ω (Q.left i)) * ENNReal.ofReal (Q.right i - Q.left i) +
        ENNReal.ofReal Q.mesh * f (ω T) := by
  rcases Q with ⟨m, t, hmono, h0, hlast⟩
  cases m with
  | zero => simp
  | succ k =>
    set Q : Partition T := ⟨k + 1, t, hmono, h0, hlast⟩ with hQ
    have hgap : ∀ i, 0 < Q.right i - Q.left i := fun i => sub_pos.2 (Q.left_lt_right i)
    have hmin : 0 < Q.minGap := by
      obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin (k + 1) => Q.right i - Q.left i)
      simp only [Partition.minGap]
      rw [← hi]; exact hgap i
    have hmesh : Q.mesh ≤ M₁ * Q.minGap := (div_le_iff₀ hmin).1 h
    have hM : 0 ≤ M₁ := le_trans (div_nonneg Q.mesh_nonneg hmin.le) h
    have hstep : ∀ i j, Q.right i - Q.left i ≤ M₁ * (Q.right j - Q.left j) := fun i j =>
      (Q.gap_le_mesh i).trans (hmesh.trans (mul_le_mul_of_nonneg_left
        (ciInf_le (Set.finite_range _).bddBelow j) hM))
    have hrl : ∀ i : Fin k, Q.right i.castSucc = Q.left i.succ := fun i => by
      simp only [Partition.right, Partition.left, Fin.succ_castSucc]
    have hlastT : Q.right (Fin.last k) = T := by
      simp only [Partition.right, Fin.succ_last]; exact hlast
    rw [Fin.sum_univ_castSucc]
    set a : Fin (k + 1) → ℝ≥0∞ := fun i => f (ω (Q.left i)) * ENNReal.ofReal (Q.right i - Q.left i)
      with ha
    have hA : ∑ i : Fin k, f (ω (Q.right i.castSucc)) *
        ENNReal.ofReal (Q.right i.castSucc - Q.left i.castSucc) ≤
        ENNReal.ofReal M₁ * ∑ i : Fin (k + 1), a i := by
      calc ∑ i : Fin k, f (ω (Q.right i.castSucc)) *
            ENNReal.ofReal (Q.right i.castSucc - Q.left i.castSucc)
          ≤ ∑ i : Fin k, ENNReal.ofReal M₁ * a i.succ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [hrl i, ha]
            calc f (ω (Q.left i.succ)) * ENNReal.ofReal (Q.right i.castSucc - Q.left i.castSucc)
                ≤ f (ω (Q.left i.succ)) *
                    ENNReal.ofReal (M₁ * (Q.right i.succ - Q.left i.succ)) := by
                  gcongr; exact hstep _ _
              _ = _ := by rw [ENNReal.ofReal_mul hM]; ring
        _ = ENNReal.ofReal M₁ * ∑ i : Fin k, a i.succ := (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal M₁ * ∑ i : Fin (k + 1), a i := by
            rw [Fin.sum_univ_succ (f := a)]; gcongr; exact le_add_self
    have hB : f (ω (Q.right (Fin.last k))) *
        ENNReal.ofReal (Q.right (Fin.last k) - Q.left (Fin.last k)) ≤
        ENNReal.ofReal Q.mesh * f (ω T) := by
      rw [hlastT, mul_comm]
      gcongr
      have := Q.gap_le_mesh (Fin.last k)
      rw [hlastT] at this
      exact this
    exact add_le_add hA hB

/-- **Subgoal** (Lemma B.2, Assumption 1):
`‖h‖_{n,1,B} ≤ (1 + M_1) L_n(h) + δ_n h(B(T))` (the right endpoints are the left endpoints of the
next interval, `Δ_i ≤ M_1 Δ_{i+1}`). -/
theorem discreteSeminorm_le_riemannSum {π : ℕ → Partition T} (h1 : BalancedPartitions π) :
    ∃ M : ℝ≥0, ∀ n, 1 ≤ n → ∀ (f : Rd d → ℝ≥0∞) (ω : ℝ → Rd d),
      discreteSeminorm (π n) 1 f ω ≤
        (1 + M) * ∑ i : Fin (π n).m, f (ω ((π n).left i)) *
            ENNReal.ofReal ((π n).right i - (π n).left i) +
          ENNReal.ofReal (π n).mesh * f (ω T) := by
  obtain ⟨M₁, hM₁⟩ := h1
  refine ⟨M₁.toNNReal, fun n hn f ω => ?_⟩
  have hR := sum_right_le_riemannSum (π n) (hM₁ n hn) f ω
  have hM : ((M₁.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal M₁ := rfl
  simp only [discreteSeminorm, ENNReal.rpow_one, div_one, add_mul, Finset.sum_add_distrib]
  rw [hM]
  set L := ∑ i : Fin (π n).m, f (ω ((π n).left i)) *
    ENNReal.ofReal ((π n).right i - (π n).left i)
  set R := ∑ i : Fin (π n).m, f (ω ((π n).right i)) *
    ENNReal.ofReal ((π n).right i - (π n).left i)
  calc L + R ≤ L + (ENNReal.ofReal M₁ * L + ENNReal.ofReal (π n).mesh * f (ω T)) :=
        add_le_add le_rfl hR
    _ = 1 * L + ENNReal.ofReal M₁ * L + ENNReal.ofReal (π n).mesh * f (ω T) := by ring

/-- **Subgoal** (Lemma B.2, S.1, `h̃ ∈ L^1`): along a subsequence with `∑_k ‖h_{m_k}‖_1 < ∞`,
`h̃ := ∑_k h_{m_k}` has `∫ h̃ < ∞` (Tonelli; `‖h‖_1 = ∫ h` for `h ≥ 0`). -/
theorem lintegral_tsum_subseq_lt_top {h : ℕ → Rd d → ℝ} {φ : ℕ → ℕ} (hφ1 : ∀ k, 1 ≤ φ k)
    (hmeas : ∀ m, 1 ≤ m → Measurable (h m)) (hnonneg : ∀ m, 1 ≤ m → 0 ≤ h m)
    (hsum : ∑' k, eLpNorm (h (φ k)) 1 volume < ∞) :
    ∫⁻ x, ∑' k, ENNReal.ofReal (h (φ k) x) < ∞ := by
  rw [lintegral_tsum fun k => (hmeas _ (hφ1 k)).ennreal_ofReal.aemeasurable]
  refine lt_of_le_of_lt (le_of_eq (tsum_congr fun k => ?_)) hsum
  rw [eLpNorm_one_eq_lintegral_enorm]
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal (hnonneg _ (hφ1 k) x)]
  exact (hmeas _ (hφ1 k)).aestronglyMeasurable


/-- **Subgoal** (Lemma B.2, S.2, Tonelli along the path):
`∫_0^T ∑_k g_k(B(t)) dt = ∑_k ∫_0^T g_k(B(t)) dt` for measurable `g_k ≥ 0`. -/
theorem lintegral_path_tsum_eq (hT : 0 ≤ T) {g : ℕ → Rd d → ℝ≥0∞} (hg : ∀ k, Measurable (g k))
    (ω : CanonicalWienerSpace d T) :
    ∫⁻ t in Ioc 0 T, ∑' k, g k (CanonicalWienerSpace.path ω t) =
      ∑' k, ∫⁻ t in Ioc 0 T, g k (CanonicalWienerSpace.path ω t) := by
  have hp : Measurable fun t : ℝ => CanonicalWienerSpace.path ω t :=
    (brownianHitting.measurable_B_uncurry (d := d) hT).comp
      (measurable_id.prodMk measurable_const)
  exact lintegral_tsum fun k => ((hg k).comp hp).aemeasurable


/-- **Subgoal** (Lemma B.2, S.3, `limsup_n ‖h‖_{n,1,B} ≤ (1 + M_1) ∫_0^T h(B)`): from
`‖h‖_{n,1,B} ≤ (1 + M_1) L_n(h) + |π_n| h(B(T))`, `L_n(h) → ∫_0^T h(B)` and `|π_n| → 0`. -/
theorem exists_limsup_discreteSeminorm_le {π : ℕ → Partition T} (hT : 0 < T)
    (h1 : BalancedPartitions π) (h2 : GeometricMeshDecay π) :
    ∃ M : ℝ≥0, ∀ (f : Rd d → ℝ≥0∞) (ω : ℝ → Rd d) (I : ℝ≥0∞), f (ω T) ≠ ⊤ →
      Tendsto (fun n => ∑ i : Fin (π n).m, f (ω ((π n).left i)) *
        ENNReal.ofReal ((π n).right i - (π n).left i)) atTop (𝓝 I) →
      limsup (fun n => discreteSeminorm (π n) 1 f ω) atTop ≤ (1 + M) * I := by
  obtain ⟨M, hM⟩ := discreteSeminorm_le_riemannSum (d := d) h1
  refine ⟨M, fun f ω I hf hL => ?_⟩
  have hmesh : Tendsto (fun n => ENNReal.ofReal (π n).mesh * f (ω T)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_mesh_zero hT h2))
      (Or.inr hf)
    simpa using this
  have hR : Tendsto (fun n => (1 + (M : ℝ≥0∞)) * ∑ i : Fin (π n).m, f (ω ((π n).left i)) *
      ENNReal.ofReal ((π n).right i - (π n).left i) +
        ENNReal.ofReal (π n).mesh * f (ω T)) atTop (𝓝 ((1 + M) * I)) := by
    have := (ENNReal.Tendsto.const_mul (a := 1 + (M : ℝ≥0∞)) hL
      (Or.inr (by simp [ENNReal.add_eq_top]))).add hmesh
    simpa using this
  calc limsup (fun n => discreteSeminorm (π n) 1 f ω) atTop
      ≤ limsup (fun n => (1 + (M : ℝ≥0∞)) * ∑ i : Fin (π n).m, f (ω ((π n).left i)) *
          ENNReal.ofReal ((π n).right i - (π n).left i) +
            ENNReal.ofReal (π n).mesh * f (ω T)) atTop :=
        limsup_le_limsup ((eventually_ge_atTop 1).mono fun n hn => hM n hn f ω)
    _ = (1 + M) * I := hR.limsup_eq


/-- **Subgoal** (Lemma B.2, S.4, `E := E⁰ ∪ ⋃_k E_{h_{m_k}}` is polar). -/
theorem isBrownianPolar_union_iUnion {E₀ : Set (Rd d)} {E : ℕ → Set (Rd d)}
    (h₀ : IsBrownianPolar d T E₀) (h : ∀ k, IsBrownianPolar d T (E k)) :
    IsBrownianPolar d T (E₀ ∪ ⋃ k, E k) := by
  have hU := IsBrownianPolar.iUnion (d := d) (T := T)
    (S := fun n => Nat.casesOn n E₀ E) fun n => by cases n <;> simp [h₀, h]
  convert hU using 1
  ext x
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (hx | ⟨k, hx⟩)
    · exact ⟨0, hx⟩
    · exact ⟨k + 1, hx⟩
  · rintro ⟨n, hx⟩
    cases n with
    | zero => exact Or.inl hx
    | succ k => exact Or.inr ⟨k, hx⟩


/-- **Subgoal** (Lemma B.2, assembly; same statement as `lemma_B_2`): `E := E⁰ ∪ ⋃_k E_{h_{m_k}}`;
`limsup_n ‖h_{m_k}‖_{n,1,B} ≤ (1 + M_1) ∫_0^T h_{m_k}(B)`, and `∑_k ∫_0^T h_{m_k}(B) =
∫_0^T h̃(B) < ∞` forces `∫_0^T h_{m_k}(B) → 0`. -/
theorem proof {π : ℕ → Partition T}
    (hT : 0 < T) (h1 : BalancedPartitions π) (h2 : GeometricMeshDecay π) {h : ℕ → Rd d → ℝ}
    (hmeas : ∀ m, 1 ≤ m → Measurable (h m)) (hnonneg : ∀ m, 1 ≤ m → 0 ≤ h m)
    (_hint : ∀ m, 1 ≤ m → Integrable (h m))
    (hL1 : Tendsto (fun m => eLpNorm (h m) 1 volume) atTop (𝓝 0))
    (hreg : ∀ m, 1 ≤ m → ∀ K : Set (Rd d), IsCompact K →
      ∫⁻ x in K, ∫⁻ y in K, ‖h m x - h m y‖ₑ / edist x y ^ (d : ℝ) < ⊤) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, 1 ≤ φ k) ∧
      ∀ x₀ ∉ E, ∀ᵐ ω ∂(CanonicalWienerSpace.P (T := T) x₀), Tendsto
        (fun k => limsup (fun n => discreteSeminorm (π n) 1 (fun x => ‖h (φ k) x‖ₑ)
          (CanonicalWienerSpace.path ω)) atTop) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, hφ1, hsum⟩ := exists_subseq_summable hL1
  have hfm : Measurable fun x => ∑' k, ENNReal.ofReal (h (φ k) x) :=
    Measurable.tsum fun k => (hmeas _ (hφ1 k)).ennreal_ofReal
  obtain ⟨E₀, hE₀, hfin⟩ := exists_polar_lintegral_path_lt_top (T := T) hfm
    (lintegral_tsum_subseq_lt_top hφ1 hmeas hnonneg hsum)
  choose E hE hconv using fun k => exists_polar_tendsto_riemannSum (T := T) hT h1 h2
    (hmeas _ (hφ1 k)) (hnonneg _ (hφ1 k)) (hreg _ (hφ1 k))
  obtain ⟨M, hM⟩ := exists_limsup_discreteSeminorm_le (d := d) hT h1 h2
  refine ⟨E₀ ∪ ⋃ k, E k, isBrownianPolar_union_iUnion hE₀ hE, φ, hφ, hφ1, fun x₀ hx₀ => ?_⟩
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hx₀
  filter_upwards [hfin x₀ hx₀.1, ae_all_iff.2 fun k => hconv k x₀ (hx₀.2 k)] with ω hω hc
  set I : ℕ → ℝ≥0∞ := fun k =>
    ∫⁻ t in Ioc 0 T, ENNReal.ofReal (h (φ k) (CanonicalWienerSpace.path ω t)) with hIdef
  have hsumI : ∑' k, I k ≠ ⊤ := by
    rw [hIdef, ← lintegral_path_tsum_eq hT.le (fun k => (hmeas _ (hφ1 k)).ennreal_ofReal) ω]
    exact hω.ne
  have hIk : ∀ k, I k < ⊤ := fun k => lt_of_le_of_lt (ENNReal.le_tsum k) hsumI.lt_top
  have hI0 : Tendsto I atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsumI
  have hb : ∀ k, limsup (fun n => discreteSeminorm (π n) 1 (fun x => ‖h (φ k) x‖ₑ)
      (CanonicalWienerSpace.path ω)) atTop ≤ (1 + M) * I k := by
    intro k
    have he : (fun x => ‖h (φ k) x‖ₑ) = fun x => ENNReal.ofReal (h (φ k) x) :=
      funext fun x => Real.enorm_eq_ofReal (hnonneg _ (hφ1 k) x)
    rw [he]
    exact hM _ _ _ ENNReal.ofReal_ne_top (hc k (hIk k))
  have hR : Tendsto (fun k => (1 + (M : ℝ≥0∞)) * I k) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := 1 + (M : ℝ≥0∞)) hI0
      (Or.inr (by simp [ENNReal.add_eq_top]))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR (fun k => zero_le) hb


end lemma_B_2

end WeakPathwiseIto
