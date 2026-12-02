/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Bessel.NonnegPotentialBasic
public import WeakPathwiseIto.Bessel.IsBrownianPolar
public import WeakPathwiseIto.Bessel.BesselKernel
public import WeakPathwiseIto.Appendix.PotentialProfile

/-! # Proof of Lemma B.1, step by step

Following the paper: for `d = 1`, `ν ≡ 1`; for `d ≥ 2`, `ν(|z|) ≤ C_d (1 + g_2(z))` (the
asymptotics (4) of `g_2` at the origin), so
`∫ |h(x)| ν(|x - x₀|) dx ≤ C ‖h‖_1 + C (g_2 ⋆ |h|)(x₀)`; the set `E = {g_2 ⋆ |h| = ∞}` has
`B_{2,1}(E) ≤ B_{2,1}(E_N) ≤ ‖h‖_1 / N` for all `N`, so it is `(2,1)`-null; by [AM71] it is
`(1,2)`-null, hence polar ([Fuk93]). -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace lemma_B_1

variable {d : ℕ}

/-- **Subgoal** (Lemma B.1, `T ≤ 0`): with no times `t ∈ (0, T]`, every set is polar. -/
theorem isBrownianPolar_of_nonpos {T : ℝ} (hT : T ≤ 0) (S : Set (Rd d)) :
    IsBrownianPolar d T S := by
  intro x
  have : {ω : CanonicalWienerSpace d T | ∃ t : Icc (0 : ℝ) T, 0 < (t : ℝ) ∧ ω t ∈ S} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro t ht
    exact absurd (ht.trans_le (t.2.2.trans hT)) (lt_irrefl 0)
  rw [this, measure_empty]

/-- **Subgoal** (Lemma B.1, `d ≤ 1`): "the case `d = 1` is trivial since `ν ≡ 1`" (and `ℝ⁰` is a
point, where `ν(0) = 0`), so `E = ∅` works. -/
theorem lintegral_lt_top_of_le_one (hd : d ≤ 1) {h : Rd d → ℝ} (hh : Integrable h) (x₀ : Rd d) :
    ∫⁻ x, ‖h x‖ₑ * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) < ⊤ := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · have : ∀ x : Rd 0, ‖x - x₀‖ = 0 := fun x => by simp [Subsingleton.elim x x₀]
    simp [potentialProfile, this]
  · simp only [potentialProfile, ite_true, ENNReal.ofReal_one, mul_one]
    exact hh.2

/-- **Subgoal** (Lemma B.1, `g_2` at the origin for `d = 2`, the logarithmic case of (4)):
`g_2(x) ≥ c log(1/|x|)` near `0` for some `c > 0`. -/
theorem besselKernel_two_ge_log : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ x in 𝓝[≠] (0 : Rd 2), c * Real.log (1 / ‖x‖) ≤ besselKernel 2 2 x := by
  refine ⟨Real.exp (-(5 / 4)) / (2 * Real.pi), by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : Rd 2) one_pos)]
    with x hx0 hx1
  have hx0' : x ≠ 0 := hx0
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx0'
  have hr1 : ‖x‖ < 1 := by simpa using hx1
  set r := ‖x‖ with hr_def
  have hmeq := besselKernel.mul_eq_integral (d := 2) (α := 2) hx0'
  have e1 : (((2 : ℕ) : ℝ) - 2) / 2 - 1 = -1 := by norm_num
  have e2 : ((2 : ℕ) : ℝ) - 2 = 0 := by norm_num
  have e3 : ((2 : ℝ) - ((2 : ℕ) : ℝ)) / 2 = 0 := by norm_num
  rw [e1, e2, e3, Real.rpow_zero, Real.rpow_zero, one_mul, mul_one,
    show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.Gamma_one, mul_one] at hmeq
  rw [← hr_def] at hmeq
  set F : ℝ → ℝ := fun u => Real.exp (-u) * Real.exp (-r ^ 2 / (4 * u)) * u ^ (-1 : ℝ) with hF
  -- integrability on `(0, ∞)`
  have hFnn : ∀ u, 0 < u → 0 ≤ F u := fun u hu => by
    simp only [hF]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hu.le _)
  have hbound : ∀ u, 0 < u → F u ≤ 4 / r ^ 2 * Real.exp (-u) := by
    intro u hu
    have ha : 0 < r ^ 2 / (4 * u) := by positivity
    have h1 : r ^ 2 / (4 * u) ≤ Real.exp (r ^ 2 / (4 * u)) := by
      linarith [Real.add_one_le_exp (r ^ 2 / (4 * u))]
    have key : Real.exp (-r ^ 2 / (4 * u)) * u ^ (-1 : ℝ) ≤ 4 / r ^ 2 := by
      rw [Real.rpow_neg_one, show -r ^ 2 / (4 * u) = -(r ^ 2 / (4 * u)) by ring, Real.exp_neg]
      calc (Real.exp (r ^ 2 / (4 * u)))⁻¹ * u⁻¹ ≤ (r ^ 2 / (4 * u))⁻¹ * u⁻¹ :=
            mul_le_mul_of_nonneg_right (inv_anti₀ ha h1) (inv_nonneg.2 hu.le)
        _ = 4 / r ^ 2 := by field_simp
    simp only [hF]
    calc Real.exp (-u) * Real.exp (-r ^ 2 / (4 * u)) * u ^ (-1 : ℝ)
        = Real.exp (-u) * (Real.exp (-r ^ 2 / (4 * u)) * u ^ (-1 : ℝ)) := by ring
      _ ≤ Real.exp (-u) * (4 / r ^ 2) := mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
      _ = 4 / r ^ 2 * Real.exp (-u) := by ring
  have hFm : Measurable F := by simp only [hF]; fun_prop
  have hexpint : IntegrableOn (fun u : ℝ => 4 / r ^ 2 * Real.exp (-u)) (Ioi 0) := by
    have := (exp_neg_integrableOn_Ioi 0 one_pos).const_mul (4 / r ^ 2)
    simp only [neg_mul, one_mul] at this
    exact this
  have hInt : IntegrableOn F (Ioi 0) := by
    refine Integrable.mono' hexpint hFm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (hFnn u hu)]
    exact hbound u hu
  -- restrict to `[r², 1]`
  have hr2 : 0 < r ^ 2 := by positivity
  have hr21 : r ^ 2 ≤ 1 := by nlinarith
  have hsub : Icc (r ^ 2) 1 ⊆ Ioi 0 := fun u hu => lt_of_lt_of_le hr2 hu.1
  have hstep1 : ∫ u in Icc (r ^ 2) 1, F u ≤ ∫ u in Ioi 0, F u :=
    setIntegral_mono_set hInt
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact hFnn u hu)
      (Eventually.of_forall hsub)
  have hlow : ∀ u ∈ Icc (r ^ 2) 1, Real.exp (-(5 / 4)) * u⁻¹ ≤ F u := by
    intro u hu
    have hu0 : 0 < u := hsub hu
    simp only [hF, Real.rpow_neg_one]
    have h1 : Real.exp (-1) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith [hu.2])
    have h2 : Real.exp (-(1 / 4)) ≤ Real.exp (-r ^ 2 / (4 * u)) := by
      apply Real.exp_le_exp.2
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
      linarith [hu.1]
    have h3 : Real.exp (-(5 / 4)) = Real.exp (-1) * Real.exp (-(1 / 4)) := by
      rw [← Real.exp_add]; norm_num
    rw [h3]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le)
      (inv_nonneg.2 hu0.le)
  have hcont : ContinuousOn (fun u : ℝ => Real.exp (-(5 / 4)) * u⁻¹) (Icc (r ^ 2) 1) :=
    continuousOn_const.mul (continuousOn_inv₀.mono fun u hu => (hsub hu).ne')
  have hstep2 : ∫ u in Icc (r ^ 2) 1, Real.exp (-(5 / 4)) * u⁻¹ ≤ ∫ u in Icc (r ^ 2) 1, F u :=
    setIntegral_mono_on (hcont.integrableOn_compact isCompact_Icc) (hInt.mono_set hsub)
      measurableSet_Icc hlow
  have hval : ∫ u in Icc (r ^ 2) 1, Real.exp (-(5 / 4)) * u⁻¹ =
      2 * Real.exp (-(5 / 4)) * Real.log (1 / r) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr21,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hr2 one_pos,
      show (1 : ℝ) / r ^ 2 = (1 / r) ^ 2 by ring, Real.log_pow]
    push_cast; ring
  have htot : 2 * Real.exp (-(5 / 4)) * Real.log (1 / r) ≤ ∫ u in Ioi 0, F u := by
    rw [← hval]; exact hstep2.trans hstep1
  rw [show besselKernel 2 2 x = (4 * Real.pi)⁻¹ * ∫ u in Ioi 0, F u from hmeq]
  calc Real.exp (-(5 / 4)) / (2 * Real.pi) * Real.log (1 / r)
      = (4 * Real.pi)⁻¹ * (2 * Real.exp (-(5 / 4)) * Real.log (1 / r)) := by
        field_simp; ring
    _ ≤ (4 * Real.pi)⁻¹ * ∫ u in Ioi 0, F u :=
        mul_le_mul_of_nonneg_left htot (by positivity)

/-- **Subgoal** (Lemma B.1, `ν` is bounded away from the origin, `d ≥ 1`). -/
theorem potentialProfile_le_of_le {ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ r : ℝ, ε ≤ r → potentialProfile d r ≤ C := by
  refine ⟨1 + max 0 (Real.log (1 / ε)) + ε ^ (2 - (d : ℝ)), fun r hr => ?_⟩
  have hr0 : 0 < r := hε.trans_le hr
  have hm : 0 ≤ max 0 (Real.log (1 / ε)) := le_max_left _ _
  have hp : 0 ≤ ε ^ (2 - (d : ℝ)) := Real.rpow_nonneg hε.le _
  unfold potentialProfile
  split_ifs with h1 h2
  · linarith
  · have hlog : Real.log (1 / r) ≤ Real.log (1 / ε) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le hε hr)
    have : max 0 (Real.log (1 / r)) ≤ max 0 (Real.log (1 / ε)) := max_le_max le_rfl hlog
    linarith
  · have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
    have := Real.rpow_le_rpow_of_nonpos hε hr (by linarith : 2 - (d : ℝ) ≤ 0)
    linarith

/-- **Subgoal** (Lemma B.1, `ν(|z|) ≤ C_d (1 + g_2(z))` for `d ≥ 2`): near the origin from the
asymptotics (4) of `g_2` (`besselKernel.asymptotic_origin` for `d ≥ 3`,
`besselKernel_two_ge_log` for `d = 2`), elsewhere since `ν` is bounded and `g_2 ≥ 0`. -/
theorem potentialProfile_le_besselKernel (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ z : Rd d, z ≠ 0 → potentialProfile d ‖z‖ ≤ C * (1 + besselKernel d 2 z) := by
  have hnear : ∃ δ > 0, ∃ K : ℝ, ∀ z : Rd d, z ≠ 0 → ‖z‖ < δ →
      potentialProfile d ‖z‖ ≤ K * (1 + besselKernel d 2 z) := by
    rcases hd.eq_or_lt with rfl | h3
    · obtain ⟨c, hc, hev⟩ := besselKernel_two_ge_log
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hδ'⟩ := hev
      refine ⟨δ, hδ, 1 + 1 / c, fun z hz hzδ => ?_⟩
      have hlog : c * Real.log (1 / ‖z‖) ≤ besselKernel 2 2 z := hδ' (by simpa using hzδ) hz
      have hg := besselKernel.nonneg (d := 2) (α := 2) two_pos z
      have h1 : max 0 (Real.log (1 / ‖z‖)) ≤ besselKernel 2 2 z * (1 / c) := by
        rw [← div_eq_mul_one_div]
        exact max_le (div_nonneg hg hc.le) ((le_div_iff₀ hc).2 (by linarith))
      have h2 : 0 < 1 / c := by positivity
      simp only [potentialProfile, show (2 : ℕ) ≠ 1 by norm_num, ite_false, ite_true]
      nlinarith
    · obtain ⟨γ, hγ, ht⟩ := besselKernel.asymptotic_origin (d := d) (α := 2) two_pos
        (by exact_mod_cast h3)
      have hγi := inv_pos.2 hγ
      have hev := ht.eventually (lt_mem_nhds (show γ⁻¹ / 2 < γ⁻¹ by linarith))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hδ'⟩ := hev
      refine ⟨δ, hδ, 2 * γ, fun z hz hzδ => ?_⟩
      have hlow : γ⁻¹ / 2 < ‖z‖ ^ ((d : ℝ) - 2) * besselKernel d 2 z :=
        hδ' (by simpa using hzδ) hz
      have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
      have hg := besselKernel.nonneg (d := d) (α := 2) two_pos z
      have hd1 : d ≠ 1 := by omega
      have hd2 : d ≠ 2 := by omega
      simp only [potentialProfile, hd1, hd2, ite_false]
      have hp : ‖z‖ ^ (2 - (d : ℝ)) = (‖z‖ ^ ((d : ℝ) - 2))⁻¹ := by
        rw [← Real.rpow_neg hr.le]; ring_nf
      have hpos : 0 < ‖z‖ ^ ((d : ℝ) - 2) := Real.rpow_pos_of_pos hr _
      rw [hp, inv_eq_one_div, div_le_iff₀ hpos]
      have h1 : 2 * γ * (γ⁻¹ / 2) = 1 := by field_simp
      nlinarith [mul_lt_mul_of_pos_left hlow (by positivity : 0 < 2 * γ)]
  obtain ⟨δ, hδ, K, hK⟩ := hnear
  obtain ⟨C0, hC0⟩ := potentialProfile_le_of_le (d := d) (by omega) hδ
  refine ⟨max K (max C0 0), fun z hz => ?_⟩
  have hg := besselKernel.nonneg (d := d) (α := 2) two_pos z
  have h1 : 1 ≤ 1 + besselKernel d 2 z := by linarith
  rcases lt_or_ge ‖z‖ δ with h | h
  · exact (hK z hz h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · calc potentialProfile d ‖z‖ ≤ max C0 0 := (hC0 _ h).trans (le_max_left _ _)
      _ = max C0 0 * 1 := (mul_one _).symm
      _ ≤ max K (max C0 0) * (1 + besselKernel d 2 z) :=
        mul_le_mul (le_max_right _ _) h1 zero_le_one
          ((le_max_right _ _).trans (le_max_right _ _))

/-- **Subgoal** (Lemma B.1, symmetry of the radial kernel): `g_α(x - y) = g_α(y - x)`. -/
theorem besselKernel_sub_comm {α : ℝ} (x y : Rd d) :
    besselKernel d α (x - y) = besselKernel d α (y - x) := by
  simp only [besselKernel, norm_sub_rev]

/-- **Subgoal** (Lemma B.1, the integral bound): for `d ≥ 2` and `h ∈ L¹`,
`∫ |h(x)| ν(|x - x₀|) dx ≤ C ‖h‖_1 + C (g_2 ⋆ |h|)(x₀)` (the point `x = x₀` is null). -/
theorem lintegral_le_norm_add_potential (hd : 2 ≤ d) : ∃ C : ℝ≥0, ∀ (h : Rd d → ℝ) (x₀ : Rd d),
    ∫⁻ x, ‖h x‖ₑ * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) ≤
      (C * ∫⁻ x, ‖h x‖ₑ) + C * BesselSpace.nonnegPotential d 2 (fun x => |h x|) x₀ := by
  obtain ⟨C₀, hC₀⟩ := potentialProfile_le_besselKernel hd
  refine ⟨(max C₀ 1).toNNReal, fun h x₀ => ?_⟩
  set C : ℝ≥0 := (max C₀ 1).toNNReal with hC
  have hC1 : (1 : ℝ) ≤ max C₀ 1 := le_max_right _ _
  have hCe : (C : ℝ≥0∞) = ENNReal.ofReal (max C₀ 1) := rfl
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by
    rw [hCe]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  set G : Rd d → ℝ≥0∞ := fun x => ENNReal.ofReal (besselKernel d 2 (x - x₀)) with hG_def
  have hG : AEMeasurable G :=
    ((besselKernel.integrable (d := d) (α := 2) two_pos).aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_sub_right volume x₀)).aemeasurable.ennreal_ofReal
  have : Nontrivial (Rd d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ)
      (by rw [finrank_euclideanSpace, Fintype.card_fin]; omega)
  have hne : ∀ᵐ x ∂(volume : Measure (Rd d)), x ≠ x₀ := by
    rw [ae_iff]; simp
  have hpt : ∀ᵐ x ∂(volume : Measure (Rd d)),
      ENNReal.ofReal (potentialProfile d ‖x - x₀‖) ≤ C * (1 + G x) := by
    filter_upwards [hne] with x hx
    have hg := besselKernel.nonneg (d := d) (α := 2) two_pos (x - x₀)
    calc ENNReal.ofReal (potentialProfile d ‖x - x₀‖)
        ≤ ENNReal.ofReal (max C₀ 1 * (1 + besselKernel d 2 (x - x₀))) :=
          ENNReal.ofReal_le_ofReal ((hC₀ (x - x₀) (sub_ne_zero.2 hx)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
      _ = C * (1 + G x) := by
          rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_add zero_le_one hg,
            ENNReal.ofReal_one, hCe]
  obtain ⟨φ, hφm, hφle, hφeq⟩ := exists_measurable_le_lintegral_eq volume
    (fun x => ‖h x‖ₑ * ENNReal.ofReal (potentialProfile d ‖x - x₀‖))
  have hden0 : ∀ x, (C : ℝ≥0∞) * (1 + G x) ≠ 0 := fun x =>
    mul_ne_zero hC0 (by simp)
  have hdentop : ∀ x, (C : ℝ≥0∞) * (1 + G x) ≠ ⊤ := fun x =>
    ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp [G])
  set ψ : Rd d → ℝ≥0∞ := fun x => φ x / (C * (1 + G x)) with hψ_def
  have hψ : AEMeasurable ψ :=
    hφm.aemeasurable.div (aemeasurable_const.mul (aemeasurable_const.add hG))
  have hψle : ∀ᵐ x ∂(volume : Measure (Rd d)), ψ x ≤ ‖h x‖ₑ := by
    filter_upwards [hpt] with x hx
    exact ENNReal.div_le_of_le_mul ((hφle x).trans (by dsimp only; gcongr))
  have hφψ : ∀ x, φ x = C * ψ x + C * (G x * ψ x) := fun x => by
    have : φ x / (C * (1 + G x)) * (C * (1 + G x)) = φ x :=
      ENNReal.div_mul_cancel (hden0 x) (hdentop x)
    calc φ x = ψ x * (C * (1 + G x)) := this.symm
      _ = _ := by ring
  have hsym : ∀ y, G y = ENNReal.ofReal (besselKernel d 2 (x₀ - y)) := fun y => by
    show ENNReal.ofReal (besselKernel d 2 (y - x₀)) = _
    rw [besselKernel_sub_comm]
  rw [hφeq]
  calc ∫⁻ x, φ x = ∫⁻ x, C * ψ x + C * (G x * ψ x) := lintegral_congr hφψ
    _ = (C * ∫⁻ x, ψ x) + C * ∫⁻ x, G x * ψ x := by
        rw [lintegral_add_left' (hψ.const_mul _), lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    _ ≤ (C * ∫⁻ x, ‖h x‖ₑ) + C * BesselSpace.nonnegPotential d 2 (fun x => |h x|) x₀ := by
        gcongr (C : ℝ≥0∞) * ?_ + (C : ℝ≥0∞) * ?_
        · exact lintegral_mono_ae hψle
        · simp only [BesselSpace.nonnegPotential, show (2 : ℝ) ≠ 0 by norm_num, ite_false]
          apply lintegral_mono_ae
          filter_upwards [hψle] with y hy
          rw [hsym y, ← Real.enorm_eq_ofReal_abs]
          gcongr

/-- **Subgoal** (Lemma B.1, the potential depends only on the a.e. class of `h`, `α ≠ 0`). -/
theorem nonnegPotential_congr_ae {α : ℝ} (hα : α ≠ 0) {h h' : Rd d → ℝ} (hh : h =ᵐ[volume] h') :
    BesselSpace.nonnegPotential d α h = BesselSpace.nonnegPotential d α h' := by
  funext x
  simp only [BesselSpace.nonnegPotential, hα, ite_false]
  exact lintegral_congr_ae (hh.mono fun y hy => by simp only [hy])

/-- **Subgoal** (Lemma B.1, homogeneity of the potential): `g_α ⋆ (c h) = c (g_α ⋆ h)` for
`c ≥ 0`, `α ≠ 0`. -/
theorem nonnegPotential_const_mul {α : ℝ} (hα : α ≠ 0) {c : ℝ} (hc : 0 ≤ c) (h : Rd d → ℝ) :
    BesselSpace.nonnegPotential d α (fun x => c * h x) =
      fun x => ENNReal.ofReal c * BesselSpace.nonnegPotential d α h x := by
  exact BesselSpace.nonnegPotential_const_mul hα hc h

/-- **Subgoal** (Lemma B.1, a feasible `h` bounds the capacity, Definition 2.7). -/
theorem besselCapacity_le_of_feasible {α : ℝ} {p : ℝ≥0∞} {S : Set (Rd d)} {h : Rd d → ℝ}
    (hm : Measurable h) (h0 : 0 ≤ h) (hS : ∀ x ∈ S, 1 ≤ BesselSpace.nonnegPotential d α h x) :
    besselCapacity d α p S ≤ eLpNorm h p volume ^ p.toReal := by
  exact iInf_le_of_le h (iInf_le_of_le hm (iInf_le_of_le h0 (iInf_le _ hS)))

/-- **Subgoal** (Lemma B.1, `E = {g_2 ⋆ |h| = ∞}` is `(2,1)`-null): `E ⊂ E_N = {g_2 ⋆ |h| > N}`
and `h/N` (a Borel version) is feasible for `E_N`, so `B_{2,1}(E) ≤ ‖h‖_1 / N` for all `N`. -/
theorem isNull_potential_eq_top {h : Rd d → ℝ} (hh : Integrable h) :
    besselCapacity.IsNull d 2 1 {x | BesselSpace.nonnegPotential d 2 (fun y => |h y|) x = ⊤} := by
  have := @nonnegPotential_congr_ae
  have := @nonnegPotential_const_mul
  have := @besselCapacity_le_of_feasible
  set g : Rd d → ℝ := fun y => |hh.1.mk h y| with hg
  have hgm : Measurable g := hh.1.stronglyMeasurable_mk.measurable.abs
  have hpot : BesselSpace.nonnegPotential d 2 (fun y => |h y|) =
      BesselSpace.nonnegPotential d 2 g :=
    nonnegPotential_congr_ae two_ne_zero (hh.1.ae_eq_mk.mono fun y hy => by simp [hg, hy])
  have hgi : eLpNorm g 1 volume ≠ ⊤ := by
    have : Integrable g := (hh.congr hh.1.ae_eq_mk).abs
    exact (memLp_one_iff_integrable.2 this).eLpNorm_lt_top.ne
  have key : ∀ ε : ℝ, 0 < ε →
      besselCapacity d 2 1 {x | BesselSpace.nonnegPotential d 2 (fun y => |h y|) x = ⊤} ≤
        ENNReal.ofReal ε * eLpNorm g 1 volume := by
    intro ε hε
    refine (besselCapacity_le_of_feasible (h := fun x => ε * g x) (hgm.const_mul _)
      (fun x => mul_nonneg hε.le (abs_nonneg _)) fun x hx => ?_).trans_eq ?_
    · rw [nonnegPotential_const_mul two_ne_zero hε.le]
      simp only [mem_ofPred_eq, hpot] at hx
      simp [hx, ENNReal.ofReal_pos.2 hε |>.ne']
    · have hsm : (fun x => ε * g x) = ε • g := rfl
      rw [hsm, eLpNorm_const_smul, ENNReal.toReal_one, ENNReal.rpow_one,
        Real.enorm_eq_ofReal hε.le]
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)) * eLpNorm g 1 volume)
      atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat) (Or.inr hgi)
    simpa using this
  exact le_antisymm (ge_of_tendsto' ht fun n => key _ Nat.one_div_pos_of_nat) bot_le

/-- **Subgoal** (Lemma B.1, assembly; same statement as `lemma_B_1`): `E := {g_2 ⋆ |h| = ∞}` is
`(2,1)`-null, hence `(1,2)`-null [AM71], hence polar [Fuk93]; off `E` the integral bound is
finite. -/
theorem proof (T : ℝ) {h : Rd d → ℝ} (hh : Integrable h) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x₀ ∉ E,
      ∫⁻ x, ‖h x‖ₑ * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) < ⊤ := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨univ, isBrownianPolar_of_nonpos hT _, fun x₀ hx => absurd (mem_univ x₀) hx⟩
  set E := {x | BesselSpace.nonnegPotential d 2 (fun y => |h y|) x = ⊤} with hE
  refine ⟨E, (IsBrownianPolar.iff_isNull hT E).2 (isNull_potential_eq_top hh).one_two_of_two_one,
    fun x₀ hx₀ => ?_⟩
  rcases le_or_gt d 1 with hd | hd
  · exact lintegral_lt_top_of_le_one hd hh x₀
  obtain ⟨C, hC⟩ := lintegral_le_norm_add_potential (d := d) hd
  refine (hC h x₀).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top hh.2
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.2 hx₀)


end lemma_B_1

end WeakPathwiseIto
