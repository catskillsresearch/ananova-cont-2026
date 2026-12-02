/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Sobolev.MemWLoc
public import WeakPathwiseIto.Sobolev.MemW
public import WeakPathwiseIto.Sobolev.MemW2Plus
public import WeakPathwiseIto.Sobolev.IsWeakGradient
public import WeakPathwiseIto.Sobolev.Theorem21First
public import WeakPathwiseIto.Occupation.PathwiseSobolevSpace
public import WeakPathwiseIto.Sobolev.WeakDerivativeBasic
public import WeakPathwiseIto.Sobolev.IsWeakHessian

/-! # Remark 5.4, no automatic implication: subgoal decomposition

Paper (Remark 5.4): "This assumption does not automatically imply `F ∈ W^{1,2}_loc(ℝ^d)` for
every `p > 1` and every dimension `d`."

Counterexample (the paper gives none; this is the standard one): `d = 10`, `p = 3/2`, `s = 1/2`,
`F(x) = χ(x) |x|^{-4}` with `χ` a smooth bump, `χ = 1` on `B_1`, `χ = 0` off `B_2`. Near `0`:
`|∇F| ~ |x|^{-5}` (`∫_{B_1} |x|^{-10} = ∞`, so `∇F ∉ L²_loc`), `|∇²F| ≲ |x|^{-6}` (`L¹` and
`L^{3/2}`: `9 < 10`), `|∇³F| ≲ |x|^{-7}`, and the Gagliardo seminorm of `∇²F` with
`sp + d = 10.75` is finite because `p(6 + s) = 9.75 < 10`.

All subgoals are proved (no `sorry`, no axioms beyond the standard three). -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace remark_5_4

namespace not_implied

/-- **Subgoal** (Remark 5.4 not implied, N0.1: the cutoff `χ`, `χ = 1` on `B_1`, `χ = 0` off
`B_2`). -/
def bump : ContDiffBump (0 : Rd 10) := ⟨1, 2, one_pos, one_lt_two⟩

/-- **Subgoal** (Remark 5.4 not implied, N0.2: the counterexample `F(x) = χ(x) |x|^{-4}` on
`ℝ^{10}`). -/
def counterexample (x : Rd 10) : ℝ := bump x * ‖x‖ ^ (-4 : ℝ)

/-! ### N1. Radial integrals -/

/-- **Subgoal** (Remark 5.4 not implied, N1.1: the exponents: `p(6 + s) < d`, `p · 6 < d`,
`2 · 5 ≥ d` for `d = 10`, `p = 3/2`, `s = 1/2`). -/
theorem exponents : (3 / 2 : ℝ) * (6 + 1 / 2) < 10 ∧ (3 / 2 : ℝ) * 6 < 10 ∧
    (10 : ℝ) ≤ 2 * 5 ∧ (1 : ℝ) < 3 / 2 := by
  norm_num

/-- **Subgoal** (Remark 5.4 not implied, N1.2: `|x|^{-a}` is integrable on balls for `a < d`). -/
theorem integrableOn_ball_rpow {d : ℕ} {a : ℝ} (ha : a < d) (r : ℝ) :
    IntegrableOn (fun x : Rd d => ‖x‖ ^ (-a)) (Metric.ball 0 r) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have hc : (fun x : Rd 0 => ‖x‖ ^ (-a)) = fun _ => (0 : ℝ) ^ (-a) := by
      funext x; rw [Subsingleton.elim x 0, norm_zero]
    rw [hc]
    exact integrableOn_const measure_ball_lt_top.ne
  · have hfr : Module.finrank ℝ (Rd d) = d := finrank_euclideanSpace_fin
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (by rw [hfr]; exact hd)
      (by rw [hfr]; exact ha) (Eventually.of_forall fun x => ?_)
      ((measurable_norm.pow_const _).aestronglyMeasurable)
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

/-- **Subgoal** (Remark 5.4 not implied, N1.3: `|x|^{-a}` is not integrable on any ball for
`a ≥ d ≥ 1`). -/
theorem not_integrableOn_ball_rpow {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : (d : ℝ) ≤ a) {r : ℝ}
    (hr : 0 < r) : ¬ IntegrableOn (fun x : Rd d => ‖x‖ ^ (-a)) (Metric.ball 0 r) := by
  have hfr : Module.finrank ℝ (Rd d) = d := finrank_euclideanSpace_fin
  have : Nontrivial (Rd d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfr]; exact hd)
  rw [integrableOn_fun_norm_addHaar (μ := volume) (f := fun y : ℝ => y ^ (-a)), hfr]
  intro hint
  have hint' : IntegrableOn (fun y : ℝ => y ^ ((d : ℝ) - 1 - a)) (Ioo 0 r) := by
    refine hint.congr_fun (fun y hy => ?_) measurableSet_Ioo
    have hy0 : 0 < y := hy.1
    simp only [smul_eq_mul]
    rw [← Real.rpow_natCast y (d - 1), ← Real.rpow_add hy0]
    congr 1
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hr] at hint'
  linarith

/-- **Subgoal** (Remark 5.4 not implied, N1.4: kernel tail
`∫_{|h| ≥ ρ} |h|^{-(d+σ)} dh ≤ C ρ^{-σ}`, `σ > 0`). -/
theorem lintegral_kernel_tail {d : ℕ} (hd : 0 < d) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ≥0, ∀ ρ : ℝ, 0 < ρ →
      ∫⁻ h in {h : Rd d | ρ ≤ ‖h‖}, ‖h‖ₑ ^ (-((d : ℝ) + σ)) ≤ C * ENNReal.ofReal ρ ^ (-σ) := by
  set r : ℝ := (d : ℝ) + σ with hr
  have hr0 : 0 < r := by positivity
  set k : Rd d → ℝ≥0∞ := {y : Rd d | 1 ≤ ‖y‖}.indicator fun y => ‖y‖ₑ ^ (-r) with hkdef
  have hS : ∀ ρ : ℝ, MeasurableSet {h : Rd d | ρ ≤ ‖h‖} := fun ρ =>
    measurableSet_le measurable_const measurable_norm
  -- finiteness of `J = ∫_{|y| ≥ 1} |y|^{-r}`
  have hJ : ∫⁻ y, k y < ∞ := by
    have hfin := finite_integral_one_add_norm (E := Rd d) (μ := volume) (r := r)
      (by rw [finrank_euclideanSpace_fin]; linarith)
    refine lt_of_le_of_lt (lintegral_mono (g := fun y => ENNReal.ofReal (2 ^ r) *
      ENNReal.ofReal ((1 + ‖y‖) ^ (-r))) fun y => ?_) ?_
    swap
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    by_cases hy : 1 ≤ ‖y‖
    · have hy0 : 0 < ‖y‖ := by linarith
      simp only [hkdef, indicator_of_mem (show y ∈ {y : Rd d | 1 ≤ ‖y‖} from hy)]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hy0, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (1 + ‖y‖) ≤ 2 * ‖y‖ := by linarith
      have h2 : (2 * ‖y‖) ^ (-r) ≤ (1 + ‖y‖) ^ (-r) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      rw [Real.mul_rpow (by norm_num) hy0.le] at h2
      have h3 : (2 : ℝ) ^ r * 2 ^ (-r) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; simp
      have h4 : 0 ≤ ‖y‖ ^ (-r) := by positivity
      nlinarith [Real.rpow_pos_of_pos (show (0:ℝ) < 2 by norm_num) r]
    · simp only [hkdef, indicator_of_notMem (show y ∉ {y : Rd d | 1 ≤ ‖y‖} from hy)]
      exact zero_le
  refine ⟨(∫⁻ y, k y).toNNReal, fun ρ hρ => ?_⟩
  rw [ENNReal.coe_toNNReal hJ.ne]
  set g : Rd d → ℝ≥0∞ := {h : Rd d | ρ ≤ ‖h‖}.indicator fun h => ‖h‖ₑ ^ (-r) with hgdef
  have hgm : Measurable g := (measurable_enorm.pow_const _).indicator (hS ρ)
  set G : Rd d → ℝ≥0∞ := fun y => g (ρ • y) with hGdef
  have hGm : Measurable G := hgm.comp (measurable_const_smul ρ)
  have hρ0 : ρ⁻¹ ≠ 0 := inv_ne_zero hρ.ne'
  have hρE0 : ENNReal.ofReal ρ ≠ 0 := by simpa using hρ
  rw [← lintegral_indicator (hS ρ)]
  calc ∫⁻ h, g h = ∫⁻ h, G (ρ⁻¹ • h) := by
        refine lintegral_congr fun h => ?_
        simp only [hGdef, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    _ = ∫⁻ y, G y ∂(Measure.map (ρ⁻¹ • ·) volume) :=
        (lintegral_map hGm (measurable_const_smul _)).symm
    _ = ENNReal.ofReal (|((ρ⁻¹) ^ d)⁻¹|) * ∫⁻ y, G y := by
        rw [Measure.map_addHaar_smul volume hρ0, finrank_euclideanSpace_fin,
          lintegral_smul_measure, smul_eq_mul]
    _ ≤ ENNReal.ofReal (|((ρ⁻¹) ^ d)⁻¹|) * ∫⁻ y, ENNReal.ofReal ρ ^ (-r) * k y := by
        gcongr with y
        by_cases hy : 1 ≤ ‖y‖
        · have hy0 : ‖y‖ₑ ≠ 0 := by
            rw [ne_eq, enorm_eq_zero, ← norm_eq_zero]; linarith
          have hmem : ρ • y ∈ {h : Rd d | ρ ≤ ‖h‖} := by
            show ρ ≤ ‖ρ • y‖
            rw [norm_smul, Real.norm_of_nonneg hρ.le]; nlinarith
          simp only [hGdef, hgdef, hkdef, indicator_of_mem hmem,
            indicator_of_mem (show y ∈ {y : Rd d | 1 ≤ ‖y‖} from hy)]
          rw [enorm_smul, Real.enorm_eq_ofReal hρ.le, ENNReal.mul_rpow_of_ne_zero hρE0 hy0]
        · have hmem : ρ • y ∉ {h : Rd d | ρ ≤ ‖h‖} := by
            show ¬ ρ ≤ ‖ρ • y‖
            rw [norm_smul, Real.norm_of_nonneg hρ.le]; push Not at hy ⊢; nlinarith
          simp only [hGdef, hgdef, indicator_of_notMem hmem]
          exact zero_le
    _ = ENNReal.ofReal ρ ^ (-σ) * ∫⁻ y, k y := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero hρE0 ENNReal.ofReal_ne_top),
          ← mul_assoc]
        · congr 1
          rw [abs_of_pos (by positivity), inv_pow, inv_inv, ENNReal.ofReal_pow hρ.le,
            ← ENNReal.rpow_natCast, ← ENNReal.rpow_add _ _ hρE0 ENNReal.ofReal_ne_top]
          congr 1; rw [hr]; ring
    _ = (∫⁻ y, k y) * ENNReal.ofReal ρ ^ (-σ) := mul_comm _ _

/-- **Subgoal** (Remark 5.4 not implied, N1.5: kernel near the diagonal
`∫_{|h| < ρ} |h|^{β - d} dh ≤ C ρ^β`, `β > 0`). -/
theorem lintegral_kernel_near {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ≥0, ∀ ρ : ℝ, 0 < ρ →
      ∫⁻ h in Metric.ball (0 : Rd d) ρ, ‖h‖ₑ ^ (β - d) ≤ C * ENNReal.ofReal ρ ^ β := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdim : Module.finrank ℝ (Rd d) = d := finrank_euclideanSpace_fin
  set V := (volume : Measure (Rd d)).real (Metric.ball 0 1)
  refine ⟨(d * V / β).toNNReal, fun ρ hρ => le_of_eq ?_⟩
  -- the radial integral
  have hrad : ∫ y in Ioi (0:ℝ), y ^ (d - 1) • (Iio ρ).indicator (fun y => y ^ (β - d)) y =
      ρ ^ β / β := by
    have : ∀ y ∈ Ioi (0:ℝ), y ^ (d - 1) • (Iio ρ).indicator (fun y => y ^ (β - d)) y =
        (Iio ρ).indicator (fun y => y ^ (β - 1)) y := by
      intro y hy
      by_cases hyρ : y ∈ Iio ρ
      · rw [indicator_of_mem hyρ, indicator_of_mem hyρ, smul_eq_mul, ← Real.rpow_natCast,
          ← Real.rpow_add hy]
        rw [Nat.cast_sub hd]; push_cast
        rw [show (d : ℝ) - 1 + (β - d) = β - 1 by ring]
      · simp [indicator_of_notMem hyρ]
    rw [setIntegral_congr_fun measurableSet_Ioi this, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ.le,
      integral_rpow (Or.inl (by linarith))]
    simp [Real.zero_rpow hβ.ne']
  have hint : IntegrableOn (fun h : Rd d => ‖h‖ ^ (β - d)) (Metric.ball 0 ρ) := by
    rw [integrableOn_fun_norm_addHaar (volume : Measure (Rd d)) (f := fun y => y ^ (β - d))]
    refine (((intervalIntegral.integrableOn_Ioo_rpow_iff hρ).2
      (by linarith : -1 < β - 1))).congr_fun
      (fun y hy => ?_) measurableSet_Ioo
    rw [hdim, smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add hy.1]
    rw [Nat.cast_sub hd]; push_cast
    rw [show (d : ℝ) - 1 + (β - d) = β - 1 by ring]
  have hball : ∫ h in Metric.ball (0 : Rd d) ρ, ‖h‖ ^ (β - d) = d * V * (ρ ^ β / β) := by
    have := integral_fun_norm_addHaar (volume : Measure (Rd d))
      ((Iio ρ).indicator (fun y => y ^ (β - d)))
    rw [hdim, hrad] at this
    rw [← integral_indicator measurableSet_ball]
    convert this using 1
    · congr 1; funext h
      by_cases hh : h ∈ Metric.ball (0 : Rd d) ρ
      · rw [indicator_of_mem hh, indicator_of_mem (by simpa using hh)]
      · rw [indicator_of_notMem hh, indicator_of_notMem (by simpa using hh)]
    · simp [V, nsmul_eq_mul, mul_assoc]
  have hae : ∀ᵐ h ∂(volume.restrict (Metric.ball (0 : Rd d) ρ)),
      ‖h‖ₑ ^ (β - d) = ENNReal.ofReal (‖h‖ ^ (β - d)) := by
    have h0 : ∀ᵐ h ∂(volume : Measure (Rd d)), h ∉ ({0} : Set (Rd d)) :=
      (Set.countable_singleton 0).ae_notMem _
    filter_upwards [ae_restrict_of_ae h0] with h hh
    rw [mem_singleton_iff] at hh
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hh)]
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun h => by positivity), hball,
    ENNReal.ofReal_rpow_of_pos hρ]
  have hV : 0 ≤ V := measureReal_nonneg
  change ENNReal.ofReal _ = ENNReal.ofReal _ * ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-! ### N2. Classical derivatives of `|x|^{-b}` away from `0` -/

/-- **Subgoal** (Remark 5.4 not implied, N2.1: `|x|^{-b}` is smooth on `ℝ^d \ {0}`). -/
theorem contDiffAt_rpow_norm {d : ℕ} (b : ℝ) {x : Rd d} (hx : x ≠ 0) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Rd d => ‖y‖ ^ (-b)) x := by
  exact (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.2 hx)

/-- **Subgoal** (Remark 5.4 not implied, N2.2: `∇|x|^{-b} = -b |x|^{-b-2} x`). -/
theorem gradient_rpow_norm {d : ℕ} (b : ℝ) {x : Rd d} (hx : x ≠ 0) :
    gradient (fun y : Rd d => ‖y‖ ^ (-b)) x = (-b * ‖x‖ ^ (-b - 2)) • x := by
  have := @contDiffAt_rpow_norm
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const (p := -b / 2)
    (Or.inl (by positivity))
  have hfun : (fun y : Rd d => (‖y‖ ^ 2) ^ (-b / 2)) = fun y : Rd d => ‖y‖ ^ (-b) := by
    funext y
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg y)]
    congr 1; push_cast; ring
  rw [hfun] at h1
  have hg : HasGradientAt (fun y : Rd d => ‖y‖ ^ (-b)) ((-b * ‖x‖ ^ (-b - 2)) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert h1 using 1
    ext w
    have : (‖x‖ ^ 2) ^ (-b / 2 - 1) = ‖x‖ ^ (-b - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
      innerSL_apply_apply, inner_smul_left, smul_eq_mul, this]
    simp
    ring
  exact hg.gradient

/-- **Subgoal** (Remark 5.4 not implied, N2.3: homogeneity: `|D^k |x|^{-b}| ≤ C_k |x|^{-b-k}`). -/
theorem norm_iteratedFDeriv_rpow_norm_le {d : ℕ} (b : ℝ) (k : ℕ) :
    ∃ C : ℝ, ∀ x : Rd d, x ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun y : Rd d => ‖y‖ ^ (-b)) x‖ ≤ C * ‖x‖ ^ (-b - k) := by
  have := @contDiffAt_rpow_norm
  set f : Rd d → ℝ := fun y => ‖y‖ ^ (-b) with hf
  have hopen : IsOpen ({0}ᶜ : Set (Rd d)) := isOpen_compl_singleton
  have hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f {0}ᶜ := fun x hx =>
    (contDiffAt_rpow_norm b hx).contDiffWithinAt
  have hcont : ContinuousOn (fun y => ‖iteratedFDeriv ℝ k f y‖) {0}ᶜ := by
    have h1 := hsm.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
      hopen.uniqueDiffOn
    refine (h1.congr fun y hy => ?_).norm
    exact (iteratedFDerivWithin_of_isOpen k hopen hy).symm
  have hsph : Metric.sphere (0 : Rd d) 1 ⊆ {0}ᶜ := fun y hy h => by
    rw [mem_singleton_iff] at h; simp [h] at hy
  obtain ⟨C0, hC0⟩ := (isCompact_sphere (0 : Rd d) 1).exists_bound_of_continuousOn (hcont.mono hsph)
  refine ⟨max C0 0, fun x hx => ?_⟩
  set t := ‖x‖ with ht
  have ht0 : 0 < t := norm_pos_iff.2 hx
  let g : Rd d ≃L[ℝ] Rd d :=
    (LinearEquiv.smulOfNeZero ℝ (Rd d) t⁻¹ (inv_ne_zero ht0.ne')).toContinuousLinearEquiv
  have hg : ∀ y, g y = t⁻¹ • y := fun y => rfl
  have hid : f = fun y => t ^ (-b) • (f ∘ g) y := by
    funext y
    simp only [hf, Function.comp, hg, smul_eq_mul, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos ht0]
    rw [Real.mul_rpow (inv_nonneg.2 ht0.le) (norm_nonneg _), Real.inv_rpow ht0.le]
    have : 0 < t ^ (-b) := Real.rpow_pos_of_pos ht0 _
    field_simp
  have hcd : ContDiffAt ℝ k (f ∘ g) x := by
    have hgx : g x ≠ 0 := by rw [hg]; exact smul_ne_zero (inv_ne_zero ht0.ne') hx
    exact ((contDiffAt_rpow_norm b hgx).of_le (by exact_mod_cast le_top)).comp x
      g.contDiff.contDiffAt
  have hcomp : iteratedFDeriv ℝ k (f ∘ g) x =
      (iteratedFDeriv ℝ k f (g x)).compContinuousLinearMap fun _ => (g : Rd d →L[ℝ] Rd d) := by
    have := g.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (g x)) k
    simpa [iteratedFDerivWithin_univ] using this
  have hgx1 : g x ∈ Metric.sphere (0 : Rd d) 1 := by
    simp [hg, norm_smul, ← ht, abs_of_pos ht0, inv_mul_cancel₀ ht0.ne']
  have hgn : ‖(g : Rd d →L[ℝ] Rd d)‖ ≤ t⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 ht0.le) fun y => by
      simp [hg, norm_smul, abs_of_pos ht0]
  have heq : iteratedFDeriv ℝ k f x = t ^ (-b) • iteratedFDeriv ℝ k (f ∘ g) x := by
    conv_lhs => rw [hid]
    exact iteratedFDeriv_const_smul_apply' hcd
  rw [heq, hcomp, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
  have hb1 : ‖iteratedFDeriv ℝ k f (g x)‖ ≤ max C0 0 := by
    have := hC0 _ hgx1; rw [norm_norm] at this; exact this.trans (le_max_left _ _)
  have hprod : ∏ _i : Fin k, ‖(g : Rd d →L[ℝ] Rd d)‖ ≤ t⁻¹ ^ k := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) hgn k
  calc t ^ (-b) * ‖(iteratedFDeriv ℝ k f (g x)).compContinuousLinearMap
        fun _ => (g : Rd d →L[ℝ] Rd d)‖
      ≤ t ^ (-b) * (‖iteratedFDeriv ℝ k f (g x)‖ * ∏ _i : Fin k, ‖(g : Rd d →L[ℝ] Rd d)‖) :=
        mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
          (Real.rpow_nonneg ht0.le _)
    _ ≤ t ^ (-b) * (max C0 0 * t⁻¹ ^ k) := by
        gcongr
    _ = max C0 0 * t ^ (-b - k) := by
        rw [Real.rpow_sub ht0, Real.rpow_natCast, inv_pow]; ring

/-! ### N3. The counterexample away from `0` -/

/-- **Subgoal** (Remark 5.4 not implied, N3.1: `F = |x|^{-4}` on `B_1`). -/
theorem counterexample_eq_of_lt_one {x : Rd 10} (hx : ‖x‖ < 1) :
    counterexample x = ‖x‖ ^ (-4 : ℝ) := by
  unfold remark_5_4.not_implied.counterexample
  rw [remark_5_4.not_implied.bump.one_of_mem_closedBall (by
    simpa [remark_5_4.not_implied.bump] using hx.le), one_mul]

/-- **Subgoal** (Remark 5.4 not implied, N3.2: `F = 0` off `B_2`). -/
theorem counterexample_eq_zero {x : Rd 10} (hx : 2 ≤ ‖x‖) : counterexample x = 0 := by
  unfold remark_5_4.not_implied.counterexample
  rw [remark_5_4.not_implied.bump.zero_of_le_dist
    (by simpa [remark_5_4.not_implied.bump] using hx), zero_mul]

/-- **Subgoal** (Remark 5.4 not implied, N3.3: `F` is smooth on `ℝ^{10} \ {0}`). -/
theorem contDiffOn_counterexample :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) counterexample {0}ᶜ := by
  have := @contDiffAt_rpow_norm
  intro x hx
  exact (bump.contDiff.contDiffAt.mul (contDiffAt_rpow_norm 4 hx)).contDiffWithinAt

/-- **Subgoal** (Remark 5.4 not implied, N3.4: `|D^k F(x)| ≤ C |x|^{-4-k}` for `x ≠ 0`,
`k ≤ 3`). -/
theorem norm_iteratedFDeriv_counterexample_le (k : ℕ) (hk : k ≤ 3) :
    ∃ C : ℝ, ∀ x : Rd 10, x ≠ 0 →
      ‖iteratedFDeriv ℝ k counterexample x‖ ≤ C * ‖x‖ ^ (-4 - (k : ℝ)) := by
  have hbump : ∀ i : ℕ, ∃ M : ℝ, ∀ x : Rd 10,
      ‖iteratedFDeriv ℝ i (fun y : Rd 10 => bump y) x‖ ≤ M := fun i =>
    ((bump.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (bump.hasCompactSupport.iteratedFDeriv i)
  choose M hM using hbump
  choose Cr hCr using fun j : ℕ => norm_iteratedFDeriv_rpow_norm_le (d := 10) 4 j
  set C : ℝ := ∑ i ∈ Finset.range (k + 1),
    (k.choose i : ℝ) * (max (M i) 0 * max (Cr (k - i)) 0 * 8) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨C, fun x hx => ?_⟩
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  by_cases h2 : 2 < ‖x‖
  · have hnot : x ∉ tsupport counterexample := by
      intro hmem
      have h1 : tsupport counterexample ⊆ tsupport (fun y : Rd 10 => bump y) :=
        tsupport_mul_subset_left
      have := h1 hmem
      rw [bump.tsupport_eq] at this
      simp [bump] at this
      linarith
    have : iteratedFDeriv ℝ k counterexample x = 0 := by
      by_contra hne
      exact hnot (support_iteratedFDeriv_subset k hne)
    rw [this, norm_zero]
    positivity
  replace h2 : ‖x‖ ≤ 2 := not_lt.1 h2
  have hs : IsOpen ({0}ᶜ : Set (Rd 10)) := isOpen_compl_singleton
  have hxs : x ∈ ({0}ᶜ : Set (Rd 10)) := hx
  have hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Rd 10 => bump y) {0}ᶜ :=
    bump.contDiff.contDiffOn
  have hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Rd 10 => ‖y‖ ^ (-(4 : ℝ))) {0}ᶜ :=
    fun y hy => (contDiffAt_rpow_norm 4 hy).contDiffWithinAt
  have hL := norm_iteratedFDerivWithin_mul_le hf hg hs.uniqueDiffOn hxs
    (n := k) (by exact_mod_cast le_top)
  have hcx : counterexample = fun y : Rd 10 => bump y * ‖y‖ ^ (-(4 : ℝ)) := rfl
  rw [← hcx, iteratedFDerivWithin_of_isOpen k hs hxs] at hL
  refine hL.trans ?_
  rw [hC, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [iteratedFDerivWithin_of_isOpen i hs hxs, iteratedFDerivWithin_of_isOpen (k - i) hs hxs]
  have b1 := (hM i x).trans (le_max_left _ 0)
  have b2 := (hCr (k - i) x hx).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ 0) (Real.rpow_nonneg hxpos.le _))
  have hpow : ‖x‖ ^ (-4 - ((k - i : ℕ) : ℝ)) ≤ 8 * ‖x‖ ^ (-4 - (k : ℝ)) := by
    rw [Nat.cast_sub hik, show -4 - ((k : ℝ) - i) = (-4 - k) + i by ring,
      Real.rpow_add hxpos, Real.rpow_natCast, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hxpos.le _)
    calc ‖x‖ ^ i ≤ 2 ^ i := pow_le_pow_left₀ hxpos.le h2 i
      _ ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) (hik.trans hk)
      _ = 8 := by norm_num
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y : Rd 10 => bump y) x‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun y : Rd 10 => ‖y‖ ^ (-(4 : ℝ))) x‖
      ≤ (k.choose i : ℝ) * max (M i) 0 * (max (Cr (k - i)) 0 * ‖x‖ ^ (-4 - ((k - i : ℕ) : ℝ))) := by
        gcongr
    _ ≤ (k.choose i : ℝ) * max (M i) 0 * (max (Cr (k - i)) 0 * (8 * ‖x‖ ^ (-4 - (k : ℝ)))) := by
        gcongr
    _ = _ := by ring

/-- **Subgoal** (Remark 5.4 not implied, N3.5: `|∇F(x)| = 4 |x|^{-5}` on `B_1 \ {0}`). -/
theorem norm_gradient_counterexample {x : Rd 10} (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    ‖gradient counterexample x‖ = 4 * ‖x‖ ^ (-5 : ℝ) := by
  have := @counterexample_eq_of_lt_one
  have := @gradient_rpow_norm
  have hev : counterexample =ᶠ[𝓝 x] fun y : Rd 10 => ‖y‖ ^ (-(4 : ℝ)) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    rw [counterexample_eq_of_lt_one hy]
  have hg : gradient counterexample x = gradient (fun y : Rd 10 => ‖y‖ ^ (-(4 : ℝ))) x := by
    simp only [gradient, hev.fderiv_eq]
  rw [hg, gradient_rpow_norm 4 hx0, norm_smul, Real.norm_eq_abs]
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  rw [abs_of_neg (by have := Real.rpow_pos_of_pos hpos (-4 - 2); linarith)]
  rw [show (-5 : ℝ) = (-4 - 2) + 1 by norm_num, Real.rpow_add_one hpos.ne']
  ring

/-! ### N4. Removable singularity: classical derivatives are weak derivatives -/

/-- **Subgoal** (Remark 5.4 not implied, N4.1: shrinking cutoffs `η_ε = 1` on `B_ε`, `= 0` off
`B_{2ε}`, `|∇η_ε| ≤ C/ε`). -/
theorem exists_shrinking_cutoff (d : ℕ) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∃ η : Rd d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η ∧
      (∀ x, ‖x‖ ≤ ε → η x = 1) ∧ (∀ x, 2 * ε ≤ ‖x‖ → η x = 0) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ ∀ x, ‖fderiv ℝ η x‖ ≤ C / ε := by
  let φ : ContDiffBump (0 : Rd d) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := ((φ.contDiff (n := 1)).continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨C, fun ε hε => ⟨fun x => φ (ε⁻¹ • x), ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact φ.contDiff.comp (contDiff_const_smul _)
  · intro x hx
    refine φ.one_of_mem_closedBall ?_
    simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hε, φ]
    rw [inv_mul_le_iff₀ hε, mul_one]; exact hx
  · intro x hx
    refine φ.zero_of_le_dist ?_
    simp only [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε, φ]
    rw [le_inv_mul_iff₀ hε]; linarith
  · intro x; exact ⟨φ.nonneg, φ.le_one⟩
  · intro x
    have hd : HasFDerivAt (fun x : Rd d => φ (ε⁻¹ • x))
        ((fderiv ℝ φ (ε⁻¹ • x)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ (Rd d))) x :=
      ((φ.contDiff (n := 1)).differentiable one_ne_zero (ε⁻¹ • x)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul ε⁻¹)
    rw [hd.fderiv]
    calc ‖(fderiv ℝ φ (ε⁻¹ • x)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ (Rd d))‖
        ≤ ‖fderiv ℝ φ (ε⁻¹ • x)‖ * ‖ε⁻¹ • ContinuousLinearMap.id ℝ (Rd d)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * ε⁻¹ := by
          refine mul_le_mul (hC _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
          exact mul_le_of_le_one_right (inv_nonneg.2 hε.le) ContinuousLinearMap.norm_id_le
      _ = C / ε := by rw [div_eq_mul_inv]

/-- **Subgoal** (Remark 5.4 not implied, N4.2: `∫ ∂_i u = 0` for `u ∈ C¹_c`). -/
theorem integral_fderiv_eq_zero {d : ℕ} {u : Rd d → ℝ} (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) (i : Fin d) : ∫ x, fderiv ℝ u x (Rd.basisVec i) = 0 := by
  have hdu : Integrable fun x => fderiv ℝ u x (Rd.basisVec i) :=
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((huc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Rd d →L[ℝ] ℝ => L (Rd.basisVec i)) (by simp))
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Rd d => (1 : ℝ)) (g := u) (v := Rd.basisVec i)
    (by simp) (by simpa using hdu)
    (by simpa using hu.continuous.integrable_of_hasCompactSupport huc)
    (fun x _ => differentiableAt_const _) (fun x _ => (hu.differentiable one_ne_zero) x)
  simpa using key

/-- **Subgoal** (Remark 5.4 not implied, N4.3a: integration by parts against a `C¹_c` function
`ψ` vanishing on `B_ε`, for `f` that is `C¹` off `0`: `∫ f ∂_i ψ = -∫ ∂_i f ψ`). -/
theorem integral_mul_fderiv_of_vanish {d : ℕ} {f : Rd d → ℝ} (hf : ContDiffOn ℝ 1 f {0}ᶜ)
    (hfl : LocallyIntegrable f) (i : Fin d)
    (hgl : LocallyIntegrable (fun x => fderiv ℝ f x (Rd.basisVec i))) {ψ : Rd d → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {ε : ℝ} (hε : 0 < ε)
    (hψ0 : ∀ x, ‖x‖ < ε → ψ x = 0) :
    ∫ x, f x * fderiv ℝ ψ x (Rd.basisVec i) = -∫ x, fderiv ℝ f x (Rd.basisVec i) * ψ x := by
  set e := Rd.basisVec (d := d) i
  set u : Rd d → ℝ := fun x => ψ x * f x with hu_def
  have hloc : ∀ x, ‖x‖ < ε → (u =ᶠ[𝓝 x] fun _ => 0) ∧ (ψ =ᶠ[𝓝 x] fun _ => 0) := by
    intro x hx
    have hn := (isOpen_lt continuous_norm continuous_const).mem_nhds hx
    refine ⟨?_, ?_⟩ <;> filter_upwards [hn] with y hy <;> simp [u, hψ0 y hy]
  have hcf : ∀ x, ¬ ‖x‖ < ε → ContDiffAt ℝ 1 f x := fun x hx => by
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx (by simpa using hε)
    exact hf.contDiffAt (isOpen_compl_singleton.mem_nhds hx0)
  have hu : ContDiff ℝ 1 u := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : ‖x‖ < ε
    · exact contDiffAt_const.congr_of_eventuallyEq (hloc x hx).1
    · exact hψ.contDiffAt.mul (hcf x hx)
  have huc : HasCompactSupport u := hψc.mul_right
  have hpt : ∀ x, fderiv ℝ u x e = fderiv ℝ ψ x e * f x + ψ x * fderiv ℝ f x e := by
    intro x
    by_cases hx : ‖x‖ < ε
    · rw [(hloc x hx).1.fderiv_eq, (hloc x hx).2.fderiv_eq]
      simp [hψ0 x hx]
    · rw [hu_def, fderiv_fun_mul (hψ.differentiable (by norm_num) x)
        ((hcf x hx).differentiableAt (by norm_num))]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
  have h0 : ∫ x, fderiv ℝ u x e = 0 := integral_fderiv_eq_zero hu huc i
  rw [show (fun x => fderiv ℝ u x e) = fun x =>
    fderiv ℝ ψ x e * f x + ψ x * fderiv ℝ f x e from funext hpt] at h0
  have hc1 : Continuous fun x => fderiv ℝ ψ x e :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hk1 : HasCompactSupport fun x => fderiv ℝ ψ x e :=
    (hψc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Rd d →L[ℝ] ℝ => L e) (by simp)
  have I1 : Integrable fun x => fderiv ℝ ψ x e * f x := by
    simpa [smul_eq_mul] using hfl.integrable_smul_left_of_hasCompactSupport hc1 hk1
  have I2 : Integrable fun x => ψ x * fderiv ℝ f x e := by
    simpa [smul_eq_mul] using hgl.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
  rw [integral_add I1 I2] at h0
  have h1 : ∫ x, f x * fderiv ℝ ψ x e = ∫ x, fderiv ℝ ψ x e * f x := by
    simp_rw [mul_comm (f _)]
  have h2 : ∫ x, fderiv ℝ f x e * ψ x = ∫ x, ψ x * fderiv ℝ f x e := by
    simp_rw [mul_comm (fderiv ℝ f _ e)]
  rw [h1, h2]
  linarith

/-- **Subgoal** (Remark 5.4 not implied, N4.3: removable singularity: if `f` is `C¹` off `0`,
`f` and its classical partials are locally integrable and `|f| ≤ C |x|^{-a}` near `0` with
`a + 1 < d`, the classical partial `∂_i f` is the weak derivative). -/
theorem isWeakDerivative_of_smooth_off_zero {d : ℕ} {f : Rd d → ℝ} {a : ℝ} (ha : a + 1 < d)
    (hf : ContDiffOn ℝ 1 f {0}ᶜ) (hfl : LocallyIntegrable f)
    (hC : ∃ C : ℝ, ∀ x : Rd d, x ≠ 0 → ‖x‖ ≤ 1 → |f x| ≤ C * ‖x‖ ^ (-a)) (i : Fin d)
    (hgl : LocallyIntegrable (fun x => fderiv ℝ f x (Rd.basisVec i))) :
    IsWeakDerivative (Pi.single i 1) f (fun x => fderiv ℝ f x (Rd.basisVec i)) := by
  refine ⟨hfl, hgl, fun φ hφ hφc => ?_⟩
  set e := Rd.basisVec (d := d) i
  have hord : IsWeakDerivative.order (Pi.single i 1 : Fin d → ℕ) = 1 := by
    simp [IsWeakDerivative.order]
  simp only [theorem_2_1_first.testDeriv_single, hord, pow_one, neg_one_mul]
  obtain ⟨Cf, hCf⟩ := hC
  obtain ⟨Cη, hη⟩ := exists_shrinking_cutoff d
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with hε_def
  have hεp : ∀ n, 0 < ε n := fun n => by positivity
  have hε1 : ∀ n, 2 * ε n ≤ 1 := fun n => by
    simp only [hε_def]
    rw [mul_one_div, div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  choose η hηs hη1 hη0 hηb hηd using fun n => hη (ε n) (hεp n)
  -- eventually `2 ε_n < r`
  have hev : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, 2 * ε n < r := fun r hr => by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / r)
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    simp only [hε_def]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hr] at hN
    nlinarith
  have hzero : ∀ n x, 2 * ε n < ‖x‖ → η n =ᶠ[𝓝 x] fun _ => 0 := fun n x hx => by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact hη0 n y hy.le
  have hd0 : Nonempty (Fin d) := ⟨i⟩
  have hae : ∀ᵐ x : Rd d, x ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton]
  have hetop : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have he1 : ‖e‖ = 1 := by simp [e, Rd.basisVec]
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  -- the cut-off test functions `ψ_n = (1 - η_n) φ`
  set ψ : ℕ → Rd d → ℝ := fun n x => (1 - η n x) * φ x with hψ_def
  have hψs : ∀ n, ContDiff ℝ 1 (ψ n) := fun n =>
    ((contDiff_const.sub (hηs n)).mul hφ).of_le hetop
  have hψc : ∀ n, HasCompactSupport (ψ n) := fun n => hφc.mul_left
  have hψ0 : ∀ n x, ‖x‖ < ε n → ψ n x = 0 := fun n x hx => by
    simp [hψ_def, hη1 n x hx.le]
  have hibp := fun n => integral_mul_fderiv_of_vanish hf hfl i hgl (hψs n) (hψc n) (hεp n)
    (hψ0 n)
  have hdψ : ∀ n x, fderiv ℝ (ψ n) x e =
      -(fderiv ℝ (η n) x e * φ x) + (1 - η n x) * fderiv ℝ φ x e := fun n x => by
    have h1 : DifferentiableAt ℝ (fun y => 1 - η n y) x :=
      (differentiableAt_const _).sub (((hηs n).differentiable (by simp)) x)
    rw [hψ_def, fderiv_fun_mul h1 ((hφ.differentiable (by simp)) x), fderiv_const_sub]
    simp only [add_apply, smul_apply, smul_eq_mul, neg_apply]
    ring
  have hcφ : Continuous fun x => fderiv ℝ φ x e :=
    ((hφ.of_le hetop).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hkφ : HasCompactSupport fun x => fderiv ℝ φ x e :=
    (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Rd d →L[ℝ] ℝ => L e) (by simp)
  have hcη : ∀ n, Continuous fun x => fderiv ℝ (η n) x e := fun n =>
    (((hηs n).of_le hetop).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have IA : Integrable fun x => f x * fderiv ℝ φ x e := by
    simpa [smul_eq_mul, mul_comm] using hfl.integrable_smul_left_of_hasCompactSupport hcφ hkφ
  have IB : ∀ n, Integrable fun x => f x * (η n x * fderiv ℝ φ x e) := fun n => by
    simpa [smul_eq_mul, mul_comm] using hfl.integrable_smul_left_of_hasCompactSupport
      ((hηs n).continuous.mul hcφ) hkφ.mul_left
  have IC : ∀ n, Integrable fun x => f x * (φ x * fderiv ℝ (η n) x e) := fun n => by
    simpa [smul_eq_mul, mul_comm] using hfl.integrable_smul_left_of_hasCompactSupport
      (hφ.continuous.mul (hcη n)) hφc.mul_right
  have hsplit : ∀ n, ∫ x, f x * fderiv ℝ φ x e =
      -(∫ x, fderiv ℝ f x e * ψ n x) + (∫ x, f x * (η n x * fderiv ℝ φ x e)) +
        ∫ x, f x * (φ x * fderiv ℝ (η n) x e) := fun n => by
    have h : ∫ x, f x * fderiv ℝ (ψ n) x e = -∫ x, fderiv ℝ f x e * ψ n x := hibp n
    have hfun : (fun x => f x * fderiv ℝ (ψ n) x e) = fun x =>
        f x * fderiv ℝ φ x e - f x * (η n x * fderiv ℝ φ x e) -
          f x * (φ x * fderiv ℝ (η n) x e) := funext fun x => by rw [hdψ]; ring
    have IAB : Integrable fun x => f x * fderiv ℝ φ x e - f x * (η n x * fderiv ℝ φ x e) :=
      IA.sub (IB n)
    rw [hfun, integral_sub IAB (IC n), integral_sub IA (IB n)] at h
    linarith
  have hlim0 : ∀ x : Rd d, x ≠ 0 → ∀ᶠ n in atTop, η n x = 0 ∧ fderiv ℝ (η n) x = 0 :=
    fun x hx => (hev ‖x‖ (norm_pos_iff.2 hx)).mono fun n hn =>
      ⟨(hzero n x hn).eq_of_nhds, by rw [(hzero n x hn).fderiv_eq]; simp⟩
  have hη1' : ∀ n x, ‖1 - η n x‖ ≤ 1 := fun n x => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hηb n x).1, (hηb n x).2]
  have hη2' : ∀ n x, ‖η n x‖ ≤ 1 := fun n x => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hηb n x).1, (hηb n x).2]
  have ID : ∀ n, Integrable fun x => fderiv ℝ f x e * ψ n x := fun n => by
    simpa [smul_eq_mul, mul_comm] using hgl.integrable_smul_left_of_hasCompactSupport
      (hψs n).continuous (hψc n)
  have ID0 : Integrable fun x => fderiv ℝ f x e * φ x := by
    simpa [smul_eq_mul, mul_comm] using hgl.integrable_smul_left_of_hasCompactSupport
      hφ.continuous hφc
  have LD : Tendsto (fun n => ∫ x, fderiv ℝ f x e * ψ n x) atTop
      (𝓝 (∫ x, fderiv ℝ f x e * φ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖fderiv ℝ f x e * φ x‖)
      (fun n => (ID n).aestronglyMeasurable) ID0.norm (fun n => ae_of_all _ fun x => ?_)
      (hae.mono fun x hx => tendsto_const_nhds.congr'
        ((hlim0 x hx).mono fun n hn => by simp [hψ_def, hn.1]))
    simp only [hψ_def, norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hη1' n x))
      (norm_nonneg _)
  have LB : Tendsto (fun n => ∫ x, f x * (η n x * fderiv ℝ φ x e)) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun x => ‖f x * fderiv ℝ φ x e‖)
      (fun n => (IB n).aestronglyMeasurable) IA.norm (fun n => ae_of_all _ fun x => by
        simp only [norm_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hη2' n x))
          (norm_nonneg _))
      (F := fun n x => f x * (η n x * fderiv ℝ φ x e)) (f := fun _ => 0)
      (hae.mono fun x hx => tendsto_const_nhds.congr'
        ((hlim0 x hx).mono fun n hn => by simp [hn.1]))
    simpa using this
  set Cf' := max Cf 0
  set Cη' := max Cη 0
  set M' := max M 0
  have hCf0 : 0 ≤ Cf' := le_max_right _ _
  have hCη0 : 0 ≤ Cη' := le_max_right _ _
  have hM0 : 0 ≤ M' := le_max_right _ _
  set K := Cf' * M' * (2 * Cη')
  have hK0 : 0 ≤ K := by positivity
  have hbint : Integrable fun x : Rd d =>
      K * (Metric.ball (0 : Rd d) 2).indicator (fun x => ‖x‖ ^ (-(a + 1))) x :=
    ((integrableOn_ball_rpow (d := d) (a := a + 1) ha 2).integrable_indicator
      Metric.isOpen_ball.measurableSet).const_mul K
  have LC : Tendsto (fun n => ∫ x, f x * (φ x * fderiv ℝ (η n) x e)) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence
      (fun x : Rd d => K * (Metric.ball (0 : Rd d) 2).indicator (fun x => ‖x‖ ^ (-(a + 1))) x)
      (fun n => (IC n).aestronglyMeasurable) hbint (fun n => hae.mono fun x hx => ?_)
      (F := fun n x => f x * (φ x * fderiv ℝ (η n) x e)) (f := fun _ => 0)
      (hae.mono fun x hx => tendsto_const_nhds.congr'
        ((hlim0 x hx).mono fun n hn => by simp [hn.2]))
    · simpa using this
    have hind0 : 0 ≤ (Metric.ball (0 : Rd d) 2).indicator (fun x => ‖x‖ ^ (-(a + 1))) x :=
      Set.indicator_nonneg (fun _ _ => by positivity) _
    by_cases hxn : 2 * ε n < ‖x‖
    · rw [(hzero n x hxn).fderiv_eq]
      simpa using mul_nonneg hK0 hind0
    push Not at hxn
    have hx1 : ‖x‖ ≤ 1 := hxn.trans (hε1 n)
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hmem : x ∈ Metric.ball (0 : Rd d) 2 := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    rw [Set.indicator_of_mem hmem]
    have hf' : ‖f x‖ ≤ Cf' * ‖x‖ ^ (-a) := by
      rw [Real.norm_eq_abs]
      exact (hCf x hx hx1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hφ' : ‖φ x‖ ≤ M' := (hM x).trans (le_max_left _ _)
    have hη' : ‖fderiv ℝ (η n) x e‖ ≤ Cη' * 2 / ‖x‖ :=
      calc ‖fderiv ℝ (η n) x e‖ ≤ ‖fderiv ℝ (η n) x‖ * ‖e‖ := (fderiv ℝ (η n) x).le_opNorm e
        _ = ‖fderiv ℝ (η n) x‖ := by rw [he1, mul_one]
        _ ≤ Cη / ε n := hηd n x
        _ ≤ Cη' / ε n := div_le_div_of_nonneg_right (le_max_left _ _) (hεp n).le
        _ ≤ Cη' * 2 / ‖x‖ := by
          rw [div_le_div_iff₀ (hεp n) hxpos]
          nlinarith
    calc ‖f x * (φ x * fderiv ℝ (η n) x e)‖
        = ‖f x‖ * (‖φ x‖ * ‖fderiv ℝ (η n) x e‖) := by rw [norm_mul, norm_mul]
      _ ≤ (Cf' * ‖x‖ ^ (-a)) * (M' * (Cη' * 2 / ‖x‖)) :=
          mul_le_mul hf' (mul_le_mul hφ' hη' (norm_nonneg _) hM0)
            (by positivity) (by positivity)
      _ = K * ‖x‖ ^ (-(a + 1)) := by
          rw [neg_add, Real.rpow_add hxpos, Real.rpow_neg_one]
          simp only [K]
          field_simp
  have hT := (LD.neg.add LB).add LC
  have hconst : Tendsto (fun n => -(∫ x, fderiv ℝ f x e * ψ n x) +
      (∫ x, f x * (η n x * fderiv ℝ φ x e)) + ∫ x, f x * (φ x * fderiv ℝ (η n) x e)) atTop
      (𝓝 (∫ x, f x * fderiv ℝ φ x e)) :=
    tendsto_const_nhds.congr fun n => hsplit n
  rw [tendsto_nhds_unique hconst hT]
  ring

/-! ### N5. Integrability: `F ∈ W^{2,1} ∩ W^{2,3/2}` -/

/-- **Subgoal** (Remark 5.4 not implied, N5.0: a function vanishing off `B_2` with
`|g(x)| ≤ C |x|^{-a}` is in `L^p` when `a p < d = 10`). -/
theorem memLp_of_norm_le_rpow {g : Rd 10 → ℝ} (hg : AEStronglyMeasurable g) {C a : ℝ}
    (hb : ∀ x : Rd 10, x ≠ 0 → ‖g x‖ ≤ C * ‖x‖ ^ (-a)) (hz : ∀ x : Rd 10, 2 < ‖x‖ → g x = 0)
    {p : ℝ} (hp : 0 < p) (hap : a * p < 10) : MemLp g (ENNReal.ofReal p) := by
  rw [← integrable_norm_rpow_iff hg (by simpa using hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  have hind : (fun x : Rd 10 => ‖g x‖ ^ p) =
      (Metric.ball (0 : Rd 10) 3).indicator (fun x => ‖g x‖ ^ p) := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : Rd 10) 3
    · simp [hx]
    · have h3 : 2 < ‖x‖ := by
        simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx; linarith
      simp [hx, hz x h3, Real.zero_rpow hp.ne']
  rw [hind, integrable_indicator_iff Metric.isOpen_ball.measurableSet]
  have hint := (integrableOn_ball_rpow (d := 10) (a := a * p) (by exact_mod_cast hap) 3).const_mul
    (max C 0 ^ p)
  refine hint.mono' (hg.norm.aemeasurable.pow_const p).aestronglyMeasurable.restrict ?_
  have hae : ∀ᵐ x : Rd 10 ∂volume, x ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton]
  refine ae_restrict_of_ae (hae.mono fun x hx => ?_)
  have h1 : ‖g x‖ ≤ max C 0 * ‖x‖ ^ (-a) :=
    (hb x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖g x‖ ^ p ≤ (max C 0 * ‖x‖ ^ (-a)) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) h1 hp.le
    _ = max C 0 ^ p * ‖x‖ ^ (-(a * p)) := by
        rw [Real.mul_rpow (le_max_right _ _) (by positivity), ← Real.rpow_mul (norm_nonneg _),
          neg_mul]

/-- **Subgoal** (Remark 5.4 not implied, N5.1: `F ∈ L¹ ∩ L^{3/2}` (`|x|^{-4}`, `|x|^{-6}` near
`0`)). -/
theorem memLp_counterexample :
    MemLp counterexample 1 ∧ MemLp counterexample (ENNReal.ofReal (3 / 2)) := by
  obtain ⟨C, hC⟩ := norm_iteratedFDeriv_counterexample_le 0 (by norm_num)
  have hb : ∀ x : Rd 10, x ≠ 0 → ‖counterexample x‖ ≤ C * ‖x‖ ^ (-(4 : ℝ)) := fun x hx => by
    simpa [norm_iteratedFDeriv_zero] using hC x hx
  have hz : ∀ x : Rd 10, 2 < ‖x‖ → counterexample x = 0 := fun x hx =>
    counterexample_eq_zero hx.le
  have hm : AEStronglyMeasurable counterexample :=
    (bump.contDiff (n := 0)).continuous.measurable.mul
      (measurable_norm.pow_const _) |>.aestronglyMeasurable
  refine ⟨?_, memLp_of_norm_le_rpow hm hb hz (by norm_num) (by norm_num)⟩
  simpa using memLp_of_norm_le_rpow hm hb hz one_pos (by norm_num)

/-- **Subgoal** (Remark 5.4 not implied, N5.2: `∇F ∈ L¹ ∩ L^{3/2}` (`|x|^{-5}`, `|x|^{-7.5}`)). -/
theorem memLp_gradient_counterexample (i : Fin 10) :
    MemLp (fun x => Rd.coord i (gradient counterexample x)) 1 ∧
      MemLp (fun x => Rd.coord i (gradient counterexample x)) (ENNReal.ofReal (3 / 2)) := by
  obtain ⟨C, hC⟩ := norm_iteratedFDeriv_counterexample_le 1 (by norm_num)
  have heq : (fun x => Rd.coord i (gradient counterexample x)) =
      fun x => fderiv ℝ counterexample x (Rd.basisVec i) := by
    funext x
    simp only [Rd.coord, gradient, InnerProductSpace.toDual_symm_apply]
  have hb : ∀ x : Rd 10, x ≠ 0 →
      ‖fderiv ℝ counterexample x (Rd.basisVec i)‖ ≤ C * ‖x‖ ^ (-(5 : ℝ)) := fun x hx => by
    have h := hC x hx
    rw [norm_iteratedFDeriv_one] at h
    have he : ‖Rd.basisVec (d := 10) i‖ = 1 := by simp [Rd.basisVec]
    calc ‖fderiv ℝ counterexample x (Rd.basisVec i)‖
        ≤ ‖fderiv ℝ counterexample x‖ * ‖Rd.basisVec (d := 10) i‖ := (fderiv ℝ _ x).le_opNorm _
      _ ≤ C * ‖x‖ ^ (-(5 : ℝ)) := by
        rw [he, mul_one]; convert h using 3; norm_num
  have hz : ∀ x : Rd 10, 2 < ‖x‖ → fderiv ℝ counterexample x (Rd.basisVec i) = 0 := by
    intro x hx
    have hev : counterexample =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact counterexample_eq_zero (le_of_lt hy)
    rw [hev.fderiv_eq]; simp
  have hm : AEStronglyMeasurable (fun x => fderiv ℝ counterexample x (Rd.basisVec i)) :=
    (measurable_fderiv_apply_const ℝ counterexample _).aestronglyMeasurable
  rw [heq]
  refine ⟨?_, memLp_of_norm_le_rpow hm hb hz (by norm_num) (by norm_num)⟩
  simpa using memLp_of_norm_le_rpow hm hb hz one_pos (by norm_num)

/-- **Subgoal** (Remark 5.4 not implied, N5.3: `∇²F ∈ L¹ ∩ L^{3/2}` (`|x|^{-6}`, `|x|^{-9}`)). -/
theorem memLp_hessian_counterexample (i j : Fin 10) :
    MemLp (fun x => Rd.coord i (fderiv ℝ (gradient counterexample) x (Rd.basisVec j))) 1 ∧
      MemLp (fun x => Rd.coord i (fderiv ℝ (gradient counterexample) x (Rd.basisVec j)))
        (ENNReal.ofReal (3 / 2)) := by
  have hX3 : ∃ C : ℝ, ∀ x : Rd 10,
      (x ≠ 0 → ‖fderiv ℝ (gradient counterexample) x‖ ≤ C * ‖x‖ ^ (-6 : ℝ)) ∧
        (2 < ‖x‖ → fderiv ℝ (gradient counterexample) x = 0) := by
    obtain ⟨C, hC⟩ := norm_iteratedFDeriv_counterexample_le 2 (by norm_num)
    let L : StrongDual ℝ (Rd 10) ≃ₗᵢ[ℝ] Rd 10 := (InnerProductSpace.toDual ℝ (Rd 10)).symm
    have hg : gradient counterexample = L ∘ fderiv ℝ counterexample := rfl
    refine ⟨C, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · have h := hC x hx
      have h2 : ‖iteratedFDeriv ℝ 2 counterexample x‖ = ‖fderiv ℝ (fderiv ℝ counterexample) x‖ := by
        rw [← norm_iteratedFDeriv_one, ← norm_iteratedFDeriv_fderiv]
      rw [h2] at h
      rw [hg, L.comp_fderiv]
      refine (le_of_eq L.toLinearIsometry.norm_toContinuousLinearMap_comp).trans ?_
      convert h using 3; norm_num
    · have hev : gradient counterexample =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
        have hev' : counterexample =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
          exact counterexample_eq_zero (le_of_lt hz)
        simp [hg, hev'.fderiv_eq]
      rw [hev.fderiv_eq]; simp
  obtain ⟨C, hC⟩ := hX3
  have he : ∀ k : Fin 10, ‖Rd.basisVec (d := 10) k‖ = 1 := fun k => by simp [Rd.basisVec]
  have hb : ∀ x : Rd 10, x ≠ 0 →
      ‖Rd.coord i (fderiv ℝ (gradient counterexample) x (Rd.basisVec j))‖ ≤
        C * ‖x‖ ^ (-(6 : ℝ)) := fun x hx => by
    calc ‖Rd.coord i (fderiv ℝ (gradient counterexample) x (Rd.basisVec j))‖
        ≤ ‖fderiv ℝ (gradient counterexample) x (Rd.basisVec j)‖ * ‖Rd.basisVec (d := 10) i‖ :=
          by rw [Rd.coord, Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
      _ ≤ ‖fderiv ℝ (gradient counterexample) x‖ * ‖Rd.basisVec (d := 10) j‖ := by
          rw [he, mul_one]; exact (fderiv ℝ _ x).le_opNorm _
      _ ≤ C * ‖x‖ ^ (-(6 : ℝ)) := by rw [he, mul_one]; exact (hC x).1 hx
  have hz : ∀ x : Rd 10, 2 < ‖x‖ →
      Rd.coord i (fderiv ℝ (gradient counterexample) x (Rd.basisVec j)) = 0 := fun x hx => by
    simp [(hC x).2 hx, Rd.coord]
  have hm : AEStronglyMeasurable
      (fun x => Rd.coord i (fderiv ℝ (gradient counterexample) x (Rd.basisVec j))) :=
    ((continuous_id.inner continuous_const).measurable.comp
      (measurable_fderiv_apply_const ℝ (gradient counterexample) _)).aestronglyMeasurable
  refine ⟨?_, memLp_of_norm_le_rpow hm hb hz (by norm_num) (by norm_num)⟩
  simpa using memLp_of_norm_le_rpow hm hb hz one_pos (by norm_num)

/-- **Subgoal** (Remark 5.4 not implied, N4.4: the classical gradient of `F` is its weak
gradient (N4.3 with `a = 4`)). -/
theorem isWeakGradient_counterexample :
    IsWeakGradient counterexample (gradient counterexample) := by
  have hetop : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  obtain ⟨C, hC⟩ := norm_iteratedFDeriv_counterexample_le 0 (by norm_num)
  have hfl : LocallyIntegrable counterexample :=
    (memLp_one_iff_integrable.1 memLp_counterexample.1).locallyIntegrable
  intro i
  have hcoord : (fun x => Rd.coord i (gradient counterexample x)) =
      fun x => fderiv ℝ counterexample x (Rd.basisVec i) := by
    funext x
    simp only [Rd.coord, gradient, InnerProductSpace.toDual_symm_apply]
  have hgl : LocallyIntegrable fun x => fderiv ℝ counterexample x (Rd.basisVec i) := by
    rw [← hcoord]
    exact (memLp_one_iff_integrable.1 (memLp_gradient_counterexample i).1).locallyIntegrable
  rw [hcoord]
  refine isWeakDerivative_of_smooth_off_zero (a := 4) (by norm_num)
    (contDiffOn_counterexample.of_le hetop) hfl ⟨C, fun x hx _ => ?_⟩ i hgl
  have h := hC x hx
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  simpa using h

/-- **Subgoal** (Remark 5.4 not implied, N4.5: the classical Hessian of `F` is its weak Hessian
(N4.3 applied to `∂_j F` with `a = 5`)). -/
theorem isWeakHessian_counterexample :
    IsWeakHessian counterexample (fun x => fderiv ℝ (gradient counterexample) x) := by
  have hetop : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hfl : LocallyIntegrable counterexample :=
    (memLp_one_iff_integrable.1 memLp_counterexample.1).locallyIntegrable
  have hae : ∀ᵐ x : Rd 10, x ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton]
  let L : StrongDual ℝ (Rd 10) ≃ₗᵢ[ℝ] Rd 10 := (InnerProductSpace.toDual ℝ (Rd 10)).symm
  have hg : gradient counterexample = L ∘ fderiv ℝ counterexample := rfl
  have hcoord : ∀ k : Fin 10, (fun x => Rd.coord k (gradient counterexample x)) =
      fun x => fderiv ℝ counterexample x (Rd.basisVec k) := fun k => by
    funext x
    simp only [Rd.coord, gradient, InnerProductSpace.toDual_symm_apply]
  have hcd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ counterexample) {0}ᶜ :=
    contDiffOn_counterexample.fderiv_of_isOpen isOpen_compl_singleton (by simp)
  intro i j
  set g : Rd 10 → ℝ := fun x => fderiv ℝ counterexample x (Rd.basisVec i) with hg_def
  have hgi : IsWeakDerivative (Pi.single i 1) counterexample g := by
    have := isWeakGradient_counterexample i
    rwa [hcoord] at this
  have hgcd : ContDiffOn ℝ 1 g {0}ᶜ := (hcd.of_le hetop).clm_apply contDiffOn_const
  have hgl : LocallyIntegrable g := by
    rw [hg_def, ← hcoord]
    exact (memLp_one_iff_integrable.1 (memLp_gradient_counterexample i).1).locallyIntegrable
  have hpt : ∀ x : Rd 10, x ≠ 0 →
      Rd.coord i (fderiv ℝ (gradient counterexample) x (Rd.basisVec j)) =
        fderiv ℝ g x (Rd.basisVec j) := fun x hx => by
    have hd : DifferentiableAt ℝ (fderiv ℝ counterexample) x :=
      ((hcd.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le hetop).differentiableAt
        (by simp)
    rw [hg, L.comp_fderiv, hg_def, fderiv_clm_apply hd (differentiableAt_const _)]
    change ⟪(InnerProductSpace.toDual ℝ (Rd 10)).symm _, _⟫ = _
    rw [InnerProductSpace.toDual_symm_apply]
    simp
  have hHl : LocallyIntegrable fun x =>
      Rd.coord i (fderiv ℝ (gradient counterexample) x (Rd.basisVec j)) :=
    (memLp_one_iff_integrable.1 (memLp_hessian_counterexample i j).1).locallyIntegrable
  have hgl2 : LocallyIntegrable fun x => fderiv ℝ g x (Rd.basisVec j) :=
    hHl.congr (hae.mono fun x hx => hpt x hx)
  obtain ⟨C, hC⟩ := norm_iteratedFDeriv_counterexample_le 1 (by norm_num)
  have hgij : IsWeakDerivative (Pi.single j 1) g fun x => fderiv ℝ g x (Rd.basisVec j) := by
    refine isWeakDerivative_of_smooth_off_zero (a := 5) (by norm_num) hgcd hgl
      ⟨C, fun x hx _ => ?_⟩ j hgl2
    have h := hC x hx
    rw [norm_iteratedFDeriv_one] at h
    have he : ‖Rd.basisVec (d := 10) i‖ = 1 := by simp [Rd.basisVec]
    calc |g x| = ‖fderiv ℝ counterexample x (Rd.basisVec i)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ counterexample x‖ * ‖Rd.basisVec (d := 10) i‖ := (fderiv ℝ _ x).le_opNorm _
      _ ≤ C * ‖x‖ ^ (-(5 : ℝ)) := by
        rw [he, mul_one]; convert h using 3; norm_num
  refine ⟨hfl, hHl, fun φ hφ hφc => ?_⟩
  have hord : IsWeakDerivative.order (Pi.single i 1 + Pi.single j 1 : Fin 10 → ℕ) = 2 := by
    simp [IsWeakDerivative.order, Finset.sum_add_distrib]
  simp_rw [PathwiseSobolevSpace.testDeriv_single_add_single hφ i j, hord]
  set χ : Rd 10 → ℝ := fun y => fderiv ℝ φ y (Rd.basisVec j) with hχ
  have hχs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ :=
    (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast le_rfl)).clm_apply contDiff_const
  have hχc : HasCompactSupport χ :=
    (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Rd 10 →L[ℝ] ℝ => L (Rd.basisVec j)) (by simp)
  have h1 := hgi.2.2 χ hχs hχc
  have h2 := hgij.2.2 φ hφ hφc
  have ho1 : IsWeakDerivative.order (Pi.single i 1 : Fin 10 → ℕ) = 1 := by
    simp [IsWeakDerivative.order]
  have ho2 : IsWeakDerivative.order (Pi.single j 1 : Fin 10 → ℕ) = 1 := by
    simp [IsWeakDerivative.order]
  simp only [theorem_2_1_first.testDeriv_single, ho1, ho2] at h1 h2
  rw [h1, h2, integral_congr_ae (hae.mono fun x hx => by
    show fderiv ℝ g x (Rd.basisVec j) * φ x =
      Rd.coord i (fderiv ℝ (gradient counterexample) x (Rd.basisVec j)) * φ x
    rw [hpt x hx])]
  ring

/-- **Subgoal** (Remark 5.4 not implied, N5.4: the multi-indices of order `≤ 2` are `0`, `e_i`,
`e_i + e_j`). -/
theorem multiIndex_cases_two {d : ℕ} (α : Fin d → ℕ) (h : IsWeakDerivative.order α ≤ 2) :
    α = 0 ∨ (∃ i, α = Pi.single i 1) ∨ ∃ i j, α = Pi.single i 1 + Pi.single j 1 := by
  have h1 : ∀ β : Fin d → ℕ, ∑ k, β k ≤ 1 → β = 0 ∨ ∃ i, β = Pi.single i 1 := by
    intro β hβ
    by_cases h0 : β = 0
    · exact Or.inl h0
    · right
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
      refine ⟨i, funext fun j => ?_⟩
      have hle : ∀ j, β j ≤ 1 := fun j =>
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hβ
      by_cases hj : j = i
      · subst hj; simp only [Pi.single_eq_same]; have := hle j; simp at hi; omega
      · simp only [Pi.single_eq_of_ne hj]
        have h2 : β i + β j ≤ ∑ k, β k := by
          rw [← Finset.sum_pair (Ne.symm hj)]
          exact Finset.sum_le_sum_of_subset (by simp)
        simp at hi; omega
  unfold IsWeakDerivative.order at h
  by_cases h0 : α = 0
  · exact Or.inl h0
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  simp only [Pi.zero_apply] at hi
  set β : Fin d → ℕ := α - Pi.single i 1 with hβ
  have hαβ : α = β + Pi.single i 1 := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [hβ]; omega
    · simp [hβ, Pi.single_eq_of_ne hk]
  have hsum : ∑ k, α k = ∑ k, β k + 1 := by
    conv_lhs => rw [hαβ]
    simp [Finset.sum_add_distrib]
  rcases h1 β (by omega) with hb | ⟨j, hj⟩
  · right; left; exact ⟨i, by rw [hαβ, hb, zero_add]⟩
  · right; right; exact ⟨j, i, by rw [hαβ, hj]⟩

/-- **Subgoal** (Remark 5.4 not implied, N5.5a: `F ∈ W^{2,p}` once `F`, `∇F` and `∇²F` are
in `L^p` (the weak derivatives of order `≤ 2` are N4.4 and N4.5)). -/
theorem memW_two_of_memLp {p : ℝ≥0∞} (h0 : MemLp counterexample p)
    (h1 : ∀ i : Fin 10, MemLp (fun x => Rd.coord i (gradient counterexample x)) p)
    (h2 : ∀ i j : Fin 10,
      MemLp (fun x => Rd.coord i (fderiv ℝ (gradient counterexample) x (Rd.basisVec j))) p) :
    MemW 2 p counterexample := by
  have hfl : LocallyIntegrable counterexample :=
    (memLp_one_iff_integrable.1 memLp_counterexample.1).locallyIntegrable
  refine ⟨h0, fun α hα => ?_⟩
  rcases multiIndex_cases_two α hα with rfl | ⟨i, rfl⟩ | ⟨i, j, rfl⟩
  · refine ⟨counterexample, ⟨hfl, hfl, fun φ _ _ => ?_⟩, h0⟩
    simp [IsWeakDerivative.testDeriv_zero, IsWeakDerivative.order]
  · exact ⟨_, isWeakGradient_counterexample i, h1 i⟩
  · exact ⟨_, isWeakHessian_counterexample i j, h2 i j⟩

/-- **Subgoal** (Remark 5.4 not implied, N5.5: `F ∈ W^{2,1}(ℝ^{10})`). -/
theorem memW_two_one_counterexample : MemW 2 1 counterexample := by
  exact memW_two_of_memLp memLp_counterexample.1 (fun i => (memLp_gradient_counterexample i).1)
    fun i j => (memLp_hessian_counterexample i j).1

/-- **Subgoal** (Remark 5.4 not implied, N5.6: `F ∈ W^{2,3/2}(ℝ^{10})`). -/
theorem memW_two_three_halves_counterexample :
    MemW 2 (ENNReal.ofReal (3 / 2)) counterexample := by
  exact memW_two_of_memLp memLp_counterexample.2 (fun i => (memLp_gradient_counterexample i).2)
    fun i j => (memLp_hessian_counterexample i j).2

/-! ### N6. The Gagliardo seminorm of `∇²F` (`s = 1/2`, `p = 3/2`) -/

/-- **Subgoal** (Remark 5.4 not implied, N6.1: `|∇²F(x)| ≤ C |x|^{-6}` and `∇²F = 0` off
`B_2`). -/
theorem norm_hessian_counterexample_le :
    ∃ C : ℝ, ∀ x : Rd 10, (x ≠ 0 → ‖fderiv ℝ (gradient counterexample) x‖ ≤ C * ‖x‖ ^ (-6 : ℝ)) ∧
      (2 < ‖x‖ → fderiv ℝ (gradient counterexample) x = 0) := by
  obtain ⟨C, hC⟩ := norm_iteratedFDeriv_counterexample_le 2 (by norm_num)
  let L : StrongDual ℝ (Rd 10) ≃ₗᵢ[ℝ] Rd 10 := (InnerProductSpace.toDual ℝ (Rd 10)).symm
  have hg : gradient counterexample = L ∘ fderiv ℝ counterexample := rfl
  refine ⟨C, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h := hC x hx
    have h2 : ‖iteratedFDeriv ℝ 2 counterexample x‖ = ‖fderiv ℝ (fderiv ℝ counterexample) x‖ := by
      rw [← norm_iteratedFDeriv_one, ← norm_iteratedFDeriv_fderiv]
    rw [h2] at h
    rw [hg, L.comp_fderiv]
    refine (le_of_eq L.toLinearIsometry.norm_toContinuousLinearMap_comp).trans ?_
    convert h using 3; norm_num
  · have hev : gradient counterexample =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      have hev' : counterexample =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
        exact counterexample_eq_zero (le_of_lt hz)
      simp [hg, hev'.fderiv_eq]
    rw [hev.fderiv_eq]; simp

/-- **Subgoal** (Remark 5.4 not implied, N6.2: near the diagonal, `|y - x| < |x|/2`, the mean
value theorem with `|∇³F| ≲ |z|^{-7}`, `|z| ≥ |x|/2`, gives
`|∇²F(x) - ∇²F(y)| ≤ C |x|^{-7} |x - y|`). -/
theorem norm_hessian_sub_le_near :
    ∃ C : ℝ, ∀ x y : Rd 10, x ≠ 0 → ‖y - x‖ < ‖x‖ / 2 →
      ‖fderiv ℝ (gradient counterexample) x - fderiv ℝ (gradient counterexample) y‖ ≤
        C * ‖x‖ ^ (-7 : ℝ) * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := norm_iteratedFDeriv_counterexample_le 3 (by norm_num)
  let L : StrongDual ℝ (Rd 10) ≃ₗᵢ[ℝ] Rd 10 := (InnerProductSpace.toDual ℝ (Rd 10)).symm
  have hg : gradient counterexample = L ∘ fderiv ℝ counterexample := rfl
  set H := fderiv ℝ (fderiv ℝ counterexample) with hH
  have hG : ∀ z, fderiv ℝ (gradient counterexample) z =
      L.toLinearIsometry.toContinuousLinearMap.comp (H z) := fun z => by
    rw [hg, L.comp_fderiv]; rfl
  refine ⟨max C 0 * 2 ^ 7, fun x y hx hxy => ?_⟩
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hball : ∀ z ∈ Metric.ball x (‖x‖ / 2), ‖x‖ / 2 ≤ ‖z‖ := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have := norm_sub_norm_le x z
    rw [norm_sub_rev] at this
    linarith
  have hz0 : ∀ z ∈ Metric.ball x (‖x‖ / 2), z ≠ 0 := fun z hz h => by
    have := hball z hz
    rw [h, norm_zero] at this
    linarith
  have hdiff : ∀ z ∈ Metric.ball x (‖x‖ / 2),
      DifferentiableAt ℝ (iteratedFDeriv ℝ 2 counterexample) z := fun z hz => by
    have hF : ContDiffAt ℝ 3 counterexample z :=
      (contDiffOn_counterexample.contDiffAt
        (isOpen_compl_singleton.mem_nhds (hz0 z hz))).of_le (WithTop.coe_le_coe.mpr le_top)
    exact hF.differentiableAt_iteratedFDeriv (by norm_num)
  have hbd : ∀ z ∈ Metric.ball x (‖x‖ / 2),
      ‖fderiv ℝ (iteratedFDeriv ℝ 2 counterexample) z‖ ≤ max C 0 * 2 ^ 7 * ‖x‖ ^ (-7 : ℝ) :=
      fun z hz => by
    rw [norm_fderiv_iteratedFDeriv]
    have h := hC z (hz0 z hz)
    have hzp : 0 < ‖z‖ := norm_pos_iff.mpr (hz0 z hz)
    have h7 : ‖z‖ ^ (-7 : ℝ) ≤ 2 ^ 7 * ‖x‖ ^ (-7 : ℝ) := by
      calc ‖z‖ ^ (-7 : ℝ) ≤ (‖x‖ / 2) ^ (-7 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (hball z hz) (by norm_num)
        _ = 2 ^ 7 * ‖x‖ ^ (-7 : ℝ) := by
            rw [div_eq_mul_inv, Real.mul_rpow hpos.le (by norm_num), Real.inv_rpow (by norm_num),
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
            norm_num
            ring
    calc ‖iteratedFDeriv ℝ (2 + 1) counterexample z‖ ≤ C * ‖z‖ ^ (-4 - ((3 : ℕ) : ℝ)) := h
      _ ≤ max C 0 * ‖z‖ ^ (-7 : ℝ) := by
          norm_num
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C 0 * (2 ^ 7 * ‖x‖ ^ (-7 : ℝ)) := mul_le_mul_of_nonneg_left h7 (le_max_right _ _)
      _ = max C 0 * 2 ^ 7 * ‖x‖ ^ (-7 : ℝ) := by ring
  have hmvt := (convex_ball x (‖x‖ / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff hbd
    (Metric.mem_ball_self (by positivity)) (by rwa [Metric.mem_ball, dist_eq_norm])
  rw [norm_sub_rev y x] at hmvt
  have hK : 0 ≤ max C 0 * 2 ^ 7 * ‖x‖ ^ (-7 : ℝ) * ‖x - y‖ := by
    have := le_max_right C 0
    positivity
  calc ‖fderiv ℝ (gradient counterexample) x - fderiv ℝ (gradient counterexample) y‖
      = ‖H x - H y‖ := by
        rw [hG x, hG y, ← ContinuousLinearMap.comp_sub]
        exact L.toLinearIsometry.norm_toContinuousLinearMap_comp
    _ ≤ max C 0 * 2 ^ 7 * ‖x‖ ^ (-7 : ℝ) * ‖x - y‖ := by
      refine ContinuousLinearMap.opNorm_le_bound₂ _ hK fun u v => ?_
      calc ‖(H x - H y) u v‖
          = ‖(iteratedFDeriv ℝ 2 counterexample x - iteratedFDeriv ℝ 2 counterexample y)
              ![u, v]‖ := by
            simp [hH, iteratedFDeriv_two_apply]
        _ ≤ ‖iteratedFDeriv ℝ 2 counterexample x - iteratedFDeriv ℝ 2 counterexample y‖ *
              ∏ i, ‖(![u, v] : Fin 2 → Rd 10) i‖ := ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 2 counterexample x - iteratedFDeriv ℝ 2 counterexample y‖ *
              ‖u‖ * ‖v‖ := by simp [Fin.prod_univ_two, mul_assoc]
        _ ≤ max C 0 * 2 ^ 7 * ‖x‖ ^ (-7 : ℝ) * ‖x - y‖ * ‖u‖ * ‖v‖ := by
          rw [norm_sub_rev (iteratedFDeriv ℝ 2 counterexample x)]
          gcongr

/-- **Subgoal** (Remark 5.4 not implied, N6.3: the near-diagonal part of the Gagliardo integral is
finite (N6.2, N1.5 with `β = p - sp = 3/4`, then `|x|^{-10.5 + 0.75}` integrable, N1.2)). -/
theorem gagliardo_near_lt_top :
    (∫⁻ x, ∫⁻ y in {y : Rd 10 | ‖y - x‖ < ‖x‖ / 2},
      ‖fderiv ℝ (gradient counterexample) x - fderiv ℝ (gradient counterexample) y‖ₑ ^
          (3 / 2 : ℝ) / edist x y ^ ((1 / 2 : ℝ) * (3 / 2) + 10)) < ⊤ := by
  obtain ⟨C1, hC1⟩ := norm_hessian_sub_le_near
  obtain ⟨C, hC⟩ := norm_hessian_counterexample_le
  obtain ⟨Kn, hKn⟩ := lintegral_kernel_near (d := 10) (by norm_num) (β := 3 / 4) (by norm_num)
  set C' : ℝ := max C1 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set K0 : ℝ := C' ^ (3 / 2 : ℝ) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  set M : ℝ := K0 * Kn * (1 / 2 : ℝ) ^ (3 / 4 : ℝ) with hMdef
  have hM0 : 0 ≤ M := by positivity
  set e : ℝ := (1 / 2 : ℝ) * (3 / 2) + 10 with hedef
  -- pointwise bound near the diagonal (N6.2)
  have hpt : ∀ x y : Rd 10, x ≠ 0 → ‖y - x‖ < ‖x‖ / 2 →
      ‖fderiv ℝ (gradient counterexample) x - fderiv ℝ (gradient counterexample) y‖ₑ ^
          (3 / 2 : ℝ) / edist x y ^ e ≤
        ENNReal.ofReal (K0 * ‖x‖ ^ (-(21 / 2 : ℝ))) *
          ‖y - x‖ₑ ^ ((3 / 4 : ℝ) - ((10 : ℕ) : ℝ)) := by
    intro x y hx hxy
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    by_cases hyx : y = x
    · subst hyx
      rw [sub_self, (enorm_eq_zero (E := Rd 10 →L[ℝ] Rd 10)).2 rfl,
        ENNReal.zero_rpow_of_pos (by norm_num), ENNReal.zero_div]
      exact bot_le
    have ht : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hyx))
    have hA := (hC1 x y hx hxy).trans (by gcongr; exact le_max_left _ _ :
      C1 * ‖x‖ ^ (-7 : ℝ) * ‖x - y‖ ≤ C' * ‖x‖ ^ (-7 : ℝ) * ‖x - y‖)
    rw [edist_eq_enorm_sub, enorm_sub_rev y x, ← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ENNReal.ofReal_rpow_of_pos ht, ENNReal.ofReal_rpow_of_pos ht,
      ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos ht _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (Real.rpow_pos_of_pos ht _), mul_assoc, ← Real.rpow_add ht]
    calc ‖fderiv ℝ (gradient counterexample) x - fderiv ℝ (gradient counterexample) y‖ ^
          (3 / 2 : ℝ) ≤ (C' * ‖x‖ ^ (-7 : ℝ) * ‖x - y‖) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) hA (by norm_num)
      _ = K0 * ‖x‖ ^ (-(21 / 2 : ℝ)) * ‖x - y‖ ^ ((3 / 4 : ℝ) - ((10 : ℕ) : ℝ) + e) := by
          rw [Real.mul_rpow (by positivity) ht.le, Real.mul_rpow hC'0 (by positivity),
            ← Real.rpow_mul hx0.le, hedef]
          norm_num
          exact Or.inl (Or.inl rfl)
  -- the inner kernel integral, by translation (N1.5)
  have hin : ∀ x : Rd 10, x ≠ 0 →
      ∫⁻ y in {y : Rd 10 | ‖y - x‖ < ‖x‖ / 2}, ‖y - x‖ₑ ^ ((3 / 4 : ℝ) - ((10 : ℕ) : ℝ)) ≤
        Kn * ENNReal.ofReal (‖x‖ / 2) ^ (3 / 4 : ℝ) := by
    intro x hx
    have hS' : MeasurableSet {y : Rd 10 | ‖y - x‖ < ‖x‖ / 2} :=
      measurableSet_lt (measurable_norm.comp (measurable_id.sub_const x)) measurable_const
    set G : Rd 10 → ℝ≥0∞ := (Metric.ball (0 : Rd 10) (‖x‖ / 2)).indicator
      (fun h => ‖h‖ₑ ^ ((3 / 4 : ℝ) - ((10 : ℕ) : ℝ))) with hGdef
    rw [← lintegral_indicator hS']
    have h1 : (fun y : Rd 10 => {y : Rd 10 | ‖y - x‖ < ‖x‖ / 2}.indicator
        (fun y => ‖y - x‖ₑ ^ ((3 / 4 : ℝ) - ((10 : ℕ) : ℝ))) y) = fun y => G (y - x) := by
      funext y
      by_cases hy : ‖y - x‖ < ‖x‖ / 2
      · rw [indicator_of_mem (show y ∈ {y : Rd 10 | ‖y - x‖ < ‖x‖ / 2} from hy), hGdef,
          indicator_of_mem (by rwa [mem_ball_zero_iff])]
      · rw [indicator_of_notMem (show y ∉ {y : Rd 10 | ‖y - x‖ < ‖x‖ / 2} from hy), hGdef,
          indicator_of_notMem (by rwa [mem_ball_zero_iff])]
    rw [h1, lintegral_sub_right_eq_self G x, hGdef, lintegral_indicator measurableSet_ball]
    exact hKn _ (by have := norm_pos_iff.2 hx; positivity)
  have hint : IntegrableOn (fun z : Rd 10 => M * ‖z‖ ^ (-(39 / 4 : ℝ))) (Metric.ball 0 5) :=
    (integrableOn_ball_rpow (d := 10) (a := 39 / 4) (by norm_num) 5).const_mul M
  refine lt_of_le_of_lt ?_ hint.lintegral_lt_top
  rw [← lintegral_indicator measurableSet_ball]
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.ae_ne volume 0] with x hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hSx : MeasurableSet {y : Rd 10 | ‖y - x‖ < ‖x‖ / 2} :=
    measurableSet_lt (measurable_norm.comp (measurable_id.sub_const x)) measurable_const
  by_cases h4 : 4 < ‖x‖
  · -- both Hessians vanish: `|y| > |x|/2 > 2`
    have hz : ∀ y ∈ {y : Rd 10 | ‖y - x‖ < ‖x‖ / 2},
        ‖fderiv ℝ (gradient counterexample) x - fderiv ℝ (gradient counterexample) y‖ₑ ^
          (3 / 2 : ℝ) / edist x y ^ e = 0 := by
      intro y hy
      have hy' : ‖y - x‖ < ‖x‖ / 2 := hy
      have h2 := norm_sub_norm_le x y
      rw [norm_sub_rev x y] at h2
      rw [(hC x).2 (by linarith), (hC y).2 (by linarith), sub_self,
        (enorm_eq_zero (E := Rd 10 →L[ℝ] Rd 10)).2 rfl,
        ENNReal.zero_rpow_of_pos (by norm_num), ENNReal.zero_div]
    rw [setLIntegral_congr_fun hSx hz, lintegral_zero]
    exact bot_le
  have hx5 : x ∈ Metric.ball (0 : Rd 10) 5 := by
    rw [mem_ball_zero_iff]; linarith
  rw [indicator_of_mem hx5]
  calc (∫⁻ y in {y : Rd 10 | ‖y - x‖ < ‖x‖ / 2},
        ‖fderiv ℝ (gradient counterexample) x - fderiv ℝ (gradient counterexample) y‖ₑ ^
          (3 / 2 : ℝ) / edist x y ^ e)
      ≤ ∫⁻ y in {y : Rd 10 | ‖y - x‖ < ‖x‖ / 2}, ENNReal.ofReal (K0 * ‖x‖ ^ (-(21 / 2 : ℝ))) *
          ‖y - x‖ₑ ^ ((3 / 4 : ℝ) - ((10 : ℕ) : ℝ)) :=
        setLIntegral_mono' hSx fun y hy => hpt x y hx hy
    _ ≤ ENNReal.ofReal (K0 * ‖x‖ ^ (-(21 / 2 : ℝ))) *
          (Kn * ENNReal.ofReal (‖x‖ / 2) ^ (3 / 4 : ℝ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr; exact hin x hx
    _ = ENNReal.ofReal (M * ‖x‖ ^ (-(39 / 4 : ℝ))) := by
        rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hMdef, Real.div_rpow hx0.le (by norm_num), Real.div_rpow zero_le_one (by norm_num),
          Real.one_rpow, show (-(39 / 4 : ℝ)) = -(21 / 2) + 3 / 4 by norm_num, Real.rpow_add hx0]
        norm_num
        ring

/-- **Subgoal** (Remark 5.4 not implied, N6.4a: for `c > 0`,
`∫ |∇²F(z)|^p ∫_{|w - z| ≥ |z|/c} |w - z|^{-(d + sp)} dw dz < ∞`, by N1.4 with `σ = sp = 3/4`,
N6.1 and `|z|^{-9 - 3/4}` integrable on `B_3` (N1.2)). -/
theorem lintegral_hessian_mul_tail_lt_top {c : ℝ} (hc : 0 < c) :
    (∫⁻ z, ‖fderiv ℝ (gradient counterexample) z‖ₑ ^ (3 / 2 : ℝ) *
      ∫⁻ w in {w : Rd 10 | ‖z‖ / c ≤ ‖w - z‖}, ‖w - z‖ₑ ^ (-((1 / 2 : ℝ) * (3 / 2) + 10))) <
        ⊤ := by
  obtain ⟨C, hC⟩ := norm_hessian_counterexample_le
  obtain ⟨K, hK⟩ := lintegral_kernel_tail (d := 10) (by norm_num) (σ := 3 / 4) (by norm_num)
  set C' : ℝ := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set M : ℝ := C' ^ (3 / 2 : ℝ) * K * c ^ (3 / 4 : ℝ) with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hexp : -((1 / 2 : ℝ) * (3 / 2) + 10) = -(((10 : ℕ) : ℝ) + 3 / 4) := by norm_num
  -- the inner kernel integral, by translation
  have hin : ∀ z : Rd 10, z ≠ 0 →
      ∫⁻ w in {w : Rd 10 | ‖z‖ / c ≤ ‖w - z‖}, ‖w - z‖ₑ ^ (-((1 / 2 : ℝ) * (3 / 2) + 10)) ≤
        K * ENNReal.ofReal (‖z‖ / c) ^ (-(3 / 4 : ℝ)) := by
    intro z hz
    have hS : ∀ ρ : ℝ, MeasurableSet {h : Rd 10 | ρ ≤ ‖h‖} := fun ρ =>
      measurableSet_le measurable_const measurable_norm
    have hS' : MeasurableSet {w : Rd 10 | ‖z‖ / c ≤ ‖w - z‖} :=
      measurableSet_le measurable_const (measurable_norm.comp (measurable_id.sub_const z))
    set G : Rd 10 → ℝ≥0∞ := {h : Rd 10 | ‖z‖ / c ≤ ‖h‖}.indicator
      (fun h => ‖h‖ₑ ^ (-(((10 : ℕ) : ℝ) + 3 / 4))) with hGdef
    rw [hexp, ← lintegral_indicator hS']
    have h1 : (fun w : Rd 10 => {w : Rd 10 | ‖z‖ / c ≤ ‖w - z‖}.indicator
        (fun w => ‖w - z‖ₑ ^ (-(((10 : ℕ) : ℝ) + 3 / 4))) w) = fun w => G (w - z) := rfl
    rw [h1, lintegral_sub_right_eq_self G z, hGdef, lintegral_indicator (hS _)]
    exact hK _ (div_pos (norm_pos_iff.2 hz) hc)
  have hint : IntegrableOn (fun z : Rd 10 => M * ‖z‖ ^ (-(39 / 4 : ℝ))) (Metric.ball 0 3) :=
    (integrableOn_ball_rpow (d := 10) (a := 39 / 4) (by norm_num) 3).const_mul M
  refine lt_of_le_of_lt ?_ hint.lintegral_lt_top
  rw [← lintegral_indicator measurableSet_ball]
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.ae_ne volume 0] with z hz
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  by_cases h2 : 2 < ‖z‖
  · have h0 : ‖fderiv ℝ (gradient counterexample) z‖ₑ = 0 := by
      rw [(hC z).2 h2]
      exact (enorm_eq_zero (E := Rd 10 →L[ℝ] Rd 10)).2 rfl
    rw [h0, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]
    exact bot_le
  have hz3 : z ∈ Metric.ball (0 : Rd 10) 3 := by
    rw [mem_ball_zero_iff]; linarith
  rw [indicator_of_mem hz3]
  have hA : ‖fderiv ℝ (gradient counterexample) z‖ ^ (3 / 2 : ℝ) ≤
      C' ^ (3 / 2 : ℝ) * ‖z‖ ^ (-9 : ℝ) := by
    calc ‖fderiv ℝ (gradient counterexample) z‖ ^ (3 / 2 : ℝ) ≤
          (C' * ‖z‖ ^ (-6 : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) ((hC z).1 hz |>.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (by norm_num)
      _ = C' ^ (3 / 2 : ℝ) * ‖z‖ ^ (-9 : ℝ) := by
          rw [Real.mul_rpow hC'0 (by positivity), ← Real.rpow_mul hz0.le]; norm_num
  have hq : (‖z‖ / c) ^ (-(3 / 4 : ℝ)) = ‖z‖ ^ (-(3 / 4 : ℝ)) * c ^ (3 / 4 : ℝ) := by
    rw [Real.div_rpow hz0.le hc.le, Real.rpow_neg hc.le, div_inv_eq_mul]
  calc ‖fderiv ℝ (gradient counterexample) z‖ₑ ^ (3 / 2 : ℝ) *
        ∫⁻ w in {w : Rd 10 | ‖z‖ / c ≤ ‖w - z‖}, ‖w - z‖ₑ ^ (-((1 / 2 : ℝ) * (3 / 2) + 10))
      ≤ ‖fderiv ℝ (gradient counterexample) z‖ₑ ^ (3 / 2 : ℝ) *
          (K * ENNReal.ofReal (‖z‖ / c) ^ (-(3 / 4 : ℝ))) := by
        gcongr; exact hin z hz
    _ = ENNReal.ofReal (‖fderiv ℝ (gradient counterexample) z‖ ^ (3 / 2 : ℝ) * K *
          (‖z‖ / c) ^ (-(3 / 4 : ℝ))) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          ENNReal.ofReal_rpow_of_pos (div_pos hz0 hc), ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ ≤ ENNReal.ofReal (M * ‖z‖ ^ (-(39 / 4 : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖fderiv ℝ (gradient counterexample) z‖ ^ (3 / 2 : ℝ) * K * (‖z‖ / c) ^ (-(3 / 4 : ℝ))
            ≤ C' ^ (3 / 2 : ℝ) * ‖z‖ ^ (-9 : ℝ) * K * (‖z‖ / c) ^ (-(3 / 4 : ℝ)) := by
              gcongr
          _ = M * ‖z‖ ^ (-(39 / 4 : ℝ)) := by
              rw [hq, hMdef, show (-(39 / 4 : ℝ)) = -9 + -(3 / 4) by norm_num,
                Real.rpow_add hz0]
              ring

/-- **Subgoal** (Remark 5.4 not implied, N6.4: the far part `|y - x| ≥ |x|/2` is finite
(`|A - B|^p ≤ 2^p (|A|^p + |B|^p)`, N1.4 with `σ = sp = 3/4`, N6.1, `|x|^{-9 - 0.75}`
integrable)). -/
theorem gagliardo_far_lt_top :
    (∫⁻ x, ∫⁻ y in {y : Rd 10 | ‖x‖ / 2 ≤ ‖y - x‖},
      ‖fderiv ℝ (gradient counterexample) x - fderiv ℝ (gradient counterexample) y‖ₑ ^
          (3 / 2 : ℝ) / edist x y ^ ((1 / 2 : ℝ) * (3 / 2) + 10)) < ⊤ := by
  have hAm : Measurable (fderiv ℝ (gradient counterexample)) := measurable_fderiv ℝ _
  set e : ℝ := (1 / 2 : ℝ) * (3 / 2) + 10 with hedef
  set a : Rd 10 → ℝ≥0∞ := fun z => ‖fderiv ℝ (gradient counterexample) z‖ₑ ^ (3 / 2 : ℝ)
    with hadef
  have ham : Measurable a := hAm.enorm.pow_const _
  set S : Set (Rd 10 × Rd 10) := {q | ‖q.1‖ / 2 ≤ ‖q.2 - q.1‖} with hSdef
  have hSm : MeasurableSet S :=
    measurableSet_le (measurable_fst.norm.div_const _) (measurable_snd.sub measurable_fst).norm
  have hkm : Measurable fun q : Rd 10 × Rd 10 => ‖q.2 - q.1‖ₑ ^ (-e) :=
    (measurable_snd.sub measurable_fst).enorm.pow_const _
  set Φ1 : Rd 10 × Rd 10 → ℝ≥0∞ := S.indicator fun q => a q.1 * ‖q.2 - q.1‖ₑ ^ (-e) with hΦ1
  set Φ2 : Rd 10 × Rd 10 → ℝ≥0∞ := S.indicator fun q => a q.2 * ‖q.2 - q.1‖ₑ ^ (-e) with hΦ2
  have hΦ1m : Measurable Φ1 := ((ham.comp measurable_fst).mul hkm).indicator hSm
  have hΦ2m : Measurable Φ2 := ((ham.comp measurable_snd).mul hkm).indicator hSm
  set k : ℝ≥0∞ := 2 ^ ((3 / 2 : ℝ) - 1) with hkdef
  have hk : k ≠ ⊤ := by simp [hkdef]
  -- pointwise: `|A x - A y|^p ≤ 2^{p-1} (|A x|^p + |A y|^p)`
  have hpt : ∀ x y : Rd 10, {y : Rd 10 | ‖x‖ / 2 ≤ ‖y - x‖}.indicator (fun y =>
      ‖fderiv ℝ (gradient counterexample) x - fderiv ℝ (gradient counterexample) y‖ₑ ^
          (3 / 2 : ℝ) / edist x y ^ e) y ≤ k * (Φ1 (x, y) + Φ2 (x, y)) := by
    intro x y
    by_cases hy : y ∈ {y : Rd 10 | ‖x‖ / 2 ≤ ‖y - x‖}
    · have hq : (x, y) ∈ S := hy
      rw [indicator_of_mem hy, hΦ1, hΦ2, indicator_of_mem hq, indicator_of_mem hq]
      simp only
      rw [edist_eq_enorm_sub, enorm_sub_rev x y, div_eq_mul_inv, ← ENNReal.rpow_neg,
        ← add_mul, ← mul_assoc]
      gcongr
      calc ‖fderiv ℝ (gradient counterexample) x - fderiv ℝ (gradient counterexample) y‖ₑ ^
            (3 / 2 : ℝ)
          ≤ (a x ^ (2 / 3 : ℝ) + a y ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
            gcongr
            simp only [hadef, ← ENNReal.rpow_mul]
            norm_num
            exact enorm_sub_le
        _ ≤ k * ((a x ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) + (a y ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) :=
            ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num)
        _ = k * (a x + a y) := by
            simp only [← ENNReal.rpow_mul]; norm_num
    · rw [indicator_of_notMem hy]; exact bot_le
  -- the two halves
  have hT1 : ∫⁻ x, ∫⁻ y, Φ1 (x, y) < ⊤ := by
    refine lt_of_le_of_lt (le_of_eq ?_) (lintegral_hessian_mul_tail_lt_top (c := 2) two_pos)
    refine lintegral_congr fun x => ?_
    have hSx : MeasurableSet {w : Rd 10 | ‖x‖ / 2 ≤ ‖w - x‖} :=
      measurableSet_le measurable_const (measurable_norm.comp (measurable_id.sub_const x))
    rw [← lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) enorm_ne_top), ← lintegral_indicator hSx]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ {w : Rd 10 | ‖x‖ / 2 ≤ ‖w - x‖}
    · rw [hΦ1, indicator_of_mem (show (x, y) ∈ S from hy), indicator_of_mem hy]
    · rw [hΦ1, indicator_of_notMem (show (x, y) ∉ S from hy), indicator_of_notMem hy]
  have hT2 : ∫⁻ x, ∫⁻ y, Φ2 (x, y) < ⊤ := by
    rw [lintegral_lintegral_swap (f := fun x y => Φ2 (x, y)) (by exact hΦ2m.aemeasurable)]
    refine lt_of_le_of_lt ?_ (lintegral_hessian_mul_tail_lt_top (c := 3) three_pos)
    refine lintegral_mono fun y => ?_
    have hSy : MeasurableSet {w : Rd 10 | ‖y‖ / 3 ≤ ‖w - y‖} :=
      measurableSet_le measurable_const (measurable_norm.comp (measurable_id.sub_const y))
    rw [← lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) enorm_ne_top), ← lintegral_indicator hSy]
    refine lintegral_mono fun x => ?_
    by_cases hx : (x, y) ∈ S
    · have hx' : x ∈ {w : Rd 10 | ‖y‖ / 3 ≤ ‖w - y‖} := by
        have h1 : ‖x‖ / 2 ≤ ‖y - x‖ := hx
        have h2 := norm_sub_le_norm_sub_add_norm_sub y x 0
        simp only [sub_zero] at h2
        show ‖y‖ / 3 ≤ ‖x - y‖
        rw [norm_sub_rev x y]; linarith
      rw [hΦ2, indicator_of_mem hx, indicator_of_mem hx', enorm_sub_rev y x]
    · rw [hΦ2, indicator_of_notMem hx]; exact bot_le
  calc (∫⁻ x, ∫⁻ y in {y : Rd 10 | ‖x‖ / 2 ≤ ‖y - x‖},
        ‖fderiv ℝ (gradient counterexample) x - fderiv ℝ (gradient counterexample) y‖ₑ ^
          (3 / 2 : ℝ) / edist x y ^ e)
      ≤ ∫⁻ x, ∫⁻ y, k * (Φ1 (x, y) + Φ2 (x, y)) := by
        refine lintegral_mono fun x => ?_
        have hSx : MeasurableSet {y : Rd 10 | ‖x‖ / 2 ≤ ‖y - x‖} :=
          measurableSet_le measurable_const (measurable_norm.comp (measurable_id.sub_const x))
        rw [← lintegral_indicator hSx]
        exact lintegral_mono fun y => hpt x y
    _ = k * ((∫⁻ x, ∫⁻ y, Φ1 (x, y)) + ∫⁻ x, ∫⁻ y, Φ2 (x, y)) := by
        rw [← lintegral_add_left (f := fun x => ∫⁻ y, Φ1 (x, y)) hΦ1m.lintegral_prod_right',
          ← lintegral_const_mul' _ _ hk]
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul' _ _ hk,
          lintegral_add_left (f := fun y => Φ1 (x, y)) (hΦ1m.comp measurable_prodMk_left)]
    _ < ⊤ := ENNReal.mul_lt_top hk.lt_top (ENNReal.add_lt_top.2 ⟨hT1, hT2⟩)

/-- **Subgoal** (Remark 5.4 not implied, N6.5: `F ∈ W^{2+1/2, 3/2}(ℝ^{10})`). -/
theorem memW2PlusS_counterexample : MemW2PlusS (1 / 2) (3 / 2) counterexample := by
  refine ⟨memW_two_three_halves_counterexample, _, isWeakHessian_counterexample, ?_⟩
  have hAm : Measurable (fderiv ℝ (gradient counterexample)) := measurable_fderiv ℝ _
  set G : Rd 10 × Rd 10 → ℝ≥0∞ := fun q =>
    ‖fderiv ℝ (gradient counterexample) q.1 - fderiv ℝ (gradient counterexample) q.2‖ₑ ^
      (3 / 2 : ℝ) / edist q.1 q.2 ^ ((1 / 2 : ℝ) * (3 / 2) + ((10 : ℕ) : ℝ)) with hGdef
  have hGm : Measurable G :=
    (((hAm.comp measurable_fst).sub (hAm.comp measurable_snd)).enorm.pow_const _).div
      ((measurable_fst.edist measurable_snd).pow_const _)
  set Sn : Set (Rd 10 × Rd 10) := {q | ‖q.2 - q.1‖ < ‖q.1‖ / 2} with hSn
  have hSnm : MeasurableSet Sn :=
    measurableSet_lt (measurable_snd.sub measurable_fst).norm (measurable_fst.norm.div_const _)
  have hsec : ∀ x : Rd 10, MeasurableSet {y : Rd 10 | ‖y - x‖ < ‖x‖ / 2} := fun x =>
    measurableSet_lt (measurable_norm.comp (measurable_id.sub_const x)) measurable_const
  have hnear : Measurable fun x => ∫⁻ y in {y : Rd 10 | ‖y - x‖ < ‖x‖ / 2}, G (x, y) := by
    have := (hGm.indicator hSnm).lintegral_prod_right' (ν := (volume : Measure (Rd 10)))
    have heq : (fun x => ∫⁻ y in {y : Rd 10 | ‖y - x‖ < ‖x‖ / 2}, G (x, y)) =
        fun x => ∫⁻ y, Sn.indicator G (x, y) := by
      funext x; rw [← lintegral_indicator (hsec x)]; rfl
    rw [heq]; exact this
  have hcompl : ∀ x : Rd 10,
      {y : Rd 10 | ‖y - x‖ < ‖x‖ / 2}ᶜ = {y : Rd 10 | ‖x‖ / 2 ≤ ‖y - x‖} := fun x => by
    ext y; simp
  calc (∫⁻ x, ∫⁻ y, G (x, y))
      = ∫⁻ x, ((∫⁻ y in {y : Rd 10 | ‖y - x‖ < ‖x‖ / 2}, G (x, y)) +
          ∫⁻ y in {y : Rd 10 | ‖x‖ / 2 ≤ ‖y - x‖}, G (x, y)) := by
        refine lintegral_congr fun x => ?_
        rw [← hcompl x, lintegral_add_compl _ (hsec x)]
    _ = (∫⁻ x, ∫⁻ y in {y : Rd 10 | ‖y - x‖ < ‖x‖ / 2}, G (x, y)) +
          ∫⁻ x, ∫⁻ y in {y : Rd 10 | ‖x‖ / 2 ≤ ‖y - x‖}, G (x, y) := lintegral_add_left hnear _
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨by simpa [hGdef] using gagliardo_near_lt_top,
          by simpa [hGdef] using gagliardo_far_lt_top⟩

/-- **Subgoal** (Remark 5.4 not implied, N6.6: `F ∈ W^{2+,3/2}(ℝ^{10})`). -/
theorem memW2Plus_counterexample : MemW2Plus (3 / 2) counterexample := by
  exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, memW2PlusS_counterexample⟩

/-! ### N7. `∇F ∉ L²_loc` -/

/-- **Subgoal** (Remark 5.4 not implied, N7.1: every weak partial derivative of `F` equals the
classical one a.e. (uniqueness of weak derivatives)). -/
theorem ae_eq_of_isWeakDerivative {g : Rd 10 → ℝ} (i : Fin 10)
    (hg : IsWeakDerivative (Pi.single i 1) counterexample g) :
    g =ᵐ[volume] fun x => Rd.coord i (gradient counterexample x) := by
  exact IsWeakDerivative.ae_unique hg (isWeakGradient_counterexample i)

/-- **Subgoal** (Remark 5.4 not implied, N7.2: `∑_i |∂_i F|² = 16 |x|^{-10}` is not integrable on
`B_1` (N3.5, N1.3 with `a = d = 10`)). -/
theorem not_integrableOn_norm_gradient_sq :
    ¬ IntegrableOn (fun x => ‖gradient counterexample x‖ ^ 2) (Metric.ball (0 : Rd 10) 1) := by
  have := @norm_gradient_counterexample
  have := @not_integrableOn_ball_rpow
  intro h
  refine not_integrableOn_ball_rpow (d := 10) (by norm_num) (a := 10) (by norm_num) one_pos ?_
  refine Integrable.congr (h.const_mul (1 / 16)) ?_
  have h0 : ∀ᵐ x : Rd 10 ∂volume, x ≠ 0 := by
    exact compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : Rd 10))
  filter_upwards [ae_restrict_of_ae h0, ae_restrict_mem measurableSet_ball] with x hx hxb
  have hxn : ‖x‖ < 1 := by simpa using hxb
  rw [norm_gradient_counterexample hx hxn, mul_pow, ← Real.rpow_natCast (‖x‖ ^ (-5 : ℝ)),
    ← Real.rpow_mul (norm_nonneg _)]
  norm_num
  ring

/-- **Subgoal** (Remark 5.4 not implied, N7.3: `F ∉ W^{1,2}_loc(ℝ^{10})`). -/
theorem not_memWLoc_counterexample : ¬ MemWLoc 1 2 counterexample := by
  rintro ⟨_, hd⟩
  have hi : ∀ i : Fin 10, IntegrableOn (fun x => (Rd.coord i (gradient counterexample x)) ^ 2)
      (Metric.closedBall (0 : Rd 10) 1) := fun i => by
    obtain ⟨g, hg, hgL⟩ := hd (Pi.single i 1) (by simp [IsWeakDerivative.order])
    have hL := (hgL _ (isCompact_closedBall 0 1)).ae_eq
      (ae_restrict_of_ae (ae_eq_of_isWeakDerivative i hg))
    exact hL.integrable_sq
  have hsum : IntegrableOn (fun x => ∑ i : Fin 10, (Rd.coord i (gradient counterexample x)) ^ 2)
      (Metric.closedBall (0 : Rd 10) 1) := integrable_finsetSum _ fun i _ => hi i
  apply not_integrableOn_norm_gradient_sq
  refine (hsum.mono_set Metric.ball_subset_closedBall).congr_fun (fun x _ => ?_)
    Metric.isOpen_ball.measurableSet
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, Rd.coord, Rd.basisVec, EuclideanSpace.inner_single_right]
  simp

end not_implied

end remark_5_4

end WeakPathwiseIto
