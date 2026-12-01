/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Bessel.BesselCapacity
public import WeakPathwiseIto.Bessel.HittingSteps

/-!
# Second-moment method: finite energy forces hitting

Step P3 of the polar-implies-null chain (`IsBrownianPolar.isNull_of_isBrownianPolar`): if a
compact `K` carries a nonzero finite measure `μ` with `‖g_1 ⋆ μ‖_2 < ∞`, Brownian motion hits `K`
at positive times with positive probability. The paper gives no proof (it cites [Fuk93, p. 25]).

We follow the lower-bound half of the proof of [MP, Thm 8.23] (P. Mörters, Y. Peres, *Brownian
Motion*, draft of May 25 2008, `sources/bmbook.pdf`, pp. 228–230), step by step:
* MP1: the occupation variable `Z_ε = ∫∫ 1{B(t) ∈ B(y,ε)} / h_ε(0,y) dt dν(y)`;
* MP2: its first moment (`E_0 Z_ε = 1`);
* MP3: symmetrization `E Z_ε² = 2 E ∫∫_{s<t}`;
* MP4: the Markov property at the earlier time `s`;
* MP5: a uniform bound of the kernel by the Martin kernel (Prop 8.21) and `ε ↓ 0`, giving
  `lim E Z_ε² ≤ 2 I_M(ν)`;
* MP6: Paley–Zygmund, `P(Z_ε > 0) ≥ (E Z_ε)² / E Z_ε²`;
* MP7: compactness: a path visiting every `ε`-neighbourhood of `A` hits `A`.

Divergence (of route; MP's theorem does not cover our setting): MP's "transient Brownian motion"
is (1) `d ≥ 3`, `T = ∞`, (2) exponential killing, or (3) exit from a bounded domain, and MP
explicitly exclude a fixed horizon; their capacity is the Martin capacity. Our setting is a fixed
horizon `T`, any `d`, and the Bessel capacity `B_{1,2}`. So we keep MP's skeleton and change:
* MP1: normalize by `|B(0,ε)|` instead of `h_ε(0,y)` and integrate over `t ∈ (s, T)`, `s = T/2`,
  so `Z_ε = ∫_s^T f_ε(B_t) dt` with the mollified density `f_ε(z) = μ(B(z,ε)) / |B(0,ε)|`;
* MP2: a uniform lower bound `E_x Z_ε ≥ c > 0` (heat kernel bounded below on `[s,T] × bounded`)
  instead of `= 1`;
* MP4–MP5: instead of the supremum `h*_ε` and Prop 8.21 (harmonic-measure bounds, which MP prove
  only for cases (1), (3)), the exact two-time formula, `p_t ≤ (2πs)^{-d/2}` for `t ≥ s`, the
  truncated Green kernel `∫_0^T p_r ≤ 2e^{T/2} g_2 = 2e^{T/2} g_1 ⋆ g_1` (subordination), and
  `‖g_1 ⋆ f_ε‖_2 ≤ ‖g_1 ⋆ μ‖_2`: a bound uniform in `ε`, so no `ε ↓ 0` limit of moments;
* MP7: times stay in `[s, T]`, so the hitting time is automatically positive.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace brownianHitting

variable {d : ℕ} {T : ℝ}

/-- The mollified density `f_ε(z) = μ(B(z, ε)) / |B(0, ε)|` of a measure `μ` (auxiliary, not a
paper definition). -/
def mollified (ε : ℝ) (μ : Measure (Rd d)) (z : Rd d) : ℝ≥0∞ :=
  μ (Metric.ball z ε) / volume (Metric.ball (0 : Rd d) ε)

/-- The occupation functional `Z_ε(ω) = ∫_s^T f_ε(B_t(ω)) dt` (auxiliary). -/
def occupation (s ε : ℝ) (μ : Measure (Rd d)) (ω : CanonicalWienerSpace d T) : ℝ≥0∞ :=
  ∫⁻ t in Ioo s T, mollified ε μ (CanonicalWienerSpace.B t ω)

/-! ### P3.1: heat-kernel and Green-kernel bounds -/

/-- **Subgoal** (P3.1a; MP2): for `0 < s ≤ t ≤ T` and `‖w‖ ≤ R`,
`p_t(w) ≥ (2πT)^{-d/2} e^{-R²/(2s)}`. Sketch: both factors of `p_t(w)` are monotone in `t`. -/
theorem heatKernel_ge {s t R : ℝ} (hs : 0 < s) (hst : s ≤ t) (htT : t ≤ T) {w : Rd d}
    (hw : ‖w‖ ≤ R) :
    (2 * Real.pi * T) ^ (-(d : ℝ) / 2) * Real.exp (-R ^ 2 / (2 * s)) ≤ heatKernel d t w := by
  have ht : 0 < t := hs.trans_le hst
  unfold heatKernel
  have h1 : (2 * Real.pi * T) ^ (-(d : ℝ) / 2) ≤ (2 * Real.pi * t) ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
      (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have hw2 : ‖w‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw 2
  have h2 : Real.exp (-R ^ 2 / (2 * s)) ≤ Real.exp (-‖w‖ ^ 2 / (2 * t)) := by
    apply Real.exp_le_exp.2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ‖w‖, sq_nonneg R]
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)


/-- **Subgoal** (P3.1b; MP4): for `0 < s ≤ t`, `p_t(w) ≤ (2πs)^{-d/2}`. Sketch: `e^{-|w|²/2t} ≤ 1`
and `(2πt)^{-d/2} ≤ (2πs)^{-d/2}`. -/
theorem heatKernel_le {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (w : Rd d) :
    heatKernel d t w ≤ (2 * Real.pi * s) ^ (-(d : ℝ) / 2) := by
  have ht : 0 < t := hs.trans_le hst
  unfold heatKernel
  have h1 : (2 * Real.pi * t) ^ (-(d : ℝ) / 2) ≤ (2 * Real.pi * s) ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
      (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have h2 : Real.exp (-‖w‖ ^ 2 / (2 * t)) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖w‖])
      (by positivity))
  calc (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (2 * t))
      ≤ (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * 1 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := by rw [mul_one]; exact h1


/-- **Subgoal** (P3.1c; MP5; subordination): off the origin,
`g_2(w) = ∫_0^∞ ½ e^{-r/2} p_r(w) dr`. Sketch: substitute `δ = 2πr` in the defining integral of
`g_2`: `e^{-π|w|²/δ} e^{-δ/4π} δ^{(2-d)/2} / (4π δ) dδ = ½ e^{-r/2} p_r(w) dr`. -/
theorem besselKernel_two_eq_lintegral_heatKernel {w : Rd d} (hw : w ≠ 0) :
    ENNReal.ofReal (besselKernel d 2 w) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2⁻¹ * Real.exp (-r / 2) * heatKernel d r w) := by
  set g : ℝ → ℝ := fun δ => Real.exp (-Real.pi * ‖w‖ ^ 2 / δ) *
    Real.exp (-δ / (4 * Real.pi)) * δ ^ (((2 : ℝ) - d) / 2) / δ with hg
  have hI : IntegrableOn g (Ioi 0) :=
    besselCapacity.integrableOn_besselKernel_slice (d := d) two_pos hw
  have ha : (0 : ℝ) < 2 * Real.pi := by positivity
  -- the substitution `δ = 2πr`
  have hpt : ∀ r ∈ Ioi (0 : ℝ), 2⁻¹ * Real.exp (-r / 2) * heatKernel d r w =
      (4 * Real.pi)⁻¹ * (2 * Real.pi) * g (2 * Real.pi * r) := by
    intro r hr
    have hr : (0 : ℝ) < r := hr
    have hpi := Real.pi_pos
    have hx : (0 : ℝ) < 2 * Real.pi * r := by positivity
    simp only [hg, heatKernel]
    have e1 : -Real.pi * ‖w‖ ^ 2 / (2 * Real.pi * r) = -‖w‖ ^ 2 / (2 * r) := by
      field_simp
    have e2 : -(2 * Real.pi * r) / (4 * Real.pi) = -r / 2 := by field_simp; ring
    have e3 : (2 * Real.pi * r) ^ (((2 : ℝ) - d) / 2) / (2 * Real.pi * r) =
        (2 * Real.pi * r) ^ (-(d : ℝ) / 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hx]; congr 1; ring
    rw [e1, e2, mul_div_assoc, e3]
    field_simp
    norm_num
  have hcongr : EqOn (fun r => 2⁻¹ * Real.exp (-r / 2) * heatKernel d r w)
      (fun r => (4 * Real.pi)⁻¹ * (2 * Real.pi) * g (2 * Real.pi * r)) (Ioi 0) := hpt
  have hI' : IntegrableOn (fun r => 2⁻¹ * Real.exp (-r / 2) * heatKernel d r w) (Ioi 0) := by
    refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioi
    refine Integrable.const_mul ?_ _
    have := (integrableOn_Ioi_comp_mul_left_iff g 0 ha).2 (by rwa [mul_zero])
    exact this
  rw [← ofReal_integral_eq_lintegral_ofReal hI' ?_]
  · congr 1
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_comp_mul_left_Ioi g 0 ha, mul_zero, smul_eq_mul]
    simp only [besselKernel, hg]
    field_simp
    norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr : (0 : ℝ) < r := hr
    unfold heatKernel
    positivity


/-- **Subgoal** (P3.1d; MP5; truncated Green kernel): off the origin,
`∫_0^T p_r(w) dr ≤ 2 e^{T/2} (g_1 ⋆ g_1)(w)`. Sketch: `1 ≤ e^{T/2} e^{-r/2}` on `(0, T)`, P3.1c,
and `g_1 ⋆ g_1 = g_2` off the origin (S0, `besselKernel_conv_eq_of_ne`). -/
theorem lintegral_heatKernel_le_conv {w : Rd d} (hw : w ≠ 0) :
    ∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal (heatKernel d r w) ≤
      ENNReal.ofReal (2 * Real.exp (T / 2)) *
        ∫⁻ v, ENNReal.ofReal (besselKernel d 1 (w - v)) * ENNReal.ofReal (besselKernel d 1 v) := by
  rw [besselCapacity.besselKernel_conv_eq_of_ne hw, besselKernel_two_eq_lintegral_heatKernel hw,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal (heatKernel d r w)
      ≤ ∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal (2 * Real.exp (T / 2)) *
          ENNReal.ofReal (2⁻¹ * Real.exp (-r / 2) * heatKernel d r w) := by
        refine setLIntegral_mono_ae ?_ (Eventually.of_forall fun r hr => ?_)
        · exact (ENNReal.measurable_ofReal.comp (by unfold heatKernel; fun_prop)).const_mul _
            |>.aemeasurable
        · have hr : r ∈ Ioo (0 : ℝ) T := hr
          rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.exp (T / 2))]
          refine ENNReal.ofReal_le_ofReal ?_
          have hp : 0 ≤ heatKernel d r w :=
            mul_nonneg (Real.rpow_nonneg (by have := hr.1; positivity) _) (Real.exp_pos _).le
          have he : 1 ≤ Real.exp (T / 2) * Real.exp (-r / 2) := by
            rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hr.2])
          calc heatKernel d r w = 1 * heatKernel d r w := (one_mul _).symm
            _ ≤ (Real.exp (T / 2) * Real.exp (-r / 2)) * heatKernel d r w :=
                mul_le_mul_of_nonneg_right he hp
            _ = _ := by ring
    _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self


/-- **Subgoal** (P3.1e; MP5; dimension `0`, where P3.1d's diagonal is not null): for `d = 0`,
`∫_0^T p_r(w) dr ≤ 2 e^{T/2} (g_1 ⋆ g_1)(w)`. Sketch: `ℝ^0 = {0}`, so `p_r(0) = 1`, the left side is
`T`; `g_1(0) = ((4π)^{1/2} Γ(1/2))⁻¹ ∫_0^∞ e^{-δ/4π} δ^{-1/2} dδ = 1` (Euler's integral) and
`|ℝ^0| = 1`, so the right side is `2 e^{T/2} ≥ T + 2`. -/
theorem lintegral_heatKernel_le_conv_of_eq_zero (hd : d = 0) (w : Rd d) :
    ∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal (heatKernel d r w) ≤
      ENNReal.ofReal (2 * Real.exp (T / 2)) *
        ∫⁻ v, ENNReal.ofReal (besselKernel d 1 (w - v)) * ENNReal.ofReal (besselKernel d 1 v) := by
  subst hd
  have h0 : ∀ v : Rd 0, v = 0 := fun v => Subsingleton.elim v 0
  -- `g_1(0) = 1` in dimension `0`
  have hg : besselKernel 0 1 (0 : Rd 0) = 1 := by
    have hpi : (0 : ℝ) < 4 * Real.pi := by positivity
    have hI : ∫ δ in Ioi (0 : ℝ), Real.exp (-Real.pi * ‖(0 : Rd 0)‖ ^ 2 / δ) *
        Real.exp (-δ / (4 * Real.pi)) * δ ^ ((1 - ((0 : ℕ) : ℝ)) / 2) / δ =
        ∫ δ in Ioi (0 : ℝ), δ ^ (-(1 / 2) : ℝ) * Real.exp (-(4 * Real.pi)⁻¹ * δ ^ (1 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun δ hδ => ?_
      have hδ : (0 : ℝ) < δ := hδ
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_div, Real.exp_zero, one_mul, Nat.cast_zero, sub_zero, Real.rpow_one]
      rw [show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub_one hδ.ne']
      rw [show -δ / (4 * Real.pi) = -(4 * Real.pi)⁻¹ * δ by field_simp]
      ring
    unfold besselKernel
    rw [hI, integral_rpow_mul_exp_neg_mul_rpow one_pos (by norm_num) (inv_pos.2 hpi)]
    rw [show (-(-(1 / 2 : ℝ) + 1) / 1) = -(1 / 2 : ℝ) by norm_num,
      show ((-(1 / 2 : ℝ) + 1) / 1) = (1 : ℝ) / 2 by norm_num,
      Real.inv_rpow hpi.le, Real.rpow_neg hpi.le, inv_inv]
    have hG : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hP : (4 * Real.pi) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hpi _).ne'
    field_simp
  have hk : ∀ r, heatKernel 0 r w = 1 := by
    intro r; simp [heatKernel, h0 w]
  have hvol : 1 ≤ (volume : Measure (Rd 0)) univ := by
    rw [← (stdOrthonormalBasis ℝ (Rd 0)).volume_parallelepiped]
    exact measure_mono (subset_univ _)
  have hg' : ∀ v : Rd 0, besselKernel 0 1 v = 1 := fun v => by rw [h0 v]; exact hg
  simp_rw [hk, hg', ENNReal.ofReal_one, one_mul, lintegral_const,
    one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo, sub_zero]
  calc ENNReal.ofReal T ≤ ENNReal.ofReal (2 * Real.exp (T / 2)) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith [Real.add_one_le_exp (T / 2)]
    _ ≤ _ := le_mul_of_one_le_right' hvol


/-! ### P3.2: two-time Markov property -/

/-- **Subgoal** (P3.2a; MP4; M4 + M2): for `0 ≤ t < u ≤ T` and `A ∈ 𝓕_t`,
`𝔼_x[g(B_u); A] = 𝔼_x[P_{u-t} g(B_t); A]`. Sketch: `B_u = B_{u-t} ∘ θ_t`; apply the Markov
property (M4) to `F = g ∘ B_{u-t}` and the law of `B_{u-t}` (M2) on the shifted space. -/
theorem setLIntegral_B_eq_heatSemigroup {t u : ℝ} (ht : 0 ≤ t) (htu : t < u) (huT : u ≤ T)
    {A : Set (CanonicalWienerSpace d T)} (hA : MeasurableSet[IsItoIntegral.naturalSigma d T t] A)
    {g : Rd d → ℝ≥0∞} (hg : Measurable g) (x : Rd d) :
    ∫⁻ ω in A, g (CanonicalWienerSpace.B u ω) ∂CanonicalWienerSpace.P (T := T) x =
      ∫⁻ ω in A, heatSemigroup d (u - t) g (CanonicalWienerSpace.B t ω)
        ∂CanonicalWienerSpace.P (T := T) x := by
  have htT : t ≤ T := htu.le.trans huT
  have h1 : u - t ∈ Icc 0 (T - t) := ⟨by linarith, by linarith⟩
  have h2 : u ∈ Icc 0 T := ⟨by linarith, huT⟩
  -- `B_{u-t}` of the path shifted by `t` is `B_u`
  have hBm : Measurable (CanonicalWienerSpace.B (d := d) (T := T - t) (u - t)) := by
    unfold CanonicalWienerSpace.B
    simp only [h1, dite_true]
    exact ContinuousMap.measurable_eval _
  have hshift : ∀ ω : CanonicalWienerSpace d T,
      CanonicalWienerSpace.B (u - t) (shiftPath t ht ω) = CanonicalWienerSpace.B u ω := by
    intro ω
    simp only [CanonicalWienerSpace.B, h1, h2, dite_true, shiftPath, ContinuousMap.coe_mk]
    congr 1
    ext
    simp
  -- Markov property at time `t` with `F = g ∘ B_{u-t}`, then the law of `B_{u-t}`
  have hL : ∫⁻ ω in A, g (CanonicalWienerSpace.B u ω) ∂CanonicalWienerSpace.P (T := T) x =
      ∫⁻ ω in A, (fun ω' => g (CanonicalWienerSpace.B (u - t) ω')) (shiftPath t ht ω)
        ∂CanonicalWienerSpace.P (T := T) x := by
    simp only [hshift]
  rw [hL, markov_property ht htT hA
    (f := fun ω' => g (CanonicalWienerSpace.B (u - t) ω')) (hg.comp hBm) x]
  refine lintegral_congr fun ω => ?_
  exact lintegral_B_eq_heatSemigroup (T := T - t) (sub_pos.2 htu) h1.2 hg _

/-- **Subgoal** (P3.2b; MP4; P3.2a extended from indicators): for `0 ≤ t < u ≤ T`,
`𝔼_x[f(B_t) g(B_u)] = 𝔼_x[f(B_t) P_{u-t} g(B_t)]`. Sketch: `f ∘ B_t` is `𝓕_t`-measurable;
induction on simple functions (`Measurable.ennreal_induction`) from P3.2a, then monotone
convergence. -/
theorem lintegral_B_mul_B_eq {t u : ℝ} (ht : 0 ≤ t) (htu : t < u) (huT : u ≤ T)
    {f g : Rd d → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (x : Rd d) :
    ∫⁻ ω, f (CanonicalWienerSpace.B t ω) * g (CanonicalWienerSpace.B u ω)
        ∂CanonicalWienerSpace.P (T := T) x =
      ∫⁻ ω, f (CanonicalWienerSpace.B t ω) * heatSemigroup d (u - t) g (CanonicalWienerSpace.B t ω)
        ∂CanonicalWienerSpace.P (T := T) x := by
  set P := CanonicalWienerSpace.P (T := T) x
  have htI : t ∈ Icc 0 T := ⟨ht, htu.le.trans huT⟩
  have huI : u ∈ Icc 0 T := ⟨by linarith, huT⟩
  have hpm : Measurable (fun (ω : CanonicalWienerSpace d T)
      (v : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ t}) => ω v) :=
    measurable_pi_iff.2 fun v => ContinuousMap.measurable_eval v.1
  have hm : IsItoIntegral.naturalSigma d T t ≤
      (inferInstance : MeasurableSpace (CanonicalWienerSpace d T)) := hpm.comap_le
  -- `B_t` is `𝓕_t`-measurable; `B_t`, `B_u` are measurable
  have hBt : Measurable[IsItoIntegral.naturalSigma d T t]
      (CanonicalWienerSpace.B (d := d) (T := T) t) := by
    have h : CanonicalWienerSpace.B (d := d) (T := T) t = fun ω =>
        (fun (ω : CanonicalWienerSpace d T) (v : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ t}) => ω v) ω
          ⟨⟨t, htI⟩, le_rfl⟩ := by
      funext ω
      simp [CanonicalWienerSpace.B, htI]
    rw [h]
    exact (measurable_pi_apply (⟨⟨t, htI⟩, le_rfl⟩ : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ t})).comp
      (comap_measurable (fun (ω : CanonicalWienerSpace d T)
        (v : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ t}) => ω v))
  have hBu : Measurable (CanonicalWienerSpace.B (d := d) (T := T) u) := by
    unfold CanonicalWienerSpace.B
    simp only [huI, dite_true]
    exact ContinuousMap.measurable_eval _
  -- the heat semigroup of a measurable function is measurable
  have hPg : Measurable (heatSemigroup d (u - t) g) := by
    have hk : Continuous (heatKernel d (u - t)) := by
      unfold heatKernel; fun_prop
    refine Measurable.lintegral_prod_right' (f := fun p : Rd d × Rd d =>
      ENNReal.ofReal (heatKernel d (u - t) (p.2 - p.1)) * g p.2) ?_
    exact (ENNReal.measurable_ofReal.comp (hk.measurable.comp
      (measurable_snd.sub measurable_fst))).mul (hg.comp measurable_snd)
  have hX : Measurable fun ω => g (CanonicalWienerSpace.B u ω) := hg.comp hBu
  have hY : Measurable fun ω => heatSemigroup d (u - t) g (CanonicalWienerSpace.B t ω) :=
    hPg.comp (hBt.mono hm le_rfl)
  have hF : Measurable[IsItoIntegral.naturalSigma d T t] fun ω =>
      f (CanonicalWienerSpace.B t ω) := hf.comp hBt
  -- the two densities define the same measure on `𝓕_t`
  have heq : (P.withDensity fun ω => g (CanonicalWienerSpace.B u ω)).trim hm =
      (P.withDensity fun ω => heatSemigroup d (u - t) g (CanonicalWienerSpace.B t ω)).trim hm := by
    refine @Measure.ext _ (IsItoIntegral.naturalSigma d T t) _ _ fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA,
      withDensity_apply _ (hm _ hA), withDensity_apply _ (hm _ hA)]
    exact setLIntegral_B_eq_heatSemigroup ht htu huT hA hg x
  have h1 := lintegral_withDensity_eq_lintegral_mul P hX (hF.mono hm le_rfl)
  have h2 := lintegral_withDensity_eq_lintegral_mul P hY (hF.mono hm le_rfl)
  calc ∫⁻ ω, f (CanonicalWienerSpace.B t ω) * g (CanonicalWienerSpace.B u ω) ∂P
      = ∫⁻ ω, f (CanonicalWienerSpace.B t ω)
          ∂(P.withDensity fun ω => g (CanonicalWienerSpace.B u ω)) := by
        rw [h1]; congr 1; funext ω; simp [mul_comm]
    _ = ∫⁻ ω, f (CanonicalWienerSpace.B t ω)
          ∂((P.withDensity fun ω => g (CanonicalWienerSpace.B u ω)).trim hm) :=
        (lintegral_trim hm hF).symm
    _ = ∫⁻ ω, f (CanonicalWienerSpace.B t ω) ∂((P.withDensity fun ω =>
          heatSemigroup d (u - t) g (CanonicalWienerSpace.B t ω)).trim hm) := by rw [heq]
    _ = _ := by
        rw [lintegral_trim hm hF, h2]; congr 1; funext ω; simp [mul_comm]


/-! ### P3.3–P3.4: the two moments of `Z_ε` -/

/-- **Subgoal** (P3.3a; MP2; Tonelli): integrating a function against the mollified density averages
it over `ε`-balls: `∫ φ f_ε = ∫ (|B(0,ε)|⁻¹ ∫_{B(y,ε)} φ) dμ(y)`. Sketch: `μ(B(z,ε)) =
∫ 1_{|z - y| < ε} dμ(y)` and swap the integrals. -/
theorem lintegral_mul_mollified {ε : ℝ} {μ : Measure (Rd d)} [IsFiniteMeasure μ]
    {φ : Rd d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, φ z * mollified ε μ z =
      ∫⁻ y, (volume (Metric.ball (0 : Rd d) ε))⁻¹ * (∫⁻ z in Metric.ball y ε, φ z) ∂μ := by
  set c := (volume (Metric.ball (0 : Rd d) ε))⁻¹
  set G : Rd d → Rd d → ℝ≥0∞ := fun z y => c * (Metric.ball y ε).indicator φ z with hG
  have hS : MeasurableSet {p : Rd d × Rd d | dist p.1 p.2 < ε} :=
    (isOpen_lt continuous_dist continuous_const).measurableSet
  have hGm : Measurable (Function.uncurry G) := by
    have : Function.uncurry G = fun p : Rd d × Rd d =>
        c * {p : Rd d × Rd d | dist p.1 p.2 < ε}.indicator (fun p => φ p.1) p := by
      funext p; simp [hG, indicator, Metric.mem_ball, Function.uncurry]
    rw [this]
    exact ((hφ.comp measurable_fst).indicator hS).const_mul c
  have h1 : ∀ z, φ z * mollified ε μ z = ∫⁻ y, G z y ∂μ := by
    intro z
    have : ∀ y, G z y = c * φ z * (Metric.ball z ε).indicator 1 y := by
      intro y
      simp only [hG, indicator, Metric.mem_ball, dist_comm z y, Pi.one_apply]
      split_ifs <;> simp
    simp_rw [this]
    rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_ball),
      lintegral_indicator_one measurableSet_ball, mollified, div_eq_mul_inv]
    ring
  have h2 : ∀ y, ∫⁻ z, G z y = c * ∫⁻ z in Metric.ball y ε, φ z := by
    intro y
    rw [lintegral_const_mul _ (hφ.indicator measurableSet_ball),
      lintegral_indicator measurableSet_ball]
  simp_rw [h1, ← h2]
  exact lintegral_lintegral_swap hGm.aemeasurable


/-- **Subgoal** (P3.4b0; measurability): `z ↦ f_ε(z) = μ(B(z,ε))/|B(0,ε)|` is measurable
(`μ(B(z,ε)) = ∫ 1_{|y - z| < ε} dμ(y)`, Tonelli measurability). -/
theorem measurable_mollified (ε : ℝ) (μ : Measure (Rd d)) [IsFiniteMeasure μ] :
    Measurable (mollified ε μ) := by
  have hS : MeasurableSet {p : Rd d × Rd d | dist p.2 p.1 < ε} :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have h : (fun z => μ (Metric.ball z ε)) =
      fun z => ∫⁻ y, {p : Rd d × Rd d | dist p.2 p.1 < ε}.indicator 1 (z, y) ∂μ := by
    funext z
    rw [← lintegral_indicator_one measurableSet_ball]
    congr 1
  have hm : Measurable fun z => μ (Metric.ball z ε) := by
    rw [h]; exact (measurable_one.indicator hS).lintegral_prod_right'
  exact hm.div_const _


/-- **Subgoal** (P3.4b1; joint measurability of the coordinate process): `(t, ω) ↦ B_t(ω)` is
measurable (continuous evaluation on `[0,T]` after `projIcc`, and `0` off `[0,T]`). -/
theorem measurable_B_uncurry (hT : 0 ≤ T) :
    Measurable fun p : ℝ × CanonicalWienerSpace d T => CanonicalWienerSpace.B p.1 p.2 := by
  have hev : Continuous fun q : C(Icc (0 : ℝ) T, Rd d) × Icc (0 : ℝ) T => q.1 q.2 :=
    continuous_eval
  have hc : Continuous fun p : ℝ × CanonicalWienerSpace d T => p.2 (projIcc 0 T hT p.1) :=
    hev.comp (continuous_snd.prodMk ((continuous_projIcc (h := hT)).comp continuous_fst))
  have : (fun p : ℝ × CanonicalWienerSpace d T => CanonicalWienerSpace.B p.1 p.2) =
      fun p => if p.1 ∈ Icc 0 T then p.2 (projIcc 0 T hT p.1) else 0 := by
    funext p
    by_cases hp : p.1 ∈ Icc 0 T
    · simp [CanonicalWienerSpace.B, hp, projIcc_of_mem hT hp]
    · simp [CanonicalWienerSpace.B, hp]
  rw [this]
  exact Measurable.ite (measurableSet_Icc.preimage measurable_fst) hc.measurable measurable_const


/-- **Subgoal** (P3.3; MP2; first moment): for `0 < s < T` and `μ` finite, nonzero, carried by the
compact `K`, `𝔼_x Z_ε` is bounded below by a positive constant uniformly in `ε ∈ (0, 1]`.
Sketch: `𝔼_x Z_ε = ∫_s^T P_t f_ε(x) dt` (Tonelli, M2); by P3.3a `P_t f_ε(x)` is a `μ`-average
of ball averages of `p_t(· - x)` over points within `1` of `K`, which P3.1a bounds below by
`c₀ > 0`; so `𝔼_x Z_ε ≥ (T - s) c₀ μ(ℝ^d)`. -/
theorem exists_le_lintegral_occupation {s : ℝ} (hs : 0 < s) (hsT : s < T) {K : Set (Rd d)}
    (hK : IsCompact K) {μ : Measure (Rd d)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) (hμ : μ ≠ 0)
    (x : Rd d) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ ε ∈ Ioc (0 : ℝ) 1,
      c ≤ ∫⁻ ω, occupation s ε μ ω ∂CanonicalWienerSpace.P (T := T) x := by
  have := CanonicalWienerSpace.isProbabilityMeasure_P (d := d) (T := T) x
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall x
  set R := R₀ + 1
  set k₀ : ℝ := (2 * Real.pi * T) ^ (-(d : ℝ) / 2) * Real.exp (-R ^ 2 / (2 * s))
  have hT : 0 < T := hs.trans hsT
  have hk₀ : 0 < k₀ := by positivity
  refine ⟨ENNReal.ofReal (T - s) * (ENNReal.ofReal k₀ * μ univ), ?_, fun ε hε => ?_⟩
  · exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (sub_pos.2 hsT)).ne'
      (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hk₀).ne' (Measure.measure_univ_ne_zero.2 hμ)).ne'
  have hB := measurable_B_uncurry (d := d) hT.le
  have hf : Measurable (mollified ε μ) := measurable_mollified ε μ
  set cε := volume (Metric.ball (0 : Rd d) ε)
  have hc0 : cε ≠ 0 := (Metric.measure_ball_pos volume 0 hε.1).ne'
  have hct : cε ≠ ⊤ := measure_ball_lt_top.ne
  -- pointwise in time: `𝔼_x f_ε(B_t) ≥ k₀ μ(ℝ^d)`
  have hpt : ∀ t ∈ Ioo s T, ENNReal.ofReal k₀ * μ univ ≤
      ∫⁻ ω, mollified ε μ (CanonicalWienerSpace.B t ω) ∂CanonicalWienerSpace.P (T := T) x := by
    intro t ht
    have ht0 : 0 < t := hs.trans ht.1
    have hφ : Measurable fun z : Rd d => ENNReal.ofReal (heatKernel d t (z - x)) :=
      ENNReal.measurable_ofReal.comp (by unfold heatKernel; fun_prop)
    rw [lintegral_B_eq_heatSemigroup ht0 ht.2.le hf x, heatSemigroup,
      lintegral_mul_mollified hφ, ← lintegral_const _ ]
    refine lintegral_mono_ae ?_
    have hKae : ∀ᵐ y ∂μ, y ∈ K := measure_eq_zero_iff_ae_notMem.1 hμK |>.mono fun y hy => by
      simpa using hy
    filter_upwards [hKae] with y hy
    have hle : ∫⁻ _ in Metric.ball y ε, ENNReal.ofReal k₀ ≤
        ∫⁻ z in Metric.ball y ε, ENNReal.ofReal (heatKernel d t (z - x)) := by
      refine setLIntegral_mono hφ fun z hz => ENNReal.ofReal_le_ofReal ?_
      refine heatKernel_ge hs ht.1.le ht.2.le ?_
      have h1 : ‖z - y‖ < ε := by rw [← dist_eq_norm]; exact hz
      have h2 : ‖y - x‖ ≤ R₀ := by rw [← dist_eq_norm]; exact hR₀ hy
      calc ‖z - x‖ = ‖(z - y) + (y - x)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖z - y‖ + ‖y - x‖ := norm_add_le _ _
        _ ≤ R := by simp only [R]; linarith [hε.2]
    rw [setLIntegral_const, Measure.addHaar_ball_center] at hle
    calc ENNReal.ofReal k₀ = cε⁻¹ * (ENNReal.ofReal k₀ * cε) := by
          rw [mul_comm (ENNReal.ofReal k₀), ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl hle
  calc ENNReal.ofReal (T - s) * (ENNReal.ofReal k₀ * μ univ)
      = ∫⁻ _ in Ioo s T, ENNReal.ofReal k₀ * μ univ := by
        rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
    _ ≤ ∫⁻ t in Ioo s T, ∫⁻ ω, mollified ε μ (CanonicalWienerSpace.B t ω)
          ∂CanonicalWienerSpace.P (T := T) x := setLIntegral_mono' measurableSet_Ioo hpt
    _ = ∫⁻ ω, occupation s ε μ ω ∂CanonicalWienerSpace.P (T := T) x := by
        unfold occupation
        rw [lintegral_lintegral_swap]
        exact (hf.comp hB).aemeasurable


/-- **Subgoal** (P3.4a; MP3; symmetrization): `(∫_I F)² = 2 ∫∫_{t < u} F(t) F(u)` for `F ≥ 0` on an
interval `I`. Sketch: Tonelli on `I × I`, split along the diagonal (null), swap on one half. -/
theorem lintegral_sq_eq_two_mul {a b : ℝ} {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ t in Ioo a b, F t) ^ 2 =
      2 * ∫⁻ t in Ioo a b, ∫⁻ u in Ioo t b, F t * F u := by
  -- the square as a double integral over `I × I`
  have h1 : (∫⁻ t in Ioo a b, F t) ^ 2 = ∫⁻ t in Ioo a b, ∫⁻ u in Ioo a b, F t * F u := by
    rw [sq, ← lintegral_mul_const _ hF]
    congr 1; funext t; rw [← lintegral_const_mul _ hF]
  -- off the (null) diagonal, split into `t < u` and `u < t`
  have h2 : ∀ t, ∫⁻ u in Ioo a b, F t * F u =
      (∫⁻ u in Ioo a b, (Ioi t).indicator (fun u => F t * F u) u) +
        ∫⁻ u in Ioo a b, (Iio t).indicator (fun u => F t * F u) u := by
    intro t
    rw [← lintegral_add_left ((hF.const_mul _).indicator measurableSet_Ioi)]
    have hne : ∀ᵐ u ∂(volume.restrict (Ioo a b)), u ≠ t :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    refine lintegral_congr_ae ?_
    filter_upwards [hne] with u hu
    rcases lt_or_gt_of_ne hu with h | h
    · simp [indicator, h, not_lt.2 h.le]
    · simp [indicator, h, not_lt.2 h.le]
  -- the `t < u` half
  have h3 : ∀ t ∈ Ioo a b, ∫⁻ u in Ioo a b, (Ioi t).indicator (fun u => F t * F u) u =
      ∫⁻ u in Ioo t b, F t * F u := by
    intro t ht
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    congr 2
    ext u
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, ht.1.trans h1, h2⟩
  -- the `u < t` half, by Tonelli
  have hmeas : Measurable (Function.uncurry fun t u =>
      (Iio t).indicator (fun u => F t * F u) u) := by
    have : (Function.uncurry fun t u => (Iio t).indicator (fun u => F t * F u) u) =
        {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p => F p.1 * F p.2) := by
      funext p; simp [indicator, Function.uncurry]
    rw [this]
    exact ((hF.comp measurable_fst).mul (hF.comp measurable_snd)).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  have h4 : ∫⁻ t in Ioo a b, ∫⁻ u in Ioo a b, (Iio t).indicator (fun u => F t * F u) u =
      ∫⁻ t in Ioo a b, ∫⁻ u in Ioo t b, F t * F u := by
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have : ∀ t, (Iio t).indicator (fun u => F t * F u) u =
        (Ioi u).indicator (fun t => F u * F t) t := by
      intro t; simp [indicator, mul_comm]
    simp_rw [this]
    exact h3 u hu
  have hAm : Measurable fun t => ∫⁻ u in Ioo a b, (Ioi t).indicator (fun u => F t * F u) u := by
    have hj : Measurable fun p : ℝ × ℝ => (Ioi p.1).indicator (fun u => F p.1 * F u) p.2 := by
      have : (fun p : ℝ × ℝ => (Ioi p.1).indicator (fun u => F p.1 * F u) p.2) =
          {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => F p.1 * F p.2) := by
        funext p; simp [indicator]
      rw [this]
      exact ((hF.comp measurable_fst).mul (hF.comp measurable_snd)).indicator
        (measurableSet_lt measurable_fst measurable_snd)
    exact hj.lintegral_prod_right'
  rw [h1, setLIntegral_congr_fun measurableSet_Ioo (fun t _ => h2 t),
    lintegral_add_left hAm, setLIntegral_congr_fun measurableSet_Ioo h3, h4, two_mul]


/-- **Subgoal** (P3.4b2; MP5; time shift): for `t ≥ 0`,
`∫_t^T p_{u-t}(w) du ≤ ∫_0^T p_r(w) dr` (substitute `r = u - t`, and `T - t ≤ T`). -/
theorem lintegral_Ioo_heatKernel_sub_le {t : ℝ} (ht : 0 ≤ t) (w : Rd d) :
    ∫⁻ u in Ioo t T, ENNReal.ofReal (heatKernel d (u - t) w) ≤
      ∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal (heatKernel d r w) := by
  set g : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (heatKernel d r w)
  have hg : Measurable g :=
    ENNReal.measurable_ofReal.comp (by unfold heatKernel; fun_prop)
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  calc ∫⁻ u, (Ioo t T).indicator (fun u => g (u - t)) u
      ≤ ∫⁻ u, (Ioo (0 : ℝ) T).indicator g (u - t) := by
        refine lintegral_mono fun u => ?_
        by_cases hu : u ∈ Ioo t T
        · have : u - t ∈ Ioo (0 : ℝ) T := ⟨by linarith [hu.1], by linarith [hu.2]⟩
          simp [indicator, hu, this]
        · simp [indicator, hu]
    _ = _ := lintegral_sub_right_eq_self _ t


/-- **Subgoal** (P3.4b3; MP4; P3.2b, M2, P3.1b): for `0 < s ≤ t < u ≤ T`,
`𝔼_x[f(B_t) f(B_u)] ≤ (2πs)^{-d/2} ∫ f(z) ∫ f(z') p_{u-t}(z' - z) dz' dz`. -/
theorem lintegral_f_B_mul_f_B_le {s t u : ℝ} (hs : 0 < s) (hst : s ≤ t) (htu : t < u)
    (huT : u ≤ T) {f : Rd d → ℝ≥0∞} (hf : Measurable f) (x : Rd d) :
    ∫⁻ ω, f (CanonicalWienerSpace.B t ω) * f (CanonicalWienerSpace.B u ω)
        ∂CanonicalWienerSpace.P (T := T) x ≤
      ENNReal.ofReal ((2 * Real.pi * s) ^ (-(d : ℝ) / 2)) *
        ∫⁻ z, f z * ∫⁻ z', f z' * ENNReal.ofReal (heatKernel d (u - t) (z' - z)) := by
  have ht : 0 < t := hs.trans_le hst
  have hPf : Measurable (heatSemigroup d (u - t) f) := by
    have hk : Continuous (heatKernel d (u - t)) := by
      unfold heatKernel; fun_prop
    refine Measurable.lintegral_prod_right' (f := fun p : Rd d × Rd d =>
      ENNReal.ofReal (heatKernel d (u - t) (p.2 - p.1)) * f p.2) ?_
    exact (ENNReal.measurable_ofReal.comp (hk.measurable.comp
      (measurable_snd.sub measurable_fst))).mul (hf.comp measurable_snd)
  rw [lintegral_B_mul_B_eq ht.le htu huT hf hf x,
    lintegral_B_eq_heatSemigroup (g := fun z => f z * heatSemigroup d (u - t) f z) ht
      (htu.le.trans huT) (hf.mul hPf) x, heatSemigroup,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  calc ENNReal.ofReal (heatKernel d t (z - x)) * (f z * heatSemigroup d (u - t) f z)
      ≤ ENNReal.ofReal ((2 * Real.pi * s) ^ (-(d : ℝ) / 2)) *
          (f z * heatSemigroup d (u - t) f z) := by
        gcongr; exact heatKernel_le hs hst _
    _ = _ := by
        congr 2; simp only [heatSemigroup]; exact lintegral_congr fun z' => mul_comm _ _


/-- **Subgoal** (P3.4b4; MP3; P3.4a + Tonelli):
`𝔼_x Z_ε² = 2 ∫_s^T ∫_t^T 𝔼_x[f_ε(B_t) f_ε(B_u)] du dt`. -/
theorem lintegral_occupation_sq_eq {s : ℝ} (hs : 0 < s) (hsT : s < T) {ε : ℝ}
    {μ : Measure (Rd d)} [IsFiniteMeasure μ] (x : Rd d) :
    ∫⁻ ω, occupation s ε μ ω ^ 2 ∂CanonicalWienerSpace.P (T := T) x =
      2 * ∫⁻ t in Ioo s T, ∫⁻ u in Ioo t T, ∫⁻ ω, mollified ε μ (CanonicalWienerSpace.B t ω) *
        mollified ε μ (CanonicalWienerSpace.B u ω) ∂CanonicalWienerSpace.P (T := T) x := by
  have := CanonicalWienerSpace.isProbabilityMeasure_P (d := d) (T := T) x
  set f := mollified ε μ
  have hf : Measurable f := measurable_mollified ε μ
  have hB := measurable_B_uncurry (d := d) (hs.le.trans hsT.le)
  -- the joint integrand on `((ω, t), u)`
  set G : (CanonicalWienerSpace d T × ℝ) × ℝ → ℝ≥0∞ := fun q =>
    if q.1.2 < q.2 ∧ q.2 < T then
      f (CanonicalWienerSpace.B q.1.2 q.1.1) * f (CanonicalWienerSpace.B q.2 q.1.1)
    else 0 with hGdef
  have hG : Measurable G := by
    refine Measurable.ite ((measurableSet_lt (measurable_snd.comp measurable_fst)
      measurable_snd).inter (measurableSet_lt measurable_snd measurable_const)) ?_
      measurable_const
    exact (hf.comp (hB.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_fst)))).mul
      (hf.comp (hB.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))
  have hinner : ∀ (ω : CanonicalWienerSpace d T) (t : ℝ),
      ∫⁻ u in Ioo t T, f (CanonicalWienerSpace.B t ω) * f (CanonicalWienerSpace.B u ω) =
        ∫⁻ u, G ((ω, t), u) := by
    intro ω t
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1; funext u
    simp [hGdef, indicator, mem_Ioo]
  have hHm : Measurable fun p : CanonicalWienerSpace d T × ℝ => ∫⁻ u, G (p, u) :=
    hG.lintegral_prod_right'
  -- pointwise symmetrization (P3.4a)
  have hsq : ∀ ω : CanonicalWienerSpace d T, occupation s ε μ ω ^ 2 =
      2 * ∫⁻ t in Ioo s T, ∫⁻ u in Ioo t T,
        f (CanonicalWienerSpace.B t ω) * f (CanonicalWienerSpace.B u ω) := fun ω =>
    lintegral_sq_eq_two_mul (hf.comp (hB.comp (measurable_id.prodMk measurable_const)))
  simp_rw [hsq, hinner]
  rw [lintegral_const_mul _ ?_]
  · congr 1
    rw [lintegral_lintegral_swap hHm.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    simp_rw [← hinner]
    rw [lintegral_lintegral_swap (μ := CanonicalWienerSpace.P (T := T) x)
      (ν := volume.restrict (Ioo t T)) ?_]
    exact ((hf.comp (hB.comp (measurable_const.prodMk measurable_fst))).mul
      (hf.comp (hB.comp (measurable_snd.prodMk measurable_fst)))).aemeasurable
  · exact hHm.lintegral_prod_right'


/-- **Subgoal** (P3.4b; MP4; Tonelli, P3.2b, P3.1b): the second moment is controlled by the
truncated Green kernel:
`𝔼_x Z_ε² ≤ 2 (T - s) (2πs)^{-d/2} ∫∫ f_ε(z) f_ε(z') ∫_0^T p_r(z' - z) dr dz' dz` (the factor
`T - s` from the outer time integral was missing in the first stub). Sketch: P3.4a, then
`𝔼_x[f(B_t) f(B_u)] = ∫ p_t(z - x) f(z) ∫ p_{u-t}(z' - z) f(z') dz' dz` (P3.2b, M2),
`p_t ≤ (2πs)^{-d/2}` for `t ≥ s` (P3.1b), and `∫_t^T p_{u-t} du ≤ ∫_0^T p_r dr`. -/
theorem lintegral_occupation_sq_le {s : ℝ} (hs : 0 < s) (hsT : s < T) {ε : ℝ}
    {μ : Measure (Rd d)} [IsFiniteMeasure μ] (x : Rd d) :
    ∫⁻ ω, occupation s ε μ ω ^ 2 ∂CanonicalWienerSpace.P (T := T) x ≤
      2 * ENNReal.ofReal (T - s) * ENNReal.ofReal ((2 * Real.pi * s) ^ (-(d : ℝ) / 2)) *
        ∫⁻ z, mollified ε μ z * ∫⁻ z', mollified ε μ z' *
          ∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal (heatKernel d r (z' - z)) := by
  have hf : Measurable (mollified ε μ) := measurable_mollified ε μ
  have hK : Measurable fun q : ℝ × Rd d => ENNReal.ofReal (heatKernel d q.1 q.2) := by
    unfold heatKernel; fun_prop
  have hinner : ∀ t ∈ Ioo s T, ∫⁻ u in Ioo t T, ∫⁻ ω, mollified ε μ (CanonicalWienerSpace.B t ω) *
      mollified ε μ (CanonicalWienerSpace.B u ω) ∂CanonicalWienerSpace.P (T := T) x ≤
      ENNReal.ofReal ((2 * Real.pi * s) ^ (-(d : ℝ) / 2)) *
        ∫⁻ z, mollified ε μ z * ∫⁻ z', mollified ε μ z' *
          ∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal (heatKernel d r (z' - z)) := by
    intro t ht
    have ht0 : 0 ≤ t := hs.le.trans ht.1.le
    have h3 : Measurable fun p : (ℝ × Rd d) × Rd d =>
        mollified ε μ p.2 * ENNReal.ofReal (heatKernel d (p.1.1 - t) (p.2 - p.1.2)) :=
      (hf.comp measurable_snd).mul
        (hK.comp (f := fun p : (ℝ × Rd d) × Rd d => (p.1.1 - t, p.2 - p.1.2)) (by fun_prop))
    set k : ℝ → Rd d → Rd d → ℝ≥0∞ := fun u z z' =>
      ENNReal.ofReal (heatKernel d (u - t) (z' - z)) with hk
    have h2 : Measurable fun p : ℝ × Rd d =>
        mollified ε μ p.2 * ∫⁻ z', mollified ε μ z' * k p.1 p.2 z' :=
      (hf.comp measurable_snd).mul h3.lintegral_prod_right'
    have h1 : ∀ z, Measurable fun p : ℝ × Rd d => mollified ε μ p.2 * k p.1 z p.2 := fun z =>
      (hf.comp measurable_snd).mul
        (hK.comp (f := fun p : ℝ × Rd d => (p.1 - t, p.2 - z)) (by fun_prop))
    calc _ ≤ ∫⁻ u in Ioo t T, ENNReal.ofReal ((2 * Real.pi * s) ^ (-(d : ℝ) / 2)) *
          ∫⁻ z, mollified ε μ z * ∫⁻ z', mollified ε μ z' * k u z z' :=
          setLIntegral_mono' measurableSet_Ioo fun u hu =>
            lintegral_f_B_mul_f_B_le hs ht.1.le hu.1 hu.2.le hf x
      _ = ENNReal.ofReal ((2 * Real.pi * s) ^ (-(d : ℝ) / 2)) *
          ∫⁻ z, ∫⁻ u in Ioo t T, mollified ε μ z * ∫⁻ z', mollified ε μ z' * k u z z' := by
          rw [lintegral_const_mul _ h2.lintegral_prod_right',
            lintegral_lintegral_swap h2.aemeasurable]
      _ = ENNReal.ofReal ((2 * Real.pi * s) ^ (-(d : ℝ) / 2)) *
          ∫⁻ z, mollified ε μ z * ∫⁻ z', mollified ε μ z' * ∫⁻ u in Ioo t T, k u z z' := by
          congr 1
          refine lintegral_congr fun z => ?_
          rw [lintegral_const_mul _ (Measurable.lintegral_prod_right'
              (f := fun p : ℝ × Rd d => mollified ε μ p.2 * k p.1 z p.2) (h1 z)),
            lintegral_lintegral_swap (h1 z).aemeasurable]
          congr 1
          refine lintegral_congr fun z' => ?_
          dsimp only
          exact lintegral_const_mul (f := fun u => k u z z') _
            (hK.comp (f := fun u : ℝ => (u - t, z' - z)) (by fun_prop))
      _ ≤ _ := by
          exact mul_le_mul' le_rfl (lintegral_mono fun z => mul_le_mul' le_rfl
            (lintegral_mono fun z' => mul_le_mul' le_rfl (lintegral_Ioo_heatKernel_sub_le ht0 _)))
  rw [lintegral_occupation_sq_eq hs hsT x]
  calc 2 * ∫⁻ t in Ioo s T, ∫⁻ u in Ioo t T, ∫⁻ ω, mollified ε μ (CanonicalWienerSpace.B t ω) *
        mollified ε μ (CanonicalWienerSpace.B u ω) ∂CanonicalWienerSpace.P (T := T) x
      ≤ 2 * ∫⁻ t in Ioo s T, ENNReal.ofReal ((2 * Real.pi * s) ^ (-(d : ℝ) / 2)) *
        ∫⁻ z, mollified ε μ z * ∫⁻ z', mollified ε μ z' *
          ∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal (heatKernel d r (z' - z)) :=
        by gcongr 2 * ?_; exact setLIntegral_mono' measurableSet_Ioo hinner
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioo]
        ring


/-- **Subgoal** (P3.4c; MP5; Tonelli and `g_1(-v) = g_1(v)`):
`∫∫ f(z) f(z') (g_1 ⋆ g_1)(z' - z) dz' dz = ∫ (g_1 ⋆ f)²`. Sketch: expand the convolution,
substitute `w = z' - v`, and integrate `z` and `z'` first. -/
theorem lintegral_mul_conv_eq_sq {f : Rd d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z * ∫⁻ z', f z' * ∫⁻ v, ENNReal.ofReal (besselKernel d 1 (z' - z - v)) *
        ENNReal.ofReal (besselKernel d 1 v) =
      ∫⁻ w, (∫⁻ z, ENNReal.ofReal (besselKernel d 1 (w - z)) * f z) ^ 2 := by
  set g : Rd d → ℝ≥0∞ := fun v => ENNReal.ofReal (besselKernel d 1 v) with hg
  have hgm : Measurable g :=
    (besselCapacity.lowerSemicontinuous_besselKernel (d := d) one_pos).measurable
  have hsym : ∀ a b : Rd d, g (a - b) = g (b - a) := by
    intro a b; simp only [hg, besselKernel, norm_sub_rev]
  have hin : ∀ z z' : Rd d, ∫⁻ v, g (z' - z - v) * g v = ∫⁻ w, g (w - z) * g (w - z') := by
    intro z z'
    rw [← lintegral_sub_right_eq_self (fun v => g (z' - z - v) * g v) z]
    refine lintegral_congr fun w => ?_
    rw [show z' - z - (w - z) = z' - w by abel, hsym z' w, mul_comm]
  have hgz : ∀ z : Rd d, Measurable fun w : Rd d => g (w - z) := fun z =>
    hgm.comp (measurable_id.sub measurable_const)
  have hA : Measurable fun w : Rd d => ∫⁻ z', g (w - z') * f z' :=
    Measurable.lintegral_prod_right' (f := fun p : Rd d × Rd d => g (p.1 - p.2) * f p.2)
      ((hgm.comp (measurable_fst.sub measurable_snd)).mul (hf.comp measurable_snd))
  have h2 : Measurable fun p : Rd d × Rd d => g (p.1 - p.2) * f p.2 *
      ∫⁻ z', g (p.1 - z') * f z' :=
    ((hgm.comp (measurable_fst.sub measurable_snd)).mul (hf.comp measurable_snd)).mul
      (hA.comp measurable_fst)
  calc ∫⁻ z, f z * ∫⁻ z', f z' * ∫⁻ v, g (z' - z - v) * g v
      = ∫⁻ z, ∫⁻ w, g (w - z) * f z * ∫⁻ z', g (w - z') * f z' := by
        refine lintegral_congr fun z => ?_
        have hm1 : Measurable fun p : Rd d × Rd d =>
            g (p.1 - z) * f z * (g (p.1 - p.2) * f p.2) :=
          ((hgm.comp (measurable_fst.sub measurable_const)).mul measurable_const).mul
            ((hgm.comp (measurable_fst.sub measurable_snd)).mul (hf.comp measurable_snd))
        simp_rw [hin]
        calc f z * ∫⁻ z', f z' * ∫⁻ w, g (w - z) * g (w - z')
            = ∫⁻ z', ∫⁻ w, g (w - z) * f z * (g (w - z') * f z') := by
              rw [← lintegral_const_mul _ ?_]
              · refine lintegral_congr fun z' => ?_
                rw [← lintegral_const_mul (f := fun w => g (w - z) * g (w - z')) _
                    ((hgz z).mul (hgz z')),
                  ← lintegral_const_mul (f := fun w => f z' * (g (w - z) * g (w - z'))) _
                    (((hgz z).mul (hgz z')).const_mul _)]
                refine lintegral_congr fun w => ?_; ring
              · exact hf.mul (Measurable.lintegral_prod_right' (f := fun p : Rd d × Rd d =>
                  g (p.2 - z) * g (p.2 - p.1)) ((hgm.comp (measurable_snd.sub measurable_const)).mul
                    (hgm.comp (measurable_snd.sub measurable_fst))))
          _ = ∫⁻ w, ∫⁻ z', g (w - z) * f z * (g (w - z') * f z') :=
              (lintegral_lintegral_swap hm1.aemeasurable).symm
          _ = _ := by
              refine lintegral_congr fun w => ?_
              exact lintegral_const_mul _ ((hgz w |>.comp measurable_id |> fun _ =>
                (hgm.comp (measurable_const.sub measurable_id))).mul hf)
    _ = ∫⁻ w, ∫⁻ z, g (w - z) * f z * ∫⁻ z', g (w - z') * f z' :=
        lintegral_lintegral_swap (h2.comp measurable_swap).aemeasurable
    _ = _ := by
        refine lintegral_congr fun w => ?_
        rw [sq, ← lintegral_mul_const (f := fun z => g (w - z) * f z) _
          ((hgm.comp (measurable_const.sub measurable_id)).mul hf)]


/-- **Subgoal** (P3.4d; MP5; Jensen): mollifying does not increase the energy:
`‖g_1 ⋆ f_ε‖_2² ≤ ‖g_1 ⋆ μ‖_2²`. Sketch: `g_1 ⋆ f_ε` is the average of the translates
`(g_1 ⋆ μ)(· - v)`, `v ∈ B(0, ε)`; Jensen (or Cauchy–Schwarz) for the square and translation
invariance of Lebesgue measure. -/
theorem lintegral_conv_mollified_sq_le {ε : ℝ} (hε : 0 < ε) {μ : Measure (Rd d)}
    [IsFiniteMeasure μ] :
    ∫⁻ w, (∫⁻ z, ENNReal.ofReal (besselKernel d 1 (w - z)) * mollified ε μ z) ^ 2 ≤
      ∫⁻ w, (∫⁻ y, ENNReal.ofReal (besselKernel d 1 (w - y)) ∂μ) ^ 2 := by
  set g : Rd d → ℝ≥0∞ := fun v => ENNReal.ofReal (besselKernel d 1 v) with hg
  have hgm : Measurable g :=
    (besselCapacity.lowerSemicontinuous_besselKernel (d := d) one_pos).measurable
  set B := Metric.ball (0 : Rd d) ε
  set c := volume B
  have hc0 : c ≠ 0 := (Metric.measure_ball_pos volume 0 hε).ne'
  have hct : c ≠ ⊤ := measure_ball_lt_top.ne
  set U : Rd d → ℝ≥0∞ := fun x => ∫⁻ y, g (x - y) ∂μ with hU
  have hUm : Measurable U :=
    Measurable.lintegral_prod_right' (f := fun p : Rd d × Rd d => g (p.1 - p.2))
      (hgm.comp (measurable_fst.sub measurable_snd))
  -- the mollified potential is a ball average of translates of `U`
  have havg : ∀ w, ∫⁻ z, g (w - z) * mollified ε μ z = c⁻¹ * ∫⁻ v in B, U (w - v) := by
    intro w
    rw [lintegral_mul_mollified (φ := fun z => g (w - z))
      (hgm.comp (measurable_const.sub measurable_id))]
    have htr : ∀ y, ∫⁻ z in Metric.ball y ε, g (w - z) = ∫⁻ v in B, g (w - v - y) := by
      intro y
      rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
        ← lintegral_add_right_eq_self _ y]
      refine lintegral_congr fun v => ?_
      have : v + y ∈ Metric.ball y ε ↔ v ∈ B := by
        simp [B, Metric.mem_ball, dist_eq_norm]
      by_cases hv : v ∈ B
      · rw [indicator_of_mem (this.2 hv), indicator_of_mem hv, sub_add_eq_sub_sub]
      · rw [indicator_of_notMem (mt this.1 hv), indicator_of_notMem hv]
    simp_rw [htr]
    rw [lintegral_const_mul _ ?_, lintegral_lintegral_swap ?_]
    · exact (hgm.comp ((measurable_const.sub measurable_snd).sub measurable_fst)).aemeasurable
    · exact Measurable.lintegral_prod_right' (f := fun p : Rd d × Rd d => g (w - p.2 - p.1))
        (hgm.comp ((measurable_const.sub measurable_snd).sub measurable_fst))
  -- Jensen (Cauchy–Schwarz) on the ball
  have hjen : ∀ w, (c⁻¹ * ∫⁻ v in B, U (w - v)) ^ 2 ≤ c⁻¹ * ∫⁻ v in B, U (w - v) ^ 2 := by
    intro w
    have hFm : Measurable fun v => U (w - v) := hUm.comp (measurable_const.sub measurable_id)
    have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
    have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B) hpq hFm.aemeasurable
      (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
    have hI : ∫⁻ _ in B, (1 : ℝ≥0∞) ^ (2 : ℝ) = c := by simp [c]
    rw [hI] at hCS
    have hPZ : (∫⁻ v in B, U (w - v)) ^ 2 ≤ (∫⁻ v in B, U (w - v) ^ 2) * c := by
      calc (∫⁻ v in B, U (w - v)) ^ 2
          ≤ ((∫⁻ v in B, U (w - v) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ)) ^ 2 := by
            gcongr; simpa using hCS
        _ = (∫⁻ v in B, U (w - v) ^ 2) * c := by
            rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (c ^ _),
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            norm_num
    calc (c⁻¹ * ∫⁻ v in B, U (w - v)) ^ 2 = c⁻¹ ^ 2 * (∫⁻ v in B, U (w - v)) ^ 2 := mul_pow _ _ _
      _ ≤ c⁻¹ ^ 2 * ((∫⁻ v in B, U (w - v) ^ 2) * c) := by gcongr
      _ = c⁻¹ * ∫⁻ v in B, U (w - v) ^ 2 := by
        rw [sq, mul_comm (∫⁻ v in B, U (w - v) ^ 2) c, ← mul_assoc, mul_assoc c⁻¹ c⁻¹ c,
          ENNReal.inv_mul_cancel hc0 hct, mul_one]
  calc ∫⁻ w, (∫⁻ z, g (w - z) * mollified ε μ z) ^ 2
      ≤ ∫⁻ w, c⁻¹ * ∫⁻ v in B, U (w - v) ^ 2 := lintegral_mono fun w => by
        rw [havg]; exact hjen w
    _ = c⁻¹ * ∫⁻ v in B, ∫⁻ w, U (w - v) ^ 2 := by
        rw [lintegral_const_mul _ ?_, lintegral_lintegral_swap ?_]
        · exact ((hUm.comp (measurable_fst.sub measurable_snd)).pow_const 2).aemeasurable
        · exact Measurable.lintegral_prod_right' (f := fun p : Rd d × Rd d => U (p.1 - p.2) ^ 2)
            ((hUm.comp (measurable_fst.sub measurable_snd)).pow_const 2)
    _ = c⁻¹ * ∫⁻ v in B, ∫⁻ w, U w ^ 2 := by
        congr 1; refine lintegral_congr fun v => ?_
        exact lintegral_sub_right_eq_self (fun w => U w ^ 2) v
    _ = ∫⁻ w, U w ^ 2 := by
        rw [setLIntegral_const]
        change c⁻¹ * (_ * c) = _
        rw [mul_comm _ c, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]


/-- **Subgoal** (P3.4; MP5; second moment): for `0 < s < T`, `𝔼_x Z_ε²` is bounded uniformly in
`ε > 0` by a finite multiple of the energy. Sketch: P3.4b; the truncated Green kernel is
`≤ 2e^{T/2} g_1 ⋆ g_1` off the diagonal `z' = z`, a null set (P3.1d;
P3.1e when `d = 0`); then P3.4c and P3.4d. -/
theorem lintegral_occupation_sq_le_energy {s : ℝ} (hs : 0 < s) (hsT : s < T)
    {μ : Measure (Rd d)} [IsFiniteMeasure μ] (x : Rd d) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ ω, occupation s ε μ ω ^ 2 ∂CanonicalWienerSpace.P (T := T) x ≤
      2 * ENNReal.ofReal (T - s) * ENNReal.ofReal ((2 * Real.pi * s) ^ (-(d : ℝ) / 2)) *
        ENNReal.ofReal (2 * Real.exp (T / 2)) *
          ∫⁻ w, (∫⁻ y, ENNReal.ofReal (besselKernel d 1 (w - y)) ∂μ) ^ 2 := by
  set C := ENNReal.ofReal (2 * Real.exp (T / 2))
  set K := 2 * ENNReal.ofReal (T - s) * ENNReal.ofReal ((2 * Real.pi * s) ^ (-(d : ℝ) / 2))
  set f := mollified ε μ
  set g : Rd d → ℝ≥0∞ := fun v => ENNReal.ofReal (besselKernel d 1 v) with hg
  calc ∫⁻ ω, occupation s ε μ ω ^ 2 ∂CanonicalWienerSpace.P (T := T) x
      ≤ K * ∫⁻ z, f z * ∫⁻ z', f z' *
          ∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal (heatKernel d r (z' - z)) :=
        lintegral_occupation_sq_le hs hsT x
    _ ≤ K * ∫⁻ z, f z * ∫⁻ z', f z' * (C * ∫⁻ v, g (z' - z - v) * g v) := by
        refine mul_le_mul' le_rfl (lintegral_mono fun z => mul_le_mul' le_rfl ?_)
        refine lintegral_mono_ae ?_
        rcases eq_or_ne d 0 with hd | hd
        · exact Eventually.of_forall fun z' =>
            mul_le_mul' le_rfl (lintegral_heatKernel_le_conv_of_eq_zero hd _)
        have : Nontrivial (Rd d) :=
          ⟨⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1, 0, by simp⟩⟩
        have hne : ∀ᵐ z' ∂(volume : Measure (Rd d)), z' ∈ ({z} : Set (Rd d))ᶜ :=
          compl_mem_ae_iff.2 (measure_singleton z)
        filter_upwards [hne] with z' hz'
        exact mul_le_mul' le_rfl (lintegral_heatKernel_le_conv (sub_ne_zero.2 hz'))
    _ = K * C * ∫⁻ z, f z * ∫⁻ z', f z' * ∫⁻ v, g (z' - z - v) * g v := by
        rw [mul_assoc K C, ← lintegral_const_mul' C _ ENNReal.ofReal_ne_top]
        congr 1; refine lintegral_congr fun z => ?_
        rw [mul_left_comm C, ← lintegral_const_mul' C _ ENNReal.ofReal_ne_top]
        congr 1; refine lintegral_congr fun z' => ?_
        ring
    _ = K * C * ∫⁻ w, (∫⁻ z, g (w - z) * f z) ^ 2 := by
        rw [lintegral_mul_conv_eq_sq (measurable_mollified ε μ)]
    _ ≤ K * C * ∫⁻ w, (∫⁻ y, g (w - y) ∂μ) ^ 2 := by
        exact mul_le_mul' le_rfl (lintegral_conv_mollified_sq_le hε)


/-! ### P3.5–P3.7: Paley–Zygmund and the limit `ε → 0` -/

/-- **Subgoal** (P3.5; MP6; Paley–Zygmund): for a probability measure `P` and measurable `Z ≥ 0`,
`(𝔼 Z)² ≤ 𝔼 Z² · P(Z ≠ 0)`. Sketch: `𝔼 Z = 𝔼[Z 1_{Z ≠ 0}]` and Cauchy–Schwarz (Hölder with
`p = q = 2`). -/
theorem lintegral_sq_le_mul_measure_ne_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Z : Ω → ℝ≥0∞} (hZ : Measurable Z) :
    (∫⁻ ω, Z ω ∂P) ^ 2 ≤ (∫⁻ ω, Z ω ^ 2 ∂P) * P {ω | Z ω ≠ 0} := by
  set A := {ω | Z ω ≠ 0}
  have hA : MeasurableSet A := (hZ (measurableSet_singleton 0)).compl
  have h1 : ∫⁻ ω, Z ω ∂P = ∫⁻ ω, Z ω * A.indicator 1 ω ∂P := by
    congr 1; funext ω
    by_cases h : Z ω = 0
    · simp [h]
    · simp [A, indicator, h]
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hZ.aemeasurable
    (measurable_one.indicator hA).aemeasurable
  have hI : ∫⁻ ω, A.indicator (1 : Ω → ℝ≥0∞) ω ^ (2 : ℝ) ∂P = P A := by
    rw [← lintegral_indicator_one hA]
    congr 1; funext ω
    by_cases h : ω ∈ A <;> simp [indicator, h]
  rw [hI] at hCS
  rw [h1]
  calc (∫⁻ ω, Z ω * A.indicator 1 ω ∂P) ^ 2
      ≤ ((∫⁻ ω, Z ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) * P A ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr; simpa using hCS
    _ = (∫⁻ ω, Z ω ^ 2 ∂P) * P A := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (P A ^ _),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num


/-- **Subgoal** (P3.6a; MP7): if `f_ε(z) ≠ 0` for `μ` carried by `K`, then `z` is within `ε` of `K`.
Sketch: `μ(B(z, ε)) ≠ 0` and `μ(Kᶜ) = 0` give a point of `K` in `B(z, ε)`. -/
theorem exists_mem_dist_lt_of_mollified_ne_zero {ε : ℝ} {K : Set (Rd d)} {μ : Measure (Rd d)}
    (hμK : μ Kᶜ = 0) {z : Rd d} (hz : mollified ε μ z ≠ 0) : ∃ y ∈ K, dist z y < ε := by
  have hb : μ (Metric.ball z ε) ≠ 0 := by
    intro h; apply hz; simp [mollified, h]
  have hbK : μ (Metric.ball z ε ∩ K) ≠ 0 := by
    intro h
    apply hb
    refine measure_mono_null (fun y hy => ?_) (measure_union_null h hμK)
    by_cases hyK : y ∈ K
    · exact Or.inl ⟨hy, hyK⟩
    · exact Or.inr hyK
  obtain ⟨y, hy, hyK⟩ := nonempty_of_measure_ne_zero hbK
  exact ⟨y, hyK, by rw [dist_comm]; exact hy⟩


/-- **Subgoal** (P3.6b; MP7; P3.6a): if `Z_ε(ω) ≠ 0`, the path comes within `ε` of `K` at some time
in `[s, T]`. Sketch: a nonzero lintegral has a point where the integrand is nonzero; P3.6a. -/
theorem exists_near_of_occupation_ne_zero {s ε : ℝ} (hs : 0 ≤ s) {K : Set (Rd d)}
    {μ : Measure (Rd d)} (hμK : μ Kᶜ = 0) {ω : CanonicalWienerSpace d T}
    (hω : occupation s ε μ ω ≠ 0) :
    ∃ t : Icc (0 : ℝ) T, s ≤ (t : ℝ) ∧ ∃ y ∈ K, dist (ω t) y < ε := by
  by_contra hno
  push Not at hno
  apply hω
  unfold occupation
  rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0) fun t ht => ?_, lintegral_zero]
  have htI : t ∈ Icc (0 : ℝ) T := ⟨hs.trans ht.1.le, ht.2.le⟩
  by_contra hne
  obtain ⟨y, hyK, hy⟩ := exists_mem_dist_lt_of_mollified_ne_zero hμK hne
  have := hno ⟨t, htI⟩ ht.1.le y hyK
  simp only [CanonicalWienerSpace.B, htI, dite_true] at hy
  exact absurd hy (not_lt.2 this)


/-- **Subgoal** (P3.7a; MP7): the event "the path comes within `ε` of `K` during `[s, T]`" is open
in
the sup-norm topology. Sketch: if `dist (ω t) y < ε`, any `ω'` uniformly close to `ω` has
`dist (ω' t) y < ε` too. -/
theorem isOpen_near (s ε : ℝ) (K : Set (Rd d)) :
    IsOpen {ω : CanonicalWienerSpace d T |
      ∃ t : Icc (0 : ℝ) T, s ≤ (t : ℝ) ∧ ∃ y ∈ K, dist (ω t) y < ε} := by
  have : {ω : CanonicalWienerSpace d T |
      ∃ t : Icc (0 : ℝ) T, s ≤ (t : ℝ) ∧ ∃ y ∈ K, dist (ω t) y < ε} =
      ⋃ t : Icc (0 : ℝ) T, ⋃ (_ : s ≤ (t : ℝ)), ⋃ y ∈ K,
        {ω : CanonicalWienerSpace d T | dist (ω t) y < ε} := by
    ext ω; simp
  rw [this]
  exact isOpen_iUnion fun t => isOpen_iUnion fun _ => isOpen_biUnion fun y _ =>
    isOpen_lt ((continuous_eval_const t).dist continuous_const) continuous_const


/-- **Subgoal** (P3.7b; MP7; compactness): a path that comes within `1/(n+1)` of the compact `K`
during
`[s, T]` for every `n` visits `K` during `[s, T]`. Sketch: pick times `t_n` and points
`y_n ∈ K`; extract a subsequence with `t_n → t ∈ [s, T]` and `y_n → y ∈ K` (compactness);
continuity gives `ω t = y`. -/
theorem iInter_near_subset {s : ℝ} {K : Set (Rd d)} (hK : IsCompact K) :
    (⋂ n : ℕ, {ω : CanonicalWienerSpace d T |
      ∃ t : Icc (0 : ℝ) T, s ≤ (t : ℝ) ∧ ∃ y ∈ K, dist (ω t) y < 1 / ((n : ℝ) + 1)}) ⊆
      {ω | ∃ t : Icc (0 : ℝ) T, s ≤ (t : ℝ) ∧ ω t ∈ K} := by
  intro ω hω
  have hω' := mem_iInter.1 hω
  choose t hst y hyK hdist using fun n => hω' n
  set S : Set (Icc (0 : ℝ) T × Rd d) := {p | s ≤ (p.1 : ℝ)} ∩ (univ ×ˢ K)
  have hS : IsCompact S := by
    refine (isCompact_univ.prod hK).inter_left ?_
    exact isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
  obtain ⟨⟨t₀, y₀⟩, hp, φ, hφ, hlim⟩ :=
    hS.tendsto_subseq (x := fun n => (t n, y n)) fun n => ⟨hst n, mem_univ _, hyK n⟩
  refine ⟨t₀, hp.1, ?_⟩
  have hd : Tendsto (fun n => dist (ω (t (φ n))) (y (φ n))) atTop (𝓝 (dist (ω t₀) y₀)) :=
    ((ω.continuous.tendsto t₀).comp (continuous_fst.tendsto _ |>.comp hlim)).dist
      ((continuous_snd.tendsto _).comp hlim)
  have h0 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hle : dist (ω t₀) y₀ ≤ 0 :=
    le_of_tendsto_of_tendsto hd h0 (Eventually.of_forall fun n => (hdist (φ n)).le)
  rw [dist_le_zero.1 hle]
  exact hp.2.2


/-- **Subgoal** (P3.7; MP7; P3.3–P3.6, P3.7a–b): with `s = T/2`, the path visits `K` during `[s, T]`
with positive probability. Sketch: by P3.5, P3.6b and P3.3–P3.4, each event of P3.7b has
probability `≥ c²/C > 0` (`C < ∞` by finite energy); they are open (P3.7a) and decreasing, so
their intersection has probability `≥ c²/C`, and P3.7b. -/
theorem measure_visit_pos (hT : 0 < T) {K : Set (Rd d)} (hK : IsCompact K)
    {μ : Measure (Rd d)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) (hμ : μ ≠ 0)
    (hE : ∫⁻ x, (∫⁻ y, ENNReal.ofReal (besselKernel d 1 (x - y)) ∂μ) ^ 2 < ⊤) (x : Rd d) :
    CanonicalWienerSpace.P (T := T) x
      {ω | ∃ t : Icc (0 : ℝ) T, T / 2 ≤ (t : ℝ) ∧ ω t ∈ K} ≠ 0 := by
  have := CanonicalWienerSpace.isProbabilityMeasure_P (d := d) (T := T) x
  set P := CanonicalWienerSpace.P (T := T) x
  have hs : 0 < T / 2 := half_pos hT
  have hsT : T / 2 < T := half_lt_self hT
  obtain ⟨c, hc, hcle⟩ := exists_le_lintegral_occupation hs hsT hK hμK hμ x
  set C := 2 * ENNReal.ofReal (T - T / 2) *
    ENNReal.ofReal ((2 * Real.pi * (T / 2)) ^ (-(d : ℝ) / 2)) *
    ENNReal.ofReal (2 * Real.exp (T / 2)) *
    ∫⁻ w, (∫⁻ y, ENNReal.ofReal (besselKernel d 1 (w - y)) ∂μ) ^ 2 with hCdef
  have hCt : C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (by norm_num) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) hE.ne
  set near : ℕ → Set (CanonicalWienerSpace d T) := fun n => {ω |
    ∃ t : Icc (0 : ℝ) T, T / 2 ≤ (t : ℝ) ∧ ∃ y ∈ K, dist (ω t) y < 1 / ((n : ℝ) + 1)}
    with hnear
  have hB := measurable_B_uncurry (d := d) hT.le
  -- Paley–Zygmund at each scale `ε = 1/(n+1)`
  have hlow : ∀ n, c ^ 2 ≤ C * P (near n) := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]⟩
    have hZ : Measurable (occupation (T := T) (T / 2) ε μ) := by
      show Measurable fun ω => ∫⁻ t in Ioo (T / 2) T, mollified ε μ (CanonicalWienerSpace.B t ω)
      exact Measurable.lintegral_prod_right'
        (f := fun p : CanonicalWienerSpace d T × ℝ =>
          mollified ε μ (CanonicalWienerSpace.B p.2 p.1))
        ((measurable_mollified ε μ).comp (hB.comp (measurable_snd.prodMk measurable_fst)))
    have hsub : {ω | occupation (T / 2) ε μ ω ≠ 0} ⊆ near n := fun ω hω =>
      exists_near_of_occupation_ne_zero hs.le hμK hω
    calc c ^ 2 ≤ (∫⁻ ω, occupation (T / 2) ε μ ω ∂P) ^ 2 := by
          gcongr; exact hcle ε hε
      _ ≤ (∫⁻ ω, occupation (T / 2) ε μ ω ^ 2 ∂P) * P {ω | occupation (T / 2) ε μ ω ≠ 0} :=
          lintegral_sq_le_mul_measure_ne_zero P hZ
      _ ≤ C * P (near n) :=
          mul_le_mul' (lintegral_occupation_sq_le_energy hs hsT x hε.1) (measure_mono hsub)
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  have hC0 : C ≠ 0 := by
    intro h
    have h0 := hlow 0
    rw [h, zero_mul] at h0
    exact hc2 (le_zero_iff.1 h0)
  -- the events decrease, and are open hence measurable
  have hanti : Antitone near := by
    intro m n hmn ω hω
    obtain ⟨t, hst, y, hy, hd⟩ := hω
    refine ⟨t, hst, y, hy, hd.trans_le ?_⟩
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    gcongr
  have hmeas : ∀ n, MeasurableSet (near n) := fun n =>
    (isOpen_near (T := T) (T / 2) (1 / ((n : ℝ) + 1)) K).measurableSet
  have hinter : P (⋂ n, near n) = ⨅ n, P (near n) :=
    hanti.measure_iInter (fun n => (hmeas n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩
  have hpos : 0 < P (⋂ n, near n) := by
    rw [hinter]
    refine lt_of_lt_of_le (ENNReal.div_pos hc2 hCt) (le_iInf fun n => ?_)
    rw [ENNReal.div_le_iff hC0 hCt, mul_comm]
    exact hlow n
  exact (hpos.trans_le (measure_mono (iInter_near_subset hK))).ne'


end brownianHitting

end WeakPathwiseIto
