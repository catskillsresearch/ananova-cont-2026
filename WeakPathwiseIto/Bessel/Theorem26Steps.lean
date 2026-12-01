/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Bessel.BesselSpace
public import WeakPathwiseIto.Sobolev.MemW
public import WeakPathwiseIto.Sobolev.WeakDerivativeBasic
public import WeakPathwiseIto.Sobolev.Theorem21First
public import Carleson.TwoSidedCarleson.WeakCalderonZygmund
public import Carleson.TwoSidedCarleson.NontangentialOperator
public import Carleson.ToMathlib.RealInterpolation.Main

/-! # Theorem 2.6 ([Ste70, Ch. V §3.3, Theorem 3]): subgoal decomposition

`𝓛^p_k(ℝ^d) = W^{k,p}(ℝ^d)` for integers `k ≥ 1`, `1 < p < ∞`, with equivalent norms.

Stein's route (Ch. V §3.2–3.3, using Ch. II §§2–4 and Ch. III §1):
* T1 kernel facts: `‖g_α‖_1 = 1`, `g_α ⋆ g_β = g_{α+β}`, injectivity of `f ↦ g_α ⋆ f` on `L^p`,
  so `‖g_α ⋆ f‖_{𝓛^p_α} = ‖f‖_p`.
* T2 Riesz transforms `R_j f = c_d p.v. ∫ y_j / |y|^{d+1} f(x - y) dy`: Fourier multiplier
  `-i ξ_j / |ξ|` (our convention `f̂(ξ) = ∫ e^{-2πi⟨x,ξ⟩} f`), `L²` bound, kernel regularity,
  weak type `(1,1)` (Calderón–Zygmund decomposition), Marcinkiewicz interpolation,
  duality, `L^p` boundedness for `1 < p < ∞` (Ch. II §4, Theorem 3 of Ch. II §3).
* T3 Stein's lemma (Ch. V §3.2): `(4π²|ξ|²/(1 + 4π²|ξ|²))^{1/2} = 1 - ∑_{m ≥ 1} A_m
  (1 + 4π²|ξ|²)^{-m}` with `A_m ≥ 0`, `∑ A_m = 1` (binomial series of `√(1 - t)`), so
  `T f := f - ∑ A_m g_{2m} ⋆ f` is bounded on `L^p` with that multiplier.
* T4 `𝓛^p_1 ⊂ W^{1,p}`: `∂_j (g_1 ⋆ f) = -R_j (T f)`.
* T5 `W^{1,p} ⊂ 𝓛^p_1`: `F = g_1 ⋆ f`, `f = g_1 ⋆ F + ∑_j R_j T (∂_j F)`.
* T6 induction on `k` through `g_{k+1} = g_1 ⋆ g_k` and `∂_j (g_1 ⋆ F) = g_1 ⋆ ∂_j F`.
* T7 the dimension `d = 0` (trivial: `g_α = δ`, `W^{k,p} = L^p`) and assembly.

This route does not need the Mikhlin–Hörmander multiplier result. All steps T1–T7 are proved
(no `sorry`; `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`). -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

/- Importing Carleson's `WeakCalderonZygmund` (used for T2.6) brings the instance
`InnerProductSpace.DoublingMeasure`, whose `MeasureSpace` projection would otherwise be picked for
`volume` on `ℝ^d` (the two are definitionally equal); keep Mathlib's instance preferred. -/
attribute [instance high] measureSpaceOfInnerProductSpace

namespace WeakPathwiseIto

namespace theorem_2_6

/-- **Subgoal** (Theorem 2.6, T2.0: the Riesz transform ([Ste70, Ch. II §4.2])
`R_j f(x) = c_d lim_{ε → 0} ∫_{|y| ≥ ε} y_j / |y|^{d+1} f(x - y) dy`,
`c_d = Γ((d+1)/2) / π^{(d+1)/2}`). -/
def rieszTransform (d : ℕ) (j : Fin d) (f : Rd d → ℝ) (x : Rd d) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε =>
    Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
      ∫ y in {y : Rd d | ε ≤ ‖y‖}, Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * f (x - y)

/-- **Subgoal** (Theorem 2.6, T3.0: Stein's coefficients `A_m` of `√(1 - t) = 1 - ∑ A_m t^m`,
`A_m = (2m)! / ((2m - 1) 4^m (m!)²)` for `m ≥ 1`, `A_0 = 0`). -/
def steinCoeff (m : ℕ) : ℝ :=
  if m = 0 then 0 else
    ((2 * m).factorial : ℝ) / ((2 * (m : ℝ) - 1) * 4 ^ m * ((m.factorial : ℝ)) ^ 2)

/-- **Subgoal** (Theorem 2.6, T3.0': Stein's operator `T f := f - ∑_{m ≥ 1} A_m g_{2m} ⋆ f`, with
Fourier multiplier `2π|ξ| (1 + 4π²|ξ|²)^{-1/2}`). -/
def steinOperator (d : ℕ) (f : Rd d → ℝ) (x : Rd d) : ℝ :=
  f x - ∑' m : ℕ, steinCoeff m * BesselSpace.potential d (2 * m) f x

/-! ### T1. Bessel kernel facts -/

/-- **Subgoal** (Theorem 2.6, T1.1: `∫ g_α = ĝ_α(0) = 1`). -/
theorem integral_besselKernel {d : ℕ} {α : ℝ} (hα : 0 < α) : ∫ x, besselKernel d α x = 1 := by
  have := @besselKernel.fourier_eq
  have := @besselKernel.integrable
  have h := besselKernel.fourier_eq (d := d) hα 0
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, neg_zero, zero_mul,
    Complex.exp_zero, one_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Real.one_rpow, Complex.ofReal_one] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- **Subgoal** (Theorem 2.6, T1.2: `‖g_α‖_1 = 1`). -/
theorem eLpNorm_besselKernel {d : ℕ} {α : ℝ} (hα : 0 < α) :
    eLpNorm (besselKernel d α) 1 volume = 1 := by
  have := @integral_besselKernel
  have := @besselKernel.nonneg
  rw [eLpNorm_one_eq_lintegral_enorm]
  have h := theorem_2_6.integral_besselKernel (d := d) hα
  rw [show (fun x => ‖besselKernel d α x‖ₑ) = fun x => ENNReal.ofReal (besselKernel d α x) from
    funext fun x => Real.enorm_of_nonneg (besselKernel.nonneg hα x),
    ← ofReal_integral_eq_lintegral_ofReal (besselKernel.integrable hα)
      (Eventually.of_forall fun x => besselKernel.nonneg hα x), h, ENNReal.ofReal_one]
  exact (besselKernel.integrable hα).aestronglyMeasurable

/-- **Subgoal** (Theorem 2.6, T1.3a: uniqueness of the Fourier transform on `L¹`): an integrable
`h` with `ĥ ≡ 0` vanishes a.e. (test against `φ = 𝓕(𝓕⁻ φ)` for smooth compactly supported `φ`
and use `∫ 𝓕ψ • h = ∫ ψ • ĥ`). -/
theorem ae_eq_zero_of_fourier_eq_zero {d : ℕ} {h : Rd d → ℂ} (hh : Integrable h)
    (h0 : ∀ ξ, 𝓕 h ξ = 0) :
    h =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hh.locallyIntegrable fun g hg hgs => ?_
  let φ : 𝓢(Rd d, ℂ) := (hgs.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have key : ∀ x, 𝓕 ((𝓕⁻ φ : 𝓢(Rd d, ℂ)) : Rd d → ℂ) x = (g x : ℂ) := fun x => by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]; rfl
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Rd d))
    Real.continuous_fourierChar continuous_inner ((𝓕⁻ φ).integrable (μ := volume)) hh
  calc ∫ x, g x • h x = ∫ x, 𝓕 ((𝓕⁻ φ : 𝓢(Rd d, ℂ)) : Rd d → ℂ) x • h x := by
        congr with x; rw [key, Complex.real_smul, smul_eq_mul]
    _ = ∫ x, (𝓕⁻ φ) x • 𝓕 h x := by simp at hflip; simp only [smul_eq_mul]; exact hflip
    _ = 0 := by simp [h0]

/-- **Subgoal** (Theorem 2.6, T1.3b: Definition 2.4 in Mathlib's normalisation)
`𝓕 g_α(ξ) = (1 + 4π²|ξ|²)^{-α/2}`. -/
theorem fourier_ofReal_besselKernel {d : ℕ} {α : ℝ} (hα : 0 < α) (ξ : Rd d) :
    𝓕 (fun x => (besselKernel d α x : ℂ)) ξ =
      (((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-(α / 2)) : ℝ) : ℂ) := by
  rw [← besselKernel.fourier_eq hα ξ, Real.fourier_eq']
  congr 1 with x
  rw [smul_eq_mul]; push_cast; ring_nf

/-- **Subgoal** (Theorem 2.6, T1.3c: the convolution integral `∫ g_α(x - y) g_β(y) dy` is the
Mathlib convolution `g_β ⋆ g_α`). -/
theorem ofReal_besselKernel_conv_eq {d : ℕ} {α β : ℝ} :
    (fun x => (((∫ y, besselKernel d α (x - y) * besselKernel d β y) : ℝ) : ℂ)) =
      convolution (fun x => (besselKernel d β x : ℂ)) (fun x => (besselKernel d α x : ℂ))
        (ContinuousLinearMap.mul ℂ ℂ) volume := by
  ext x
  rw [convolution_def, ← integral_complex_ofReal]
  congr 1 with y
  simp [mul_comm]

/-- **Subgoal** (Theorem 2.6, T1.3: the semigroup law `g_α ⋆ g_β = g_{α+β}` a.e.). -/
theorem besselKernel_conv {d : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (fun x => ∫ y, besselKernel d α (x - y) * besselKernel d β y) =ᵐ[volume]
      besselKernel d (α + β) := by
  set F := convolution (fun x => (besselKernel d β x : ℂ)) (fun x => (besselKernel d α x : ℂ))
    (ContinuousLinearMap.mul ℂ ℂ) volume with hF_def
  have hiα : Integrable (fun x => (besselKernel d α x : ℂ)) := (besselKernel.integrable hα).ofReal
  have hiβ : Integrable (fun x => (besselKernel d β x : ℂ)) := (besselKernel.integrable hβ).ofReal
  have hiαβ : Integrable (fun x => (besselKernel d (α + β) x : ℂ)) :=
    (besselKernel.integrable (add_pos hα hβ)).ofReal
  have hF : Integrable F := hiβ.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hiα
  have h0 : ∀ ξ, 𝓕 (F - fun x => (besselKernel d (α + β) x : ℂ)) ξ = 0 := fun ξ => by
    rw [Real.fourier_eq]
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hF)
      ((Real.fourierIntegral_convergent_iff ξ).2 hiαβ), ← Real.fourier_eq, ← Real.fourier_eq,
      hF_def, Real.fourier_mul_convolution_eq hiβ hiα, fourier_ofReal_besselKernel hβ,
      fourier_ofReal_besselKernel hα, fourier_ofReal_besselKernel (add_pos hα hβ),
      ← Complex.ofReal_mul, ← Real.rpow_add (by positivity), sub_eq_zero]
    congr 2; ring
  filter_upwards [ae_eq_zero_of_fourier_eq_zero (hF.sub hiαβ) h0] with x hx
  have h1 : F x = (besselKernel d (α + β) x : ℂ) := sub_eq_zero.1 hx
  rw [hF_def, ← ofReal_besselKernel_conv_eq] at h1
  exact Complex.ofReal_injective h1

/-- **Subgoal** (Theorem 2.6, T1.4a: for `α ≠ 0` the potential `g_α ⋆ f` is Mathlib's convolution
`g_α ⋆[mul] f`). -/
theorem potential_eq_convolution {d : ℕ} {α : ℝ} (hα : α ≠ 0) (f : Rd d → ℝ) :
    BesselSpace.potential d α f =
      convolution (besselKernel d α) f (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext x
  rw [convolution_mul_swap]
  simp only [BesselSpace.potential, hα, ite_false]

/-- **Subgoal** (Theorem 2.6, T1.4b: `K ⋆ F` exists a.e. for `K ∈ L¹`, `F ∈ L^p`, `p ≥ 1`, by
Young's inequality `‖ |K| ⋆ |F| ‖_p ≤ ‖K‖_1 ‖F‖_p`). -/
theorem ae_convolutionExistsAt_of_memLp {d : ℕ} {K F : Rd d → ℝ} (hK : Integrable K)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hF : MemLp F p) :
    ∀ᵐ x, ConvolutionExistsAt K F x (ContinuousLinearMap.mul ℝ ℝ) volume := by
  have hKm : AEMeasurable (fun z => ‖K z‖ₑ) := hK.aestronglyMeasurable.enorm
  have hFm : AEMeasurable (fun y => ‖F y‖ₑ) := hF.aestronglyMeasurable.enorm
  have hKi : ∫⁻ z, ‖K z‖ₑ < ∞ := hK.2
  have hfin : ∀ᵐ x, ∫⁻ y, ‖K (x - y)‖ₑ * ‖F y‖ₑ < ∞ := by
    by_cases htop : p = ∞
    · subst htop
      have hC : eLpNormEssSup F volume < ∞ := by
        have := memLp_iff.1 hF; rwa [eLpNorm_exponent_top hF.aestronglyMeasurable] at this
      exact Eventually.of_forall fun x => lt_of_le_of_lt
        (BesselSpace.young.lintegral_conv_le_of_ae_le hKm ae_le_eLpNormEssSup x)
        (ENNReal.mul_lt_top hKi hC)
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      set q := p.toReal with hq_def
      have hq : 1 ≤ q := by
        have := ENNReal.toReal_mono htop hp; rwa [ENNReal.toReal_one] at this
      have hFq : ∫⁻ y, ‖F y‖ₑ ^ q < ∞ :=
        lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 htop (memLp_iff.1 hF)
      have hY := BesselSpace.young.lintegral_rpow_conv_le hq hKm hFm
      have hprod : AEMeasurable (Function.uncurry fun x y => ‖K (x - y)‖ₑ * ‖F y‖ₑ)
          ((volume : Measure (Rd d)).prod volume) :=
        (hKm.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_of_right_invariant volume volume)).mul
            (hFm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      have hmeas : AEMeasurable (fun x => (∫⁻ y, ‖K (x - y)‖ₑ * ‖F y‖ₑ) ^ q) :=
        hprod.lintegral_prod_right'.pow_const q
      have hlt := ae_lt_top' hmeas (lt_of_le_of_lt hY (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by linarith) hKi.ne) hFq)).ne
      filter_upwards [hlt] with x hx
      exact (ENNReal.rpow_lt_top_iff_of_pos (by linarith)).1 hx
  filter_upwards [hfin] with x hx
  rw [convolutionExistsAt_iff_integrable_swap]
  simp only [ContinuousLinearMap.mul_apply']
  refine ⟨(hK.aestronglyMeasurable.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_sub_left volume x)).mul hF.aestronglyMeasurable, ?_⟩
  show ∫⁻ t, ‖K (x - t) * F t‖ₑ < ∞
  simpa only [enorm_mul] using hx

/-- **Subgoal** (Theorem 2.6, T1.4: `g_α ⋆ (g_β ⋆ f) = g_{α+β} ⋆ f` for `f ∈ L^p`, `p ≥ 1`). -/
theorem potential_potential {d : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : Rd d → ℝ} (hf : MemLp f p) :
    BesselSpace.potential d α (BesselSpace.potential d β f) =ᵐ[volume]
      BesselSpace.potential d (α + β) f := by
  set M := ContinuousLinearMap.mul ℝ ℝ with hM
  have hαβ := add_pos hα hβ
  have hKα := besselKernel.integrable (d := d) hα
  have hKβ := besselKernel.integrable (d := d) hβ
  have hFβ : MemLp (convolution (fun x => ‖besselKernel d β x‖) (fun x => ‖f x‖) M volume) p := by
    have he : convolution (fun x => ‖besselKernel d β x‖) (fun x => ‖f x‖) M volume =
        BesselSpace.potential d β (fun x => ‖f x‖) := by
      rw [potential_eq_convolution hβ.ne']
      congr 1
      funext x
      exact Real.norm_of_nonneg (besselKernel.nonneg hβ x)
    rw [he]
    exact memLp_iff.2 (
      (BesselSpace.eLpNorm_potential_le hβ hp hf.norm).trans_lt (ENNReal.mul_lt_top
        (memLp_one_iff_integrable.2 hKβ).eLpNorm_lt_top hf.norm.eLpNorm_lt_top))
  have hconv : convolution (besselKernel d α) (besselKernel d β) M volume =ᵐ[volume]
      besselKernel d (α + β) := by
    have : convolution (besselKernel d α) (besselKernel d β) M volume =
        fun x => ∫ y, besselKernel d α (x - y) * besselKernel d β y := by
      funext x; exact convolution_mul_swap
    rw [this]; exact besselKernel_conv hα hβ
  have hcongr :
      convolution (convolution (besselKernel d α) (besselKernel d β) M volume) f M volume =
      convolution (besselKernel d (α + β)) f M volume :=
    convolution_congr M hconv (EventuallyEq.refl _ _)
  rw [potential_eq_convolution hβ.ne', potential_eq_convolution hα.ne',
    potential_eq_convolution hαβ.ne', ← hcongr]
  filter_upwards [ae_convolutionExistsAt_of_memLp hKα.norm hp hFβ] with x hx
  exact (convolution_assoc (L := M) (L₂ := M) (L₃ := M) (L₄ := M)
    (fun a b c => by simp [M, mul_assoc]) hKα.aestronglyMeasurable hKβ.aestronglyMeasurable
    hf.aestronglyMeasurable (hKα.ae_convolution_exists M hKβ)
    (ae_convolutionExistsAt_of_memLp hKβ.norm hp hf.norm) hx).symm

/-- **Subgoal** (Theorem 2.6, T1.5a: Mathlib's `𝓕 g(ξ)` is `∫ e^{-2πi⟨x, ξ⟩} g(x) dx`). -/
theorem fourier_eq_integral_exp {d : ℕ} (g : Rd d → ℂ) (ξ : Rd d) :
    𝓕 g ξ = ∫ x, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * g x := by
  rw [Real.fourier_eq']
  congr 1 with x
  rw [smul_eq_mul]; push_cast; ring_nf

/-- **Subgoal** (Theorem 2.6, T1.5b: the complexified potential `g_α ⋆ f` is the complex
convolution `g_α ⋆[mul] f` (T1.4a)). -/
theorem ofReal_potential_eq_convolution {d : ℕ} {α : ℝ} (hα : α ≠ 0) (f : Rd d → ℝ) :
    (fun x => (BesselSpace.potential d α f x : ℂ)) =
      convolution (fun x => (besselKernel d α x : ℂ)) (fun x => (f x : ℂ))
        (ContinuousLinearMap.mul ℂ ℂ) volume := by
  ext x
  rw [potential_eq_convolution hα, convolution_def, convolution_def, ← integral_complex_ofReal]
  congr 1 with t
  simp

/-- **Subgoal** (Theorem 2.6, T1.5: the Fourier transform of `g_α ⋆ f` for `f ∈ L¹` is
`(1 + 4π²|ξ|²)^{-α/2} f̂`). -/
theorem fourier_potential {d : ℕ} {α : ℝ} (hα : 0 < α) {f : Rd d → ℝ} (hf : Integrable f)
    (ξ : Rd d) :
    ∫ x, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
        (BesselSpace.potential d α f x : ℂ) =
      (((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-(α / 2)) : ℝ) : ℂ) *
        ∫ x, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * (f x : ℂ) := by
  have hiK : Integrable (fun x => (besselKernel d α x : ℂ)) := (besselKernel.integrable hα).ofReal
  have hif : Integrable (fun x => (f x : ℂ)) := hf.ofReal
  have h1 := fourier_eq_integral_exp (fun x => (BesselSpace.potential d α f x : ℂ)) ξ
  have h2 := fourier_eq_integral_exp (fun x => (f x : ℂ)) ξ
  rw [← h1, ← h2, ofReal_potential_eq_convolution hα.ne', Real.fourier_mul_convolution_eq hiK hif,
    fourier_ofReal_besselKernel hα]

/-- **Subgoal** (Theorem 2.6, T4.2: Schwartz functions are dense in `L^p`, `1 ≤ p < ∞`). -/
theorem exists_schwartz_tendsto {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {f : Rd d → ℝ}
    (hf : MemLp f (ENNReal.ofReal p)) :
    ∃ φ : ℕ → SchwartzMap (Rd d) ℝ,
      Tendsto (fun n => eLpNorm (fun x => φ n x - f x) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hε : ∀ n : ℕ, 0 < (1 : ℝ) / (n + 1) := fun n => by positivity
  choose g hg₁ hg₂ hg₃ using fun n : ℕ =>
    hf.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top hp1 (hε n)
  refine ⟨fun n => (hg₁ n).toSchwartzMap (hg₂ n), ?_⟩
  have hle : ∀ n, eLpNorm (fun x => (hg₁ n).toSchwartzMap (hg₂ n) x - f x)
      (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (1 / (n + 1)) := by
    intro n
    have : (fun x => (hg₁ n).toSchwartzMap (hg₂ n) x - f x) = g n - f := rfl
    rw [this, eLpNorm_sub_comm]
    exact hg₃ n
  have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun n => zero_le) hle

/-- **Subgoal** (Theorem 2.6, T1.6a: linearity a.e.: `g_α ⋆ f - g_α ⋆ f' = g_α ⋆ (f - f')` a.e.
for `f, f' ∈ L^p`, `p ≥ 1` (T1.4b)). -/
theorem potential_sub_ae {d : ℕ} {α : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f f' : Rd d → ℝ} (hf : MemLp f p) (hf' : MemLp f' p) :
    (fun x => BesselSpace.potential d α f x - BesselSpace.potential d α f' x) =ᵐ[volume]
      BesselSpace.potential d α (fun x => f x - f' x) := by
  have hK := besselKernel.integrable (d := d) hα
  filter_upwards [ae_convolutionExistsAt_of_memLp hK hp hf,
    ae_convolutionExistsAt_of_memLp hK hp hf'] with x h1 h2
  rw [convolutionExistsAt_iff_integrable_swap] at h1 h2
  simp only [ContinuousLinearMap.mul_apply'] at h1 h2
  simp only [BesselSpace.potential, hα.ne', ite_false]
  rw [← integral_sub h1 h2]; congr 1 with y; ring

/-- **Subgoal** (Theorem 2.6, T1.6b: Fubini for Bessel potentials against `L^q`, `1/p + 1/q = 1`:
`∫ (g_α ⋆ f) χ = ∫ g_α(z) ∫ f(w) χ(w + z) dw dz` (Hölder bounds the inner integral)). -/
theorem integral_potential_mul_holder {d : ℕ} {α : ℝ} (hα : 0 < α) {p q : ℝ}
    (hpq : p.HolderConjugate q) {f χ : Rd d → ℝ} (hf : MemLp f (ENNReal.ofReal p))
    (hχ : MemLp χ (ENNReal.ofReal q)) :
    ∫ x, BesselSpace.potential d α f x * χ x =
      ∫ z, besselKernel d α z * ∫ w, f w * χ (w + z) := by
  set g := besselKernel d α with hgdef
  have hgi : Integrable g := besselKernel.integrable hα
  set G : Rd d → Rd d → ℝ := fun x z => g z * f (x - z) * χ x with hGdef
  have hrow : ∀ x, BesselSpace.potential d α f x * χ x = ∫ z, G x z := by
    intro x
    simp only [BesselSpace.potential, hα.ne', ite_false, hGdef]
    rw [← integral_mul_const]
    rw [← integral_sub_left_eq_self (fun z => g z * f (x - z) * χ x) (μ := volume) x]
    simp only [sub_sub_cancel]
    rfl
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hfI : ∫⁻ y, ‖f y‖ₑ ^ p < ∞ := by
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hf.eLpNorm_lt_top
    rwa [ENNReal.toReal_ofReal hp0.le] at this
  have hχI : ∫⁻ y, ‖χ y‖ₑ ^ q < ∞ := by
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top hχ.eLpNorm_lt_top
    rwa [ENNReal.toReal_ofReal hq0.le] at this
  set C : ℝ≥0∞ := (∫⁻ y, ‖f y‖ₑ ^ p) ^ (1 / p) * (∫⁻ y, ‖χ y‖ₑ ^ q) ^ (1 / q) with hCdef
  have hCt : C ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfI.ne).ne
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hχI.ne).ne
  have hinner : ∀ z, ∫⁻ x, ‖f (x - z)‖ₑ * ‖χ x‖ₑ ≤ C := by
    intro z
    have hfz : AEMeasurable (fun x => ‖f (x - z)‖ₑ) :=
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume z).quasiMeasurePreserving).enorm
    calc ∫⁻ x, ‖f (x - z)‖ₑ * ‖χ x‖ₑ
        ≤ (∫⁻ x, ‖f (x - z)‖ₑ ^ p) ^ (1 / p) * (∫⁻ x, ‖χ x‖ₑ ^ q) ^ (1 / q) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hfz hχ.aestronglyMeasurable.enorm
      _ = C := by
          rw [lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ ^ p) z]
  have hGm : AEStronglyMeasurable (Function.uncurry G) (volume.prod volume) :=
    ((hgi.aestronglyMeasurable.comp_snd).mul (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant volume volume))).mul
      (hχ.aestronglyMeasurable.comp_fst)
  have hGi : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine ⟨hGm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hGm.enorm]
    calc ∫⁻ z, ∫⁻ x, ‖Function.uncurry G (x, z)‖ₑ ≤ ∫⁻ z, ‖g z‖ₑ * C := by
          refine lintegral_mono fun z => ?_
          simp only [Function.uncurry_apply_pair, hGdef, enorm_mul]
          rw [show (fun x => ‖g z‖ₑ * ‖f (x - z)‖ₑ * ‖χ x‖ₑ) =
            fun x => ‖g z‖ₑ * (‖f (x - z)‖ₑ * ‖χ x‖ₑ) from funext fun x => mul_assoc _ _ _,
            lintegral_const_mul' _ _ enorm_ne_top]
          exact mul_le_mul_of_nonneg_left (hinner z) zero_le
      _ < ∞ := by
          rw [lintegral_mul_const' _ _ hCt]
          exact ENNReal.mul_lt_top hgi.2 hCt.lt_top
  simp_rw [hrow]
  rw [integral_integral_swap hGi]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [hGdef]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  congr 1
  rw [← integral_add_right_eq_self (fun x => f (x - z) * χ x) z]
  simp only [add_sub_cancel_right]

/-- **Subgoal** (Theorem 2.6, T1.6c: `g_α` is even, so `∫ (g_α ⋆ h) φ = ∫ h (g_α ⋆ φ)` for
`h ∈ L^p`, `1 < p`, and Schwartz `φ` (T1.6b twice)). -/
theorem integral_potential_mul_schwartz {d : ℕ} {α : ℝ} (hα : 0 < α) {p : ℝ} (hp : 1 < p)
    {h : Rd d → ℝ} (hh : MemLp h (ENNReal.ofReal p)) (φ : SchwartzMap (Rd d) ℝ) :
    ∫ x, BesselSpace.potential d α h x * φ x = ∫ x, h x * BesselSpace.potential d α φ x := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have hφ : MemLp φ (ENNReal.ofReal p.conjExponent) := φ.memLp _
  have hφp : MemLp φ (ENNReal.ofReal p) := φ.memLp _
  have hgneg : ∀ z, besselKernel d α (-z) = besselKernel d α z := by
    intro z; simp [besselKernel, norm_neg]
  calc ∫ x, BesselSpace.potential d α h x * φ x
      = ∫ z, besselKernel d α z * ∫ w, h w * φ (w + z) :=
        integral_potential_mul_holder hα hpq hh hφ
    _ = ∫ z, besselKernel d α z * ∫ w, φ w * h (w + z) := by
        rw [← integral_neg_eq_self]
        congr 1 with z
        rw [hgneg]; congr 1
        rw [← integral_add_right_eq_self (fun w => h w * φ (w + -z)) z]
        simp only [add_neg_cancel_right, mul_comm]
    _ = ∫ x, BesselSpace.potential d α φ x * h x :=
        (integral_potential_mul_holder hα hpq.symm hφ (by simpa using hh)).symm
    _ = ∫ x, h x * BesselSpace.potential d α φ x := by simp_rw [mul_comm]

/-- **Subgoal** (Theorem 2.6, T1.6d: every Schwartz `ψ` is `g_α ⋆ φ` with `φ` Schwartz:
`φ := Re 𝓕⁻¹((1 + 4π²|ξ|²)^{α/2} ψ̂)` (T1.5 multiplier, Fourier inversion)). -/
theorem exists_schwartz_potential_eq {d : ℕ} {α : ℝ} (hα : 0 < α)
    (ψ : SchwartzMap (Rd d) ℝ) :
    ∃ φ : SchwartzMap (Rd d) ℝ, ∀ x, BesselSpace.potential d α φ x = ψ x := by
  set m : Rd d → ℝ := fun ξ => (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (α / 2) with hm_def
  have hm : m.HasTemperateGrowth := by
    have h1 := Function.hasTemperateGrowth_one_add_norm_sq_rpow (Rd d) (α / 2)
    have h2 : (fun ξ : Rd d => (2 * Real.pi) • ξ).HasTemperateGrowth := by fun_prop
    convert h1.comp h2 using 1
    funext ξ
    simp only [Function.comp, m, norm_smul, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
    ring_nf
  set ψc : SchwartzMap (Rd d) ℂ := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ
  set φc : SchwartzMap (Rd d) ℂ := SchwartzMap.fourierMultiplierCLM ℂ m ψc
  refine ⟨SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM φc, fun x => ?_⟩
  set gc := fun x => (besselKernel d α x : ℂ)
  have hgc : Integrable gc := (besselKernel.integrable hα).ofReal
  set u := convolution gc (⇑φc) (ContinuousLinearMap.mul ℂ ℂ) volume
  have hbd : ∀ y, ‖φc y‖ ≤ SchwartzMap.seminorm ℝ 0 0 φc := SchwartzMap.norm_le_seminorm ℝ φc
  have hu_cont : Continuous u :=
    BddAbove.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ)
      ⟨_, by rintro _ ⟨y, rfl⟩; exact hbd y⟩ hgc φc.continuous
  have hu_int : Integrable u :=
    hgc.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) φc.integrable
  have hF : ∀ ξ, 𝓕 u ξ = 𝓕 (⇑ψc) ξ := by
    intro ξ
    rw [Real.fourier_mul_convolution_eq hgc φc.integrable, fourier_ofReal_besselKernel hα]
    have : 𝓕 (⇑φc) ξ = (m ξ : ℂ) * 𝓕 (⇑ψc) ξ := by
      rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
      simp only [φc, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
        SchwartzMap.smulLeftCLM_apply_apply hm, Complex.real_smul]
    have hpos : 0 < 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
    rw [this, ← mul_assoc, ← Complex.ofReal_mul, hm_def, ← Real.rpow_add hpos, neg_add_cancel,
      Real.rpow_zero, Complex.ofReal_one, one_mul]
  have hψF : Integrable (𝓕 (⇑ψc)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 ψc).integrable
  have hu_eq : u = ⇑ψc := by
    rw [← hu_cont.fourierInv_fourier_eq hu_int (by rw [funext hF]; exact hψF), funext hF,
      ψc.continuous.fourierInv_fourier_eq ψc.integrable hψF]
  have hx := congrFun hu_eq x
  have hI : Integrable (fun y => gc (x - y) * φc y) := by
    have := (hgc.comp_sub_left x).bdd_mul (c := SchwartzMap.seminorm ℝ 0 0 φc)
      φc.continuous.aestronglyMeasurable (Eventually.of_forall hbd)
    simpa only [mul_comm] using this
  simp only [BesselSpace.potential, hα.ne', ite_false, SchwartzMap.postcompCLM_apply,
    Complex.reCLM_apply]
  calc ∫ y, besselKernel d α (x - y) * (φc y).re = (∫ y, gc (x - y) * φc y).re := by
        rw [show (∫ y, gc (x - y) * φc y).re = ∫ y, (gc (x - y) * φc y).re from
          (integral_re hI).symm]
        congr 1 with y; simp [gc]
    _ = (u x).re := by rw [show u x = ∫ y, gc (x - y) * φc y from convolution_mul_swap]
    _ = ψ x := by rw [hx]; simp [ψc]

/-- **Subgoal** (Theorem 2.6, T1.6: `f ↦ g_α ⋆ f` is injective on `L^p`, `1 < p < ∞` (pairing
with Schwartz functions and Fourier inversion)). -/
theorem potential_injective {d : ℕ} {α : ℝ} (hα : 0 < α) {p : ℝ} (hp : 1 < p)
    {f f' : Rd d → ℝ} (hf : MemLp f (ENNReal.ofReal p)) (hf' : MemLp f' (ENNReal.ofReal p))
    (h : BesselSpace.potential d α f =ᵐ[volume] BesselSpace.potential d α f') :
    f =ᵐ[volume] f' := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  set k := fun x => f x - f' x with hk
  have hkp : MemLp k (ENNReal.ofReal p) := hf.sub hf'
  have hk0 : BesselSpace.potential d α k =ᵐ[volume] 0 := by
    filter_upwards [potential_sub_ae hα hp1 hf hf', h] with x hx hx'
    rw [← hx, hx', sub_self, Pi.zero_apply]
  have hzero : k =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hkp.locallyIntegrable hp1) ?_
    intro χ hχ hχc
    obtain ⟨φ, hφ⟩ := exists_schwartz_potential_eq hα (hχc.toSchwartzMap hχ)
    have e : (fun x => χ x • k x) = fun x => k x * BesselSpace.potential d α φ x := by
      funext x; rw [hφ, smul_eq_mul, mul_comm]; rfl
    rw [e, ← integral_potential_mul_schwartz hα hp hkp φ]
    rw [integral_congr_ae (hk0.mono fun x hx => by rw [hx, Pi.zero_apply, zero_mul])]
    simp
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.1 hx

/-- **Subgoal** (Theorem 2.6, T1.7: `‖g_α ⋆ f‖_{𝓛^p_α} = ‖f‖_p` (T1.6)). -/
theorem norm_potential {d : ℕ} {α : ℝ} (hα : 0 < α) {p : ℝ} (hp : 1 < p) {f : Rd d → ℝ}
    (hf : MemLp f (ENNReal.ofReal p)) {F : Rd d → ℝ}
    (hF : F =ᵐ[volume] BesselSpace.potential d α f) :
    BesselSpace.norm α (ENNReal.ofReal p) F = eLpNorm f (ENNReal.ofReal p) volume := by
  refine le_antisymm (iInf_le_of_le f (iInf_le_of_le hf (iInf_le_of_le hF le_rfl))) ?_
  refine le_iInf fun g => le_iInf fun hg => le_iInf fun hgF => ?_
  exact (eLpNorm_congr_ae (potential_injective hα hp hf hg (hF.symm.trans hgF))).le

/-! ### T2. Riesz transforms -/

/-- **Subgoal** (Theorem 2.6, T2.1a: `y_j / |y|^r = y_j · (|y|²)^{-r/2}`, a form that is
differentiable away from `0`). -/
theorem rieszKernel_eq_mul {d : ℕ} (j : Fin d) (r : ℝ) :
    (fun z : Rd d => Rd.coord j z / ‖z‖ ^ r) =
      fun z => Rd.coord j z * (‖z‖ ^ 2) ^ (-r / 2) := by
  funext z
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
    show ((2 : ℕ) : ℝ) * (-r / 2) = -r by push_cast; ring, Real.rpow_neg (norm_nonneg _),
    div_eq_mul_inv]

/-- **Subgoal** (Theorem 2.6, T2.1b: the derivative of `y_j / |y|^r` at `y ≠ 0`, by the
product and chain rules (T2.1a)). -/
theorem hasFDerivAt_rieszKernel {d : ℕ} (j : Fin d) (r : ℝ) {y : Rd d} (hy : y ≠ 0) :
    HasFDerivAt (fun z : Rd d => Rd.coord j z / ‖z‖ ^ r)
      (Rd.coord j y • ((-r / 2 * (‖y‖ ^ 2) ^ (-r / 2 - 1)) • ((2 : ℝ) • innerSL ℝ y)) +
        (‖y‖ ^ 2) ^ (-r / 2) • innerSL ℝ (Rd.basisVec j)) y := by
  have hu : HasFDerivAt (Rd.coord j) (innerSL ℝ (Rd.basisVec j)) y := by
    have := (innerSL ℝ (Rd.basisVec j)).hasFDerivAt (x := y)
    convert this using 1
    funext z; simp [Rd.coord, real_inner_comm]
  have hsq : HasFDerivAt (fun z : Rd d => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
    have := (hasFDerivAt_id y).norm_sq
    rw [← Nat.cast_smul_eq_nsmul ℝ] at this
    simpa using this
  have hv := hsq.rpow_const (p := -r / 2) (Or.inl (by positivity))
  rw [rieszKernel_eq_mul]
  exact hu.fun_mul hv

/-- **Subgoal** (Theorem 2.6, T2.1: the Riesz kernel `K_j(y) = c_d y_j/|y|^{d+1}` is a
Calderón–Zygmund kernel: `|K_j(y)| ≤ C |y|^{-d}`, `|∇K_j(y)| ≤ C |y|^{-d-1}`). -/
theorem rieszKernel_bounds {d : ℕ} (hd : 0 < d) (j : Fin d) :
    ∃ C : ℝ, ∀ y : Rd d, y ≠ 0 →
      |Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1)| ≤ C * ‖y‖ ^ (-(d : ℝ)) ∧
      ‖fderiv ℝ (fun z : Rd d => Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1)) y‖ ≤
        C * ‖y‖ ^ (-(d : ℝ) - 1) := by
  set b := Rd.basisVec j
  set r : ℝ := (d : ℝ) + 1 with hr
  have hr0 : 0 ≤ r := by positivity
  refine ⟨‖b‖ * (r + 1), fun y hy => ?_⟩
  have ht : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hB : 0 ≤ ‖b‖ := norm_nonneg _
  have hcoord : |Rd.coord j y| ≤ ‖b‖ * ‖y‖ := by
    unfold Rd.coord; rw [mul_comm]; exact abs_real_inner_le_norm _ _
  have hBle : ‖b‖ ≤ ‖b‖ * (r + 1) := le_mul_of_one_le_right hB (by linarith)
  constructor
  · rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos ht _), div_le_iff₀ (Real.rpow_pos_of_pos ht _)]
    have he : ‖y‖ = ‖y‖ ^ (-(d : ℝ)) * ‖y‖ ^ r := by
      rw [← Real.rpow_add ht, hr, show -(d : ℝ) + (d + 1) = 1 by ring, Real.rpow_one]
    calc |Rd.coord j y| ≤ ‖b‖ * ‖y‖ := hcoord
      _ = ‖b‖ * ‖y‖ ^ (-(d : ℝ)) * ‖y‖ ^ r := by rw [mul_assoc, ← he]
      _ ≤ ‖b‖ * (r + 1) * ‖y‖ ^ (-(d : ℝ)) * ‖y‖ ^ r := by gcongr
  · rw [(hasFDerivAt_rieszKernel j r hy).fderiv]
    set s := ‖y‖ ^ (-r) with hs
    have hsq : ∀ a : ℝ, (‖y‖ ^ 2) ^ a = ‖y‖ ^ (2 * a) := fun a => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    have h1 : (‖y‖ ^ 2) ^ (-r / 2 - 1) = s / ‖y‖ ^ 2 := by
      rw [hsq, show 2 * (-r / 2 - 1) = -r - 2 by ring, Real.rpow_sub ht, Real.rpow_two]
    have h2 : (‖y‖ ^ 2) ^ (-r / 2) = s := by
      rw [hsq, show 2 * (-r / 2) = -r by ring]
    have hs0 : 0 ≤ s := by positivity
    rw [h1, h2]
    calc _ ≤ ‖Rd.coord j y • ((-r / 2 * (s / ‖y‖ ^ 2)) • ((2 : ℝ) • innerSL ℝ y))‖ +
          ‖s • innerSL ℝ b‖ := norm_add_le _ _
      _ ≤ (‖b‖ * ‖y‖) * ((r / 2 * (s / ‖y‖ ^ 2)) * (2 * ‖y‖)) + s * ‖b‖ := by
          rw [norm_smul, norm_smul, norm_smul, norm_smul, innerSL_apply_norm, innerSL_apply_norm,
            Real.norm_of_nonneg hs0, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_two,
            show |-r / 2 * (s / ‖y‖ ^ 2)| = r / 2 * (s / ‖y‖ ^ 2) by
              rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s / ‖y‖ ^ 2), abs_div, abs_neg,
                abs_of_nonneg hr0, abs_two]]
          gcongr
      _ = ‖b‖ * (r + 1) * s := by field_simp
      _ = ‖b‖ * (r + 1) * ‖y‖ ^ (-(d : ℝ) - 1) := by rw [hs, hr]; ring_nf

/-- **Subgoal** (Theorem 2.6, T2.2a: the Riesz kernel is odd, `K_j(-y) = -K_j(y)`). -/
theorem rieszKernel_neg {d : ℕ} (j : Fin d) (y : Rd d) :
    Rd.coord j (-y) / ‖-y‖ ^ ((d : ℝ) + 1) = -(Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1)) := by
  simp [Rd.coord, inner_neg_left, neg_div]

/-- **Subgoal** (Theorem 2.6, T2.2b: a Schwartz function is Lipschitz with constant its
`(0, 1)` seminorm). -/
theorem schwartz_norm_sub_le {d : ℕ} (f : SchwartzMap (Rd d) ℝ) (a b : Rd d) :
    ‖f a - f b‖ ≤ SchwartzMap.seminorm ℝ 0 1 f * ‖a - b‖ := by
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => f.differentiableAt) (fun x _ => ?_) (mem_univ b) (mem_univ a)
  have := SchwartzMap.le_seminorm ℝ 0 1 f x
  rwa [pow_zero, one_mul, norm_iteratedFDeriv_one] at this

/-- **Subgoal** (Theorem 2.6, T2.2c: the Riesz kernel `y_j / |y|^{d+1}` is measurable). -/
theorem measurable_rieszKernel {d : ℕ} (j : Fin d) :
    Measurable fun y : Rd d => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) :=
  (continuous_id.inner continuous_const).measurable.div (measurable_norm.pow_const _)

/-- **Subgoal** (Theorem 2.6, T2.2d: the odd part `K_j(y) (f(x - y) - f(x + y)) / 2` is integrable
on `ℝ^d`: `O(|y|^{1-d})` near `0` (T2.1, T2.2b) and `O(|f(x ∓ y)|)` away from `0`). -/
theorem integrable_rieszOdd {d : ℕ} (hd : 0 < d) (j : Fin d) (f : SchwartzMap (Rd d) ℝ) (x : Rd d) :
    Integrable fun y : Rd d =>
      Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * ((f (x - y) - f (x + y)) / 2) := by
  obtain ⟨C, hC⟩ := rieszKernel_bounds hd j
  set K := fun y : Rd d => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1)
  set M := SchwartzMap.seminorm ℝ 0 1 f
  have hK0 : K 0 = 0 := by simp [K, Rd.coord]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hC0 : 0 ≤ C := by
    obtain ⟨y, hy⟩ : ∃ y : Rd d, y ≠ 0 := exists_ne 0
    have h := (hC y hy).1
    have : 0 < ‖y‖ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (norm_pos_iff.2 hy) _
    nlinarith [abs_nonneg (K y)]
  have hmeas : AEStronglyMeasurable (fun y : Rd d => K y * ((f (x - y) - f (x + y)) / 2)) volume :=
    ((measurable_rieszKernel j).mul (((f.continuous.comp (continuous_const.sub continuous_id)).sub
      (f.continuous.comp (continuous_const.add continuous_id))).div_const 2).measurable)
      |>.aestronglyMeasurable
  have hfin : (Module.finrank ℝ (Rd d) : ℝ) = d := by simp
  have hball : IntegrableOn (fun y : Rd d => K y * ((f (x - y) - f (x + y)) / 2))
      (Metric.ball 0 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := C * M) (α := (d : ℝ) - 1) (by simp; omega)
      (by rw [hfin]; linarith) (Eventually.of_forall fun y => ?_) hmeas
    by_cases hy : y = 0
    · subst hy; simp only [hK0, zero_mul, norm_zero]; positivity
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hL : ‖f (x - y) - f (x + y)‖ ≤ M * (2 * ‖y‖) := by
      refine (schwartz_norm_sub_le f _ _).trans (le_of_eq ?_)
      rw [show x - y - (x + y) = (-2 : ℝ) • y by module, norm_smul]; norm_num; exact Or.inl rfl
    rw [Real.norm_eq_abs] at hL
    rw [norm_mul, Real.norm_eq_abs (K y), Real.norm_eq_abs,
      abs_div (f (x - y) - f (x + y)) 2, abs_two]
    calc |K y| * (|f (x - y) - f (x + y)| / 2) ≤ (C * ‖y‖ ^ (-(d : ℝ))) * (M * ‖y‖) := by
          gcongr
          · exact (hC y hy).1
          · linarith
      _ = C * M * ‖y‖ ^ (-((d : ℝ) - 1)) := by
          rw [show -((d : ℝ) - 1) = -(d : ℝ) + 1 by ring, Real.rpow_add_one hy0.ne']; ring
  have hfar : IntegrableOn (fun y : Rd d => K y * ((f (x - y) - f (x + y)) / 2))
      (Metric.ball 0 1)ᶜ volume := by
    have hg : Integrable (fun y : Rd d => (f (x - y) - f (x + y)) / 2) volume :=
      (((f.integrable (μ := volume)).comp_sub_left x).sub
        ((f.integrable (μ := volume)).comp_add_left x)).div_const 2
    refine (hg.restrict).bdd_mul (c := C)
      (measurable_rieszKernel j).aestronglyMeasurable.restrict ?_
    refine (ae_restrict_mem measurableSet_ball.compl).mono fun y hy => ?_
    have hy1 : 1 ≤ ‖y‖ := by simpa using hy
    have hy : y ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le one_pos hy1)
    rw [Real.norm_eq_abs]
    refine (hC y hy).1.trans ?_
    have : ‖y‖ ^ (-(d : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1 (by simp)
    nlinarith
  have := hball.union hfar
  rwa [union_compl_self, integrableOn_univ] at this

/-- **Subgoal** (Theorem 2.6, T2.2e: cancellation: by oddness (T2.2a), the truncated integral
equals the truncated integral of the odd part). -/
theorem setIntegral_rieszTruncation_eq_half {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f : SchwartzMap (Rd d) ℝ)
    (x : Rd d) {ε : ℝ} (hε : 0 < ε) :
    ∫ y in {y : Rd d | ε ≤ ‖y‖}, Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * f (x - y) =
      ∫ y in {y : Rd d | ε ≤ ‖y‖},
        Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * ((f (x - y) - f (x + y)) / 2) := by
  obtain ⟨C, hC⟩ := rieszKernel_bounds hd j
  set K := fun y : Rd d => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) with hK
  set S := {y : Rd d | ε ≤ ‖y‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hKb : ∀ᵐ y ∂(volume.restrict S), ‖K y‖ ≤ C * ε ^ (-(d : ℝ)) := by
    refine (ae_restrict_mem hS).mono fun y hy => ?_
    have hy' : ε ≤ ‖y‖ := hy
    have hy0 : y ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hε hy')
    rw [Real.norm_eq_abs]
    refine (hC y hy0).1.trans ?_
    have hC0 : 0 ≤ C := by
      have := (hC y hy0).1
      have : 0 < ‖y‖ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (norm_pos_iff.2 hy0) _
      nlinarith [abs_nonneg (K y)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hε hy' (neg_nonpos.2 (Nat.cast_nonneg d))) hC0
  have I1 : IntegrableOn (fun y => K y * f (x - y)) S :=
    ((f.integrable (μ := volume)).comp_sub_left x).restrict.bdd_mul
      (measurable_rieszKernel j).aestronglyMeasurable.restrict hKb
  have I2 : IntegrableOn (fun y => K y * f (x + y)) S :=
    ((f.integrable (μ := volume)).comp_add_left x).restrict.bdd_mul
      (measurable_rieszKernel j).aestronglyMeasurable.restrict hKb
  have hsym : ∫ y in S, K y * f (x + y) = -∫ y in S, K y * f (x - y) := by
    rw [← integral_indicator hS, ← integral_indicator hS, ← integral_neg,
      ← integral_neg_eq_self (fun y => S.indicator (fun y => K y * f (x + y)) y) volume]
    congr 1 with y
    have hmem : (-y ∈ S) ↔ (y ∈ S) := by simp only [S, mem_ofPred_eq, norm_neg]
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, indicator_of_mem (hmem.2 hy)]
      simp only [hK, rieszKernel_neg, ← sub_eq_add_neg]; ring
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (hmem.1 h)), neg_zero]
  have e : (fun y => K y * ((f (x - y) - f (x + y)) / 2)) =
      fun y => (K y * f (x - y) - K y * f (x + y)) / 2 := by funext y; ring
  rw [e, integral_div, integral_sub I1 I2, hsym]; ring

/-- **Subgoal** (Theorem 2.6, T2.2: cancellation: the Riesz kernel has mean zero on spheres, so
the truncated integrals of a Schwartz function converge (the principal value exists)). -/
theorem tendsto_rieszTruncation {d : ℕ} (hd : 0 < d) (j : Fin d) (f : SchwartzMap (Rd d) ℝ)
    (x : Rd d) :
    ∃ L : ℝ, Tendsto (fun ε => Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
      ∫ y in {y : Rd d | ε ≤ ‖y‖}, Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * f (x - y))
      (𝓝[>] 0) (𝓝 L) := by
  set g := fun y : Rd d => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * ((f (x - y) - f (x + y)) / 2)
  have hg := integrable_rieszOdd hd j f x
  refine ⟨Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) * ∫ y, g y, ?_⟩
  refine Tendsto.const_mul _ ?_
  have hS : ∀ ε : ℝ, MeasurableSet {y : Rd d | ε ≤ ‖y‖} := fun ε =>
    measurableSet_le measurable_const measurable_norm
  have hlim : Tendsto (fun ε : ℝ => ∫ y, {y : Rd d | ε ≤ ‖y‖}.indicator g y) (𝓝[>] 0)
      (𝓝 (∫ y, g y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖g y‖)
      (Eventually.of_forall fun ε => hg.aestronglyMeasurable.indicator (hS ε))
      (Eventually.of_forall fun ε => Eventually.of_forall fun y => norm_indicator_le_norm_self _ _)
      hg.norm (Eventually.of_forall fun y => ?_)
    by_cases hy : y = 0
    · subst hy
      have h0 : g 0 = 0 := by simp [g, Rd.coord]
      have : ∀ ε : ℝ, {y : Rd d | ε ≤ ‖y‖}.indicator g 0 = 0 := fun ε => by
        by_cases h : (0 : Rd d) ∈ {y : Rd d | ε ≤ ‖y‖}
        · rw [indicator_of_mem h, h0]
        · rw [indicator_of_notMem h]
      simp only [this, h0]; exact tendsto_const_nhds
    · have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hy0] with ε hε
      rw [indicator_of_mem (show ε ≤ ‖y‖ from hε.2.le)]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [integral_indicator (hS ε), setIntegral_rieszTruncation_eq_half hd j f x hε]

/-- **Subgoal** (Theorem 2.6, T2.3a: the principal value equals `c_d ∫ K_j(y) (f(x - y) -
f(x + y)) / 2 dy`, the limit of the truncations (T2.2e, dominated convergence)). -/
theorem rieszTransform_eq_odd {d : ℕ} (hd : 0 < d) (j : Fin d) (f : SchwartzMap (Rd d) ℝ)
    (x : Rd d) :
    rieszTransform d j f x = Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
      ∫ y, Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * ((f (x - y) - f (x + y)) / 2) := by
  set g := fun y : Rd d => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * ((f (x - y) - f (x + y)) / 2)
  have hg := integrable_rieszOdd hd j f x
  refine Tendsto.limUnder_eq (Tendsto.const_mul _ ?_)
  have hS : ∀ ε : ℝ, MeasurableSet {y : Rd d | ε ≤ ‖y‖} := fun ε =>
    measurableSet_le measurable_const measurable_norm
  have hlim : Tendsto (fun ε : ℝ => ∫ y, {y : Rd d | ε ≤ ‖y‖}.indicator g y) (𝓝[>] 0)
      (𝓝 (∫ y, g y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖g y‖)
      (Eventually.of_forall fun ε => hg.aestronglyMeasurable.indicator (hS ε))
      (Eventually.of_forall fun ε => Eventually.of_forall fun y => norm_indicator_le_norm_self _ _)
      hg.norm (Eventually.of_forall fun y => ?_)
    by_cases hy : y = 0
    · subst hy
      have h0 : g 0 = 0 := by simp [g, Rd.coord]
      have : ∀ ε : ℝ, {y : Rd d | ε ≤ ‖y‖}.indicator g 0 = 0 := fun ε => by
        by_cases h : (0 : Rd d) ∈ {y : Rd d | ε ≤ ‖y‖}
        · rw [indicator_of_mem h, h0]
        · rw [indicator_of_notMem h]
      simp only [this, h0]; exact tendsto_const_nhds
    · have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hy0] with ε hε
      rw [indicator_of_mem (show ε ≤ ‖y‖ from hε.2.le)]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [integral_indicator (hS ε), setIntegral_rieszTruncation_eq_half hd j f x hε]

/-- **Subgoal** (Theorem 2.6, T2.3b: uniform-in-`x` bound on the odd part: `≤ C M |y|^{1-d}` on the
unit ball (T2.1, T2.2b) plus `C (|f(x - y)| + |f(x + y)|)`). -/
theorem norm_rieszOdd_le {d : ℕ} (hd : 0 < d) (j : Fin d) (f : SchwartzMap (Rd d) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Rd d,
      ‖Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * ((f (x - y) - f (x + y)) / 2)‖ ≤
        (Metric.ball (0 : Rd d) 1).indicator
          (fun y => C * SchwartzMap.seminorm ℝ 0 1 f * ‖y‖ ^ (-((d : ℝ) - 1))) y +
        C * (‖f (x - y)‖ + ‖f (x + y)‖) := by
  obtain ⟨C, hC⟩ := rieszKernel_bounds hd j
  set K := fun y : Rd d => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1)
  set M := SchwartzMap.seminorm ℝ 0 1 f
  have hK0 : K 0 = 0 := by simp [K, Rd.coord]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hC0 : 0 ≤ C := by
    obtain ⟨y, hy⟩ : ∃ y : Rd d, y ≠ 0 := exists_ne 0
    have h := (hC y hy).1
    have : 0 < ‖y‖ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (norm_pos_iff.2 hy) _
    nlinarith [abs_nonneg (K y)]
  have hM : 0 ≤ M := apply_nonneg _ _
  refine ⟨C, hC0, fun x y => ?_⟩
  have hI : 0 ≤ (Metric.ball (0 : Rd d) 1).indicator
      (fun y => C * M * ‖y‖ ^ (-((d : ℝ) - 1))) y :=
    indicator_nonneg (fun _ _ => by positivity) _
  by_cases hy : y = 0
  · subst hy
    show ‖K 0 * _‖ ≤ _
    rw [hK0, zero_mul, norm_zero]; positivity
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  by_cases hb : y ∈ Metric.ball (0 : Rd d) 1
  · rw [indicator_of_mem hb]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hL : ‖f (x - y) - f (x + y)‖ ≤ M * (2 * ‖y‖) := by
      refine (schwartz_norm_sub_le f _ _).trans (le_of_eq ?_)
      rw [show x - y - (x + y) = (-2 : ℝ) • y by module, norm_smul]; norm_num; exact Or.inl rfl
    rw [Real.norm_eq_abs] at hL
    show ‖K y * _‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs (K y), Real.norm_eq_abs,
      abs_div (f (x - y) - f (x + y)) 2, abs_two]
    calc |K y| * (|f (x - y) - f (x + y)| / 2) ≤ (C * ‖y‖ ^ (-(d : ℝ))) * (M * ‖y‖) := by
          gcongr
          · exact (hC y hy).1
          · linarith
      _ = C * M * ‖y‖ ^ (-((d : ℝ) - 1)) := by
          rw [show -((d : ℝ) - 1) = -(d : ℝ) + 1 by ring, Real.rpow_add_one hy0.ne']; ring
  · rw [indicator_of_notMem hb, zero_add]
    have hy1 : 1 ≤ ‖y‖ := by simpa using hb
    have hK1 : ‖K y‖ ≤ C := by
      rw [Real.norm_eq_abs]
      refine (hC y hy).1.trans ?_
      have : ‖y‖ ^ (-(d : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1 (by simp)
      nlinarith
    show ‖K y * _‖ ≤ _
    rw [norm_mul]
    refine mul_le_mul hK1 ?_ (norm_nonneg _) hC0
    rw [norm_div, Real.norm_two]
    exact (div_le_self (norm_nonneg _) one_le_two).trans (norm_sub_le _ _)

/-- **Subgoal** (Theorem 2.6, T2.3c: `g(x) K_j(y) (f(x - y) - f(x + y)) / 2` is integrable on
`ℝ^d × ℝ^d` (T2.3b), so Fubini applies). -/
theorem integrable_prod_rieszOdd {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f g : SchwartzMap (Rd d) ℝ) :
    Integrable (fun p : Rd d × Rd d => g p.1 *
      (Rd.coord j p.2 / ‖p.2‖ ^ ((d : ℝ) + 1) * ((f (p.1 - p.2) - f (p.1 + p.2)) / 2)))
      (volume.prod volume) := by
  obtain ⟨C, hC0, hb⟩ := norm_rieszOdd_le hd j f
  set M := SchwartzMap.seminorm ℝ 0 1 f
  have hM : 0 ≤ M := apply_nonneg _ _
  have hfin : (Module.finrank ℝ (Rd d) : ℝ) = d := by simp
  set B := (Metric.ball (0 : Rd d) 1).indicator (fun y => C * M * ‖y‖ ^ (-((d : ℝ) - 1)))
  have hB : Integrable B := by
    rw [integrable_indicator_iff measurableSet_ball]
    refine integrableOn_ball_of_norm_le_rpow (C := C * M) (α := (d : ℝ) - 1) (by simp; omega)
      (by rw [hfin]; linarith) (Eventually.of_forall fun y => ?_)
      ((measurable_norm.pow_const _).const_mul _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (by positivity)]
  have hT1 : Integrable (fun p : Rd d × Rd d => ‖g p.1‖ * ‖f (p.1 - p.2)‖)
      (volume.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : Rd d × Rd d => ‖g p.1‖ * ‖f (p.1 - p.2)‖)
        (volume.prod volume) := ((g.continuous.comp continuous_fst).norm.mul
          (f.continuous.comp (continuous_fst.sub continuous_snd)).norm).aestronglyMeasurable
    refine (integrable_prod_iff hm).2 ⟨Eventually.of_forall fun x =>
      ((f.integrable (μ := volume)).comp_sub_left x).norm.const_mul ‖g x‖, ?_⟩
    have : (fun x => ∫ y, ‖‖g x‖ * ‖f (x - y)‖‖) = fun x => ‖g x‖ * ∫ y, ‖f y‖ := by
      funext x; simp_rw [norm_mul, norm_norm]
      rw [integral_const_mul, integral_sub_left_eq_self (fun y => ‖f y‖)]
    rw [this]; exact (g.integrable (μ := volume)).norm.mul_const _
  have hT2 : Integrable (fun p : Rd d × Rd d => ‖g p.1‖ * ‖f (p.1 + p.2)‖)
      (volume.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : Rd d × Rd d => ‖g p.1‖ * ‖f (p.1 + p.2)‖)
        (volume.prod volume) := ((g.continuous.comp continuous_fst).norm.mul
          (f.continuous.comp (continuous_fst.add continuous_snd)).norm).aestronglyMeasurable
    refine (integrable_prod_iff hm).2 ⟨Eventually.of_forall fun x =>
      ((f.integrable (μ := volume)).comp_add_left x).norm.const_mul ‖g x‖, ?_⟩
    have : (fun x => ∫ y, ‖‖g x‖ * ‖f (x + y)‖‖) = fun x => ‖g x‖ * ∫ y, ‖f y‖ := by
      funext x; simp_rw [norm_mul, norm_norm]
      rw [integral_const_mul, integral_add_left_eq_self (fun y => ‖f y‖)]
    rw [this]; exact (g.integrable (μ := volume)).norm.mul_const _
  have hgB : Integrable (fun p : Rd d × Rd d => ‖g p.1‖ * B p.2) (volume.prod volume) :=
    (g.integrable (μ := volume)).norm.mul_prod hB
  have hmeas : AEStronglyMeasurable (fun p : Rd d × Rd d => g p.1 *
      (Rd.coord j p.2 / ‖p.2‖ ^ ((d : ℝ) + 1) * ((f (p.1 - p.2) - f (p.1 + p.2)) / 2)))
      (volume.prod volume) :=
    ((g.continuous.measurable.comp measurable_fst).mul
      (((measurable_rieszKernel j).comp measurable_snd).mul
        (((f.continuous.comp (continuous_fst.sub continuous_snd)).sub
          (f.continuous.comp (continuous_fst.add continuous_snd))).div_const 2).measurable))
      |>.aestronglyMeasurable
  refine Integrable.mono' (hgB.add ((hT1.add hT2).const_mul C)) hmeas
    (Eventually.of_forall fun p => ?_)
  rw [norm_mul]
  calc ‖g p.1‖ * ‖Rd.coord j p.2 / ‖p.2‖ ^ ((d : ℝ) + 1) * ((f (p.1 - p.2) - f (p.1 + p.2)) / 2)‖
      ≤ ‖g p.1‖ * (B p.2 + C * (‖f (p.1 - p.2)‖ + ‖f (p.1 + p.2)‖)) :=
        mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _)
    _ = _ := by simp only [Pi.add_apply]; ring

/-- **Subgoal** (Theorem 2.6, T2.3d: translation invariance:
`∫ g(x) (f(x - y) - f(x + y)) / 2 dx = -∫ f(x) (g(x - y) - g(x + y)) / 2 dx`). -/
theorem integral_mul_odd_translate {d : ℕ} (f g : SchwartzMap (Rd d) ℝ) (y : Rd d) :
    ∫ x, g x * ((f (x - y) - f (x + y)) / 2) = -∫ x, f x * ((g (x - y) - g (x + y)) / 2) := by
  have I : ∀ (u v : SchwartzMap (Rd d) ℝ) (z : Rd d), Integrable (fun x => u x * v (x + z)) :=
    fun u v z => ((v.integrable (μ := volume)).comp_add_right z).bdd_mul
      (c := SchwartzMap.seminorm ℝ 0 0 u) u.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => SchwartzMap.norm_le_seminorm ℝ u x)
  have T : ∀ (u v : SchwartzMap (Rd d) ℝ) (z : Rd d),
      ∫ x, u x * v (x + z) = ∫ x, u (x - z) * v x := by
    intro u v z
    rw [← integral_sub_right_eq_self (fun x => u x * v (x + z)) z]
    simp only [sub_add_cancel]
  have e1 : (fun x => g x * ((f (x - y) - f (x + y)) / 2)) =
      fun x => (g x * f (x + -y) - g x * f (x + y)) / 2 := by
    funext x; rw [← sub_eq_add_neg]; ring
  have e2 : (fun x => f x * ((g (x - y) - g (x + y)) / 2)) =
      fun x => (f x * g (x + -y) - f x * g (x + y)) / 2 := by
    funext x; rw [← sub_eq_add_neg]; ring
  rw [e1, e2, integral_div, integral_div, integral_sub (I g f _) (I g f _),
    integral_sub (I f g _) (I f g _), T g f, T g f]
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  simp_rw [mul_comm (g _) (f _)]
  ring

/-- **Subgoal** (Theorem 2.6, T2.3: antisymmetry `∫ (R_j f) g = -∫ f (R_j g)` for Schwartz
`f, g`). -/
theorem integral_rieszTransform_mul {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f g : SchwartzMap (Rd d) ℝ) :
    ∫ x, rieszTransform d j f x * g x = -∫ x, f x * rieszTransform d j g x := by
  set c := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)
  set K := fun y : Rd d => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) with hK
  simp only [rieszTransform_eq_odd hd j]
  calc ∫ x, (c * ∫ y, K y * ((f (x - y) - f (x + y)) / 2)) * g x
      = c * ∫ x, ∫ y, g x * (K y * ((f (x - y) - f (x + y)) / 2)) := by
        rw [← integral_const_mul]; congr 1 with x; rw [integral_const_mul]; ring
    _ = c * ∫ y, ∫ x, g x * (K y * ((f (x - y) - f (x + y)) / 2)) := by
        rw [integral_integral_swap (integrable_prod_rieszOdd hd j f g)]
    _ = c * ∫ y, K y * ∫ x, g x * ((f (x - y) - f (x + y)) / 2) := by
        congr 1; congr 1 with y; rw [← integral_const_mul]; congr 1 with x; ring
    _ = c * ∫ y, K y * -∫ x, f x * ((g (x - y) - g (x + y)) / 2) := by
        simp only [integral_mul_odd_translate f g]
    _ = -(c * ∫ y, ∫ x, f x * (K y * ((g (x - y) - g (x + y)) / 2))) := by
        rw [← mul_neg, ← integral_neg]; congr 1; congr 1 with y
        rw [mul_neg, ← integral_const_mul]; congr 1; congr 1 with x; ring
    _ = -(c * ∫ x, ∫ y, f x * (K y * ((g (x - y) - g (x + y)) / 2))) := by
        rw [← integral_integral_swap (f := fun x y => f x * (K y * ((g (x - y) - g (x + y)) / 2)))
          (integrable_prod_rieszOdd hd j g f)]
    _ = -∫ x, f x * (c * ∫ y, K y * ((g (x - y) - g (x + y)) / 2)) := by
        rw [← integral_const_mul]; congr 2 with x; rw [integral_const_mul]; ring

/-- **Subgoal** (Theorem 2.6, T2.4a0: integrability on `B_R × ℝ^d` of
`e^{-2πi⟨x,ξ⟩} K_j(y) (f(x - y) - f(x + y)) / 2` (T2.3a, T2.3b)). -/
theorem integrable_prod_ball_rieszOdd {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f : SchwartzMap (Rd d) ℝ) (ξ : Rd d) (R : ℝ) :
    Integrable (fun p : Rd d × Rd d => Complex.exp (-(2 * Real.pi * ⟪p.1, ξ⟫ : ℝ) * Complex.I) *
      ((Rd.coord j p.2 / ‖p.2‖ ^ ((d : ℝ) + 1) * ((f (p.1 - p.2) - f (p.1 + p.2)) / 2) : ℝ) : ℂ))
      ((volume.restrict (Metric.ball (0 : Rd d) R)).prod volume) := by
  obtain ⟨C, hC0, hb⟩ := norm_rieszOdd_le hd j f
  set c := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)
  set K := fun y : Rd d => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) with hK
  set e := fun x : Rd d => Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) with he_def
  have he : ∀ x, ‖e x‖ = 1 := fun x => by simp [e, Complex.norm_exp]
  have hec : Continuous e := by fun_prop
  set μ := volume.restrict (Metric.ball (0 : Rd d) R)
  have : IsFiniteMeasure μ := ⟨by simp [μ, measure_ball_lt_top]⟩
  set M := SchwartzMap.seminorm ℝ 0 1 f
  have hM : 0 ≤ M := apply_nonneg _ _
  have hfin : (Module.finrank ℝ (Rd d) : ℝ) = d := by simp
  set B := (Metric.ball (0 : Rd d) 1).indicator (fun y => C * M * ‖y‖ ^ (-((d : ℝ) - 1)))
  have hB : Integrable B := by
    rw [integrable_indicator_iff measurableSet_ball]
    refine integrableOn_ball_of_norm_le_rpow (C := C * M) (α := (d : ℝ) - 1) (by simp; omega)
      (by rw [hfin]; linarith) (Eventually.of_forall fun y => ?_)
      ((measurable_norm.pow_const _).const_mul _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (by positivity)]
  have hT1 : Integrable (fun p : Rd d × Rd d => ‖f (p.1 - p.2)‖) (μ.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : Rd d × Rd d => ‖f (p.1 - p.2)‖) (μ.prod volume) :=
      (f.continuous.comp (continuous_fst.sub continuous_snd)).norm.aestronglyMeasurable
    refine (integrable_prod_iff hm).2 ⟨Eventually.of_forall fun x =>
      ((f.integrable (μ := volume)).comp_sub_left x).norm, ?_⟩
    have : (fun x => ∫ y, ‖‖f (x - y)‖‖) = fun _ => ∫ y, ‖f y‖ := by
      funext x; simp_rw [norm_norm]; exact integral_sub_left_eq_self (fun y => ‖f y‖) _ x
    rw [this]; exact integrable_const _
  have hT2 : Integrable (fun p : Rd d × Rd d => ‖f (p.1 + p.2)‖) (μ.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : Rd d × Rd d => ‖f (p.1 + p.2)‖) (μ.prod volume) :=
      (f.continuous.comp (continuous_fst.add continuous_snd)).norm.aestronglyMeasurable
    refine (integrable_prod_iff hm).2 ⟨Eventually.of_forall fun x =>
      ((f.integrable (μ := volume)).comp_add_left x).norm, ?_⟩
    have : (fun x => ∫ y, ‖‖f (x + y)‖‖) = fun _ => ∫ y, ‖f y‖ := by
      funext x; simp_rw [norm_norm]; exact integral_add_left_eq_self (fun y => ‖f y‖) x
    rw [this]; exact integrable_const _
  have hB' : Integrable (fun p : Rd d × Rd d => (1 : ℝ) * B p.2) (μ.prod volume) :=
    (integrable_const (1 : ℝ)).mul_prod hB
  set F : Rd d → Rd d → ℂ := fun x y =>
    e x * ((K y * ((f (x - y) - f (x + y)) / 2) : ℝ) : ℂ) with hF_def
  have hFm : AEStronglyMeasurable (Function.uncurry F) (μ.prod volume) :=
    ((hec.measurable.comp measurable_fst).mul (Complex.measurable_ofReal.comp
      (((measurable_rieszKernel j).comp measurable_snd).mul
        (((f.continuous.comp (continuous_fst.sub continuous_snd)).sub
          (f.continuous.comp (continuous_fst.add continuous_snd))).div_const 2).measurable)))
      |>.aestronglyMeasurable
  have hF : Integrable (Function.uncurry F) (μ.prod volume) := by
    refine Integrable.mono' (hB'.add (hT1.add hT2 |>.const_mul C)) hFm
      (Eventually.of_forall fun p => ?_)
    have := hb p.1 p.2
    simp only [Function.uncurry, F, Pi.add_apply]
    rw [norm_mul, he, one_mul, Complex.norm_real]
    linarith
  exact hF

/-- **Subgoal** (Theorem 2.6, T2.4a: Fubini on `B_R × ℝ^d` (T2.3a, T2.3b):
`∫_{B_R} e^{-2πi⟨x,ξ⟩} R_j f =
c_d ∫ K_j(y) ∫_{B_R} e^{-2πi⟨x,ξ⟩} (f(x - y) - f(x + y)) / 2 dx dy`). -/
theorem integral_ball_rieszTransform {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f : SchwartzMap (Rd d) ℝ) (ξ : Rd d) (R : ℝ) :
    ∫ x in Metric.ball (0 : Rd d) R,
        Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * (rieszTransform d j f x : ℂ) =
      ((Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) : ℝ) : ℂ) *
        ∫ y, ((Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) : ℝ) : ℂ) *
          ∫ x in Metric.ball (0 : Rd d) R, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
            (((f (x - y) - f (x + y)) / 2 : ℝ) : ℂ) := by
  set c := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)
  set K := fun y : Rd d => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) with hK
  set e := fun x : Rd d => Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) with he_def
  set μ := volume.restrict (Metric.ball (0 : Rd d) R)
  set F : Rd d → Rd d → ℂ := fun x y =>
    e x * ((K y * ((f (x - y) - f (x + y)) / 2) : ℝ) : ℂ) with hF_def
  have hF : Integrable (Function.uncurry F) (μ.prod volume) :=
    integrable_prod_ball_rieszOdd hd j f ξ R
  simp only [rieszTransform_eq_odd hd j f]
  calc ∫ x in Metric.ball (0 : Rd d) R,
        e x * ((c * ∫ y, K y * ((f (x - y) - f (x + y)) / 2) : ℝ) : ℂ)
      = ∫ x in Metric.ball (0 : Rd d) R, (c : ℂ) * ∫ y, F x y := by
        congr 1 with x
        rw [Complex.ofReal_mul, ← integral_complex_ofReal, integral_const_mul]; ring
    _ = (c : ℂ) * ∫ y, ∫ x in Metric.ball (0 : Rd d) R, F x y := by
        rw [integral_const_mul, integral_integral_swap hF]
    _ = _ := by
        congr 1; congr 1 with y
        rw [← integral_const_mul]; congr 1 with x; simp only [F, e, K]; push_cast; ring

/-- **Subgoal** (Theorem 2.6, T2.4b: for fixed `y`, the inner integral tends as `R → ∞` to
`-i sin(2π⟨y,ξ⟩) f̂(ξ)` (translation: `∫ e^{-2πi⟨x,ξ⟩} f(x ∓ y) dx = e^{∓2πi⟨y,ξ⟩} f̂(ξ)`)). -/
theorem tendsto_integral_ball_odd {d : ℕ} (f : SchwartzMap (Rd d) ℝ) (ξ y : Rd d) :
    Tendsto (fun R : ℝ => ∫ x in Metric.ball (0 : Rd d) R,
        Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
          (((f (x - y) - f (x + y)) / 2 : ℝ) : ℂ)) atTop
      (𝓝 (-(Complex.I * (Real.sin (2 * Real.pi * ⟪y, ξ⟫) : ℂ)) *
        ∫ x, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * (f x : ℂ))) := by
  set e := fun x : Rd d => Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) with he_def
  have he : ∀ x, ‖e x‖ = 1 := fun x => by simp [e, Complex.norm_exp]
  have hec : Continuous e := by fun_prop
  have hI : ∀ z : Rd d, Integrable (fun x => e x * (f (x + z) : ℂ)) := fun z =>
    ((f.integrable (μ := volume)).comp_add_right z).ofReal.bdd_mul (c := 1)
      hec.aestronglyMeasurable (Eventually.of_forall fun x => (he x).le)
  have hshift : ∀ z : Rd d, ∫ x, e x * (f (x + z) : ℂ) = e (-z) * ∫ x, e x * (f x : ℂ) := by
    intro z
    rw [← integral_sub_right_eq_self (fun x => e x * (f (x + z) : ℂ)) z, ← integral_const_mul]
    congr 1 with x
    simp only [sub_add_cancel, e, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [inner_sub_left, inner_neg_left]; push_cast; ring
  set h := fun x => e x * (((f (x - y) - f (x + y)) / 2 : ℝ) : ℂ) with hh
  have hh_eq : h = fun x => (e x * (f (x + -y) : ℂ) - e x * (f (x + y) : ℂ)) / 2 := by
    funext x; simp only [h, ← sub_eq_add_neg]; push_cast; ring
  have hhi : Integrable h := by rw [hh_eq]; exact ((hI _).sub (hI _)).div_const 2
  have hlim : Tendsto (fun R : ℝ => ∫ x in Metric.ball (0 : Rd d) R, h x) atTop
      (𝓝 (∫ x, h x)) := by
    have hS : ∀ R : ℝ, MeasurableSet (Metric.ball (0 : Rd d) R) := fun R => measurableSet_ball
    simp_rw [← integral_indicator (hS _)]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖h x‖)
      (Eventually.of_forall fun R => hhi.aestronglyMeasurable.indicator (hS R))
      (Eventually.of_forall fun R => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)
      hhi.norm (Eventually.of_forall fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ‖x‖] with R hR
    rw [indicator_of_mem (by simpa using hR)]
  convert hlim using 2
  rw [hh_eq, integral_div, integral_sub (hI _) (hI _), hshift, hshift, neg_neg]
  have e1 : e y = Complex.exp (-((2 * Real.pi * ⟪y, ξ⟫ : ℝ) : ℂ) * Complex.I) := rfl
  have e2 : e (-y) = Complex.exp (((2 * Real.pi * ⟪y, ξ⟫ : ℝ) : ℂ) * Complex.I) := by
    simp only [e, inner_neg_left]; push_cast; ring_nf
  rw [e1, e2, ← Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  simp only [e]; push_cast; ring

/-- **Subgoal** (Theorem 2.6, T2.4c1: polar coordinates `y = rω` ([Ste70, Ch. II §4.2]):
`∫_{B_M} y_j / |y|^{d+1} sin(2π⟨y,ξ⟩) dy = ∫_{S^{d-1}} ω_j ∫_0^M sin(2π⟨ω,ξ⟩ r) / r dr dσ(ω)`). -/
theorem integral_ball_rieszKernel_sin_eq_sphere {d : ℕ} (hd : 0 < d) (j : Fin d) (ξ : Rd d)
    {M : ℝ} (hM : 0 < M) :
    ∫ y in Metric.ball (0 : Rd d) M,
        Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * Real.sin (2 * Real.pi * ⟪y, ξ⟫) =
      ∫ ω, Rd.coord j (ω : Rd d) *
        (∫ r in (0 : ℝ)..M, Real.sin (2 * Real.pi * ⟪(ω : Rd d), ξ⟫ * r) / r)
        ∂(volume : Measure (Rd d)).toSphere := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hfin : Module.finrank ℝ (Rd d) = d := finrank_euclideanSpace_fin
  have hmp := (volume : Measure (Rd d)).measurePreserving_homeomorphUnitSphereProd
  set g : Rd d → ℝ := fun y =>
    Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * Real.sin (2 * Real.pi * ⟪y, ξ⟫) with hgdef
  set G : Metric.sphere (0 : Rd d) 1 × Ioi (0 : ℝ) → ℝ := fun p =>
    Rd.coord j (p.1 : Rd d) * (Iio M).indicator
      (fun r => Real.sin (2 * Real.pi * ⟪(p.1 : Rd d), ξ⟫ * r) / r) (p.2 : ℝ) /
        (p.2 : ℝ) ^ (d - 1) with hGdef
  have hcoord : ∀ v : Rd d, |Rd.coord j v| ≤ ‖v‖ := fun v => by
    have he : ‖Rd.basisVec (d := d) j‖ = 1 := by simp [Rd.basisVec]
    show |⟪v, Rd.basisVec j⟫| ≤ ‖v‖
    simpa [he] using abs_real_inner_le_norm v (Rd.basisVec j)
  have hcsmul : ∀ (c : ℝ) (v : Rd d), Rd.coord j (c • v) = c * Rd.coord j v := fun c v => by
    simp [Rd.coord, real_inner_smul_left]
  -- `g ∘ Φ⁻¹ = G` on `ℝ^d \ {0}`
  have hcomp : ∀ x : ({(0 : Rd d)}ᶜ : Set (Rd d)),
      (Metric.ball (0 : Rd d) M).indicator g x.1 = G (homeomorphUnitSphereProd (Rd d) x) := by
    intro x
    have hx : 0 < ‖(x : Rd d)‖ := by simpa [-Subtype.coe_prop] using x.2
    set r := ‖(x : Rd d)‖ with hr
    simp only [hGdef, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe]
    rw [hcsmul, real_inner_smul_left]
    by_cases hxM : r < M
    · rw [indicator_of_mem (by simpa [mem_ball_zero_iff] using hxM),
        indicator_of_mem (show r ∈ Iio M from hxM), hgdef]
      simp only
      rw [show 2 * Real.pi * (r⁻¹ * ⟪(x : Rd d), ξ⟫) * r = 2 * Real.pi * ⟪(x : Rd d), ξ⟫ by
        field_simp]
      rw [Real.rpow_add hx, Real.rpow_one, Real.rpow_natCast]
      have hd1 : r ^ d = r ^ (d - 1) * r := by
        rw [← pow_succ, Nat.sub_add_cancel hd]
      rw [hd1]
      field_simp
      rw [← hr]
      field_simp
    · rw [indicator_of_notMem (by simpa [mem_ball_zero_iff] using hxM),
        indicator_of_notMem (show r ∉ Iio M from hxM)]
      simp
  -- integrability of `g` on the ball
  have hgint : Integrable ((Metric.ball (0 : Rd d) M).indicator g) := by
    rw [integrable_indicator_iff measurableSet_ball]
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 2 * Real.pi * ‖ξ‖)
      (α := (d : ℝ) - 1) (by rw [hfin]; exact hd) (by rw [hfin]; linarith)
      (Eventually.of_forall fun y => ?_) (by
        refine Measurable.aestronglyMeasurable ?_
        simp only [hgdef, Rd.coord]; fun_prop)
    simp only [hgdef]
    rcases eq_or_ne y 0 with rfl | hy
    · simp [Rd.coord]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
    have hs : |Real.sin (2 * Real.pi * ⟪y, ξ⟫)| ≤ 2 * Real.pi * (‖y‖ * ‖ξ‖) := by
      refine (Real.abs_sin_le_abs).trans ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y ξ) (by positivity)
    calc |Rd.coord j y| / ‖y‖ ^ ((d : ℝ) + 1) * |Real.sin (2 * Real.pi * ⟪y, ξ⟫)|
        ≤ ‖y‖ / ‖y‖ ^ ((d : ℝ) + 1) * (2 * Real.pi * (‖y‖ * ‖ξ‖)) := by
          gcongr; exact hcoord y
      _ = 2 * Real.pi * ‖ξ‖ * ‖y‖ ^ (-((d : ℝ) - 1)) := by
          rw [Real.rpow_add hy0, Real.rpow_one, Real.rpow_neg hy0.le,
            Real.rpow_sub hy0, Real.rpow_one]
          field_simp
  have hGint : Integrable G ((volume : Measure (Rd d)).toSphere.prod
      (Measure.volumeIoiPow (Module.finrank ℝ (Rd d) - 1))) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    have := (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : Rd d)).compl).1
      hgint.integrableOn
    exact this.congr (Eventually.of_forall fun x => hcomp x)
  -- the inner radial integral
  have hinner : ∀ ω : Metric.sphere (0 : Rd d) 1,
      ∫ r : Ioi (0 : ℝ), G (ω, r) ∂(Measure.volumeIoiPow (Module.finrank ℝ (Rd d) - 1)) =
        Rd.coord j (ω : Rd d) *
          ∫ r in (0 : ℝ)..M, Real.sin (2 * Real.pi * ⟪(ω : Rd d), ξ⟫ * r) / r := by
    intro ω
    rw [hfin]
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul (by
        exact (measurable_subtype_coe.pow_const _).real_toNNReal),
      integral_subtype_comap measurableSet_Ioi (fun a => Real.toNNReal (a ^ (d - 1)) •
        (Rd.coord j (ω : Rd d) * (Iio M).indicator
          (fun r => Real.sin (2 * Real.pi * ⟪(ω : Rd d), ξ⟫ * r) / r) a / a ^ (d - 1)))]
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun a => Rd.coord j (ω : Rd d) *
        (Iio M).indicator (fun r => Real.sin (2 * Real.pi * ⟪(ω : Rd d), ξ⟫ * r) / r) a)
        fun x hx => by
      rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), smul_eq_mul]
      field_simp [(pow_pos hx.out (d - 1)).ne']]
    rw [integral_const_mul, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi,
      intervalIntegral.integral_of_le hM.le, integral_Ioc_eq_integral_Ioo]
  calc ∫ y in Metric.ball (0 : Rd d) M, g y
      = ∫ x : ({(0 : Rd d)}ᶜ : Set (Rd d)), (Metric.ball (0 : Rd d) M).indicator g x.1
          ∂(volume.comap (Subtype.val : ({(0 : Rd d)}ᶜ : Set (Rd d)) → Rd d)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl
          (fun x => (Metric.ball (0 : Rd d) M).indicator g x),
          restrict_compl_singleton, integral_indicator measurableSet_ball]
    _ = ∫ p, G p ∂((volume : Measure (Rd d)).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (Rd d) - 1))) := by
        rw [← hmp.integral_comp (Homeomorph.measurableEmbedding _)]
        exact integral_congr_ae (Eventually.of_forall fun x => hcomp x)
    _ = ∫ ω, ∫ r : Ioi (0 : ℝ), G (ω, r)
          ∂(Measure.volumeIoiPow (Module.finrank ℝ (Rd d) - 1))
          ∂(volume : Measure (Rd d)).toSphere := integral_prod G hGint
    _ = _ := integral_congr_ae (Eventually.of_forall fun ω => hinner ω)

/-- **Subgoal** (Theorem 2.6, T2.4c2a: `∫_0^X sin u e^{-ut} du =
(1 - e^{-Xt}(t sin X + cos X)) / (1 + t²)`). -/
theorem integral_sin_mul_exp_eq (t X : ℝ) :
    ∫ u in (0 : ℝ)..X, Real.sin u * Real.exp (-u * t) =
      (1 - Real.exp (-X * t) * (t * Real.sin X + Real.cos X)) / (1 + t ^ 2) := by
  have h1 : 0 < 1 + t ^ 2 := by positivity
  have hd : ∀ u ∈ Set.uIcc 0 X, HasDerivAt
      (fun u => -(Real.exp (-u * t) * (t * Real.sin u + Real.cos u)) / (1 + t ^ 2))
      (Real.sin u * Real.exp (-u * t)) u := by
    intro u _
    have := ((((hasDerivAt_id u).neg.mul_const t).exp).mul
      (((Real.hasDerivAt_sin u).const_mul t).add (Real.hasDerivAt_cos u))).neg.div_const
        (1 + t ^ 2)
    convert this using 1
    · rfl
    · simp only [Pi.add_apply, Pi.neg_apply, id]
      field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun u => Real.sin u * Real.exp (-u * t)).intervalIntegrable _ _)]
  simp only [neg_zero, zero_mul, Real.exp_zero, Real.sin_zero, Real.cos_zero, mul_zero, zero_add,
    one_mul]
  field_simp
  ring

/-- **Subgoal** (Theorem 2.6, T2.4c2b: `∫_0^∞ sin u e^{-ut} dt = sin u / u` for `u > 0`). -/
theorem integral_Ioi_sin_mul_exp {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi (0 : ℝ), Real.sin u * Real.exp (-u * t) = Real.sin u / u := by
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hu), mul_zero, Real.exp_zero]
  field_simp

/-- **Subgoal** (Theorem 2.6, T2.4c2c: Fubini (T2.4c2a, T2.4c2b):
`∫_0^X sin u / u du = ∫_0^∞ (1 - e^{-Xt}(t sin X + cos X)) / (1 + t²) dt` for `X ≥ 0`). -/
theorem integral_sin_div_eq_Ioi {X : ℝ} (hX : 0 ≤ X) :
    ∫ u in (0 : ℝ)..X, Real.sin u / u =
      ∫ t in Ioi (0 : ℝ),
        (1 - Real.exp (-X * t) * (t * Real.sin X + Real.cos X)) / (1 + t ^ 2) := by
  have hint : Integrable (Function.uncurry fun u t => Real.sin u * Real.exp (-u * t))
      ((volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioi 0))) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun u t => Real.sin u * Real.exp (-u * t))
        ((volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioi 0))) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ => Real.sin p.1 * Real.exp (-p.1 * p.2))
        |>.aestronglyMeasurable
    refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_)
      show Integrable (fun t => Real.sin u * Real.exp (-u * t)) _
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hu.1) 0).const_mul _
    · have hb : Integrable (fun u : ℝ => |Real.sin u| / u) (volume.restrict (Ioc 0 X)) := by
        refine Integrable.mono' (integrable_const (1 : ℝ))
          ((continuous_abs.comp Real.continuous_sin).measurable.div
            measurable_id).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_))
        have := Real.abs_sin_le_abs (x := u)
        rw [abs_of_pos hu.1] at this
        rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_pos hu.1]
        exact div_le_one_of_le₀ this hu.1.le
      refine hb.congr ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_))
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, Real.abs_exp]
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hu.1), mul_zero, Real.exp_zero]
      field_simp
  rw [intervalIntegral.integral_of_le hX]
  calc ∫ u in Ioc 0 X, Real.sin u / u
      = ∫ u in Ioc 0 X, ∫ t in Ioi (0 : ℝ), Real.sin u * Real.exp (-u * t) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
        exact (integral_Ioi_sin_mul_exp hu.1).symm
    _ = ∫ t in Ioi (0 : ℝ), ∫ u in Ioc 0 X, Real.sin u * Real.exp (-u * t) :=
        integral_integral_swap hint
    _ = _ := by
        congr 1 with t
        rw [← intervalIntegral.integral_of_le hX, integral_sin_mul_exp_eq]

/-- **Subgoal** (Theorem 2.6, T2.4c2d: dominated convergence:
`∫_0^∞ (1 - e^{-Xt}(t sin X + cos X)) / (1 + t²) dt → ∫_0^∞ dt / (1 + t²) = π/2`). -/
theorem tendsto_integral_Ioi_sin_exp :
    Tendsto (fun X : ℝ => ∫ t in Ioi (0 : ℝ),
        (1 - Real.exp (-X * t) * (t * Real.sin X + Real.cos X)) / (1 + t ^ 2)) atTop
      (𝓝 (Real.pi / 2)) := by
  have hv : ∫ t in Ioi (0 : ℝ), (1 + t ^ 2)⁻¹ = Real.pi / 2 := by
    rw [integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
  rw [← hv]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => 2 * (1 + t ^ 2)⁻¹)
    (Eventually.of_forall fun X => ?_) ?_ (integrable_inv_one_add_sq.integrableOn.const_mul 2)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
  · exact (Continuous.div (by fun_prop) (by fun_prop)
      (fun t => (by positivity : (1 : ℝ) + t ^ 2 ≠ 0))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with X hX
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    have h1 : 0 < 1 + t ^ 2 := by positivity
    have he : Real.exp (-X * t) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by nlinarith)
    have he2 : Real.exp (-t) * (t + 1) ≤ 1 := by
      have := Real.add_one_le_exp t
      calc Real.exp (-t) * (t + 1) ≤ Real.exp (-t) * Real.exp t :=
            mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hs : |t * Real.sin X + Real.cos X| ≤ t + 1 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos ht0]
      have := Real.abs_sin_le_one X
      have := Real.abs_cos_le_one X
      nlinarith
    have hn : |1 - Real.exp (-X * t) * (t * Real.sin X + Real.cos X)| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_one, abs_mul, abs_of_pos (Real.exp_pos _)]
      have : Real.exp (-X * t) * |t * Real.sin X + Real.cos X| ≤ Real.exp (-t) * (t + 1) :=
        mul_le_mul he hs (abs_nonneg _) (Real.exp_pos _).le
      linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h1, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hn (inv_nonneg.2 h1.le)
  · have ht0 : (0 : ℝ) < t := ht
    have hexp : Tendsto (fun X : ℝ => Real.exp (-X * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp tendsto_id).atBot_mul_const ht0)
    have hz : Tendsto (fun X : ℝ => Real.exp (-X * t) * (t * Real.sin X + Real.cos X)) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm (fun X => ?_) (hexp.mul_const (t + 1) |>.trans (by simp))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos ht0]
      have := Real.abs_sin_le_one X
      have := Real.abs_cos_le_one X
      nlinarith
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
    rw [sub_zero] at this
    simpa [div_eq_mul_inv] using this.mul_const (1 + t ^ 2)⁻¹

/-- **Subgoal** (Theorem 2.6, T2.4c2: Dirichlet integral `∫_0^X sin u / u du → π/2`). -/
theorem tendsto_integral_sin_div :
    Tendsto (fun X : ℝ => ∫ u in (0 : ℝ)..X, Real.sin u / u) atTop (𝓝 (Real.pi / 2)) := by
  refine tendsto_integral_Ioi_sin_exp.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with X hX
  exact (integral_sin_div_eq_Ioi hX).symm

/-- **Subgoal** (Theorem 2.6, T2.4c3: `X ↦ ∫_0^X sin u / u du` is continuous). -/
theorem continuous_integral_sin_div :
    Continuous fun X : ℝ => ∫ u in (0 : ℝ)..X, Real.sin u / u := by
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => Real.sin u / u) volume a b := by
    intro a b
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      (Real.continuous_sin.measurable.div measurable_id).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    show ‖Real.sin u / u‖ ≤ 1
    rw [Real.norm_eq_abs, abs_div]
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    exact div_le_one_of_le₀ Real.abs_sin_le_abs (abs_nonneg u)
  exact intervalIntegral.continuous_primitive hI 0

/-- **Subgoal** (Theorem 2.6, T2.4c4: substitution `u = a r`:
`∫_0^M sin(a r) / r dr = ∫_0^{aM} sin u / u du`). -/
theorem integral_sin_mul_div_eq (a M : ℝ) :
    ∫ r in (0 : ℝ)..M, Real.sin (a * r) / r = ∫ u in (0 : ℝ)..(a * M), Real.sin u / u := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := M)
    (fun u : ℝ => Real.sin u / u) a
  rw [mul_zero] at h
  rw [← h, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  congr 1 with r
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  field_simp

/-- **Subgoal** (Theorem 2.6, T2.4c5: `∫_0^{-X} sin u / u du = -∫_0^X sin u / u du`). -/
theorem integral_sin_div_neg (X : ℝ) :
    ∫ u in (0 : ℝ)..(-X), Real.sin u / u = -∫ u in (0 : ℝ)..X, Real.sin u / u := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := X) (fun u : ℝ => Real.sin u / u)
  simp only [neg_zero, Real.sin_neg, neg_div_neg_eq] at h
  rw [intervalIntegral.integral_symm, ← h]

/-- **Subgoal** (Theorem 2.6, T2.4c6: `∫_0^X sin u / u du` is bounded uniformly in `X`
(T2.4c2, T2.4c3, T2.4c5)). -/
theorem exists_bound_integral_sin_div :
    ∃ C : ℝ, ∀ X : ℝ, |∫ u in (0 : ℝ)..X, Real.sin u / u| ≤ C := by
  set G := fun X : ℝ => ∫ u in (0 : ℝ)..X, Real.sin u / u with hG
  have hc : Continuous G := continuous_integral_sin_div
  obtain ⟨X0, hX0⟩ := eventually_atTop.1
    ((tendsto_integral_sin_div.eventually (Metric.ball_mem_nhds _ one_pos)))
  obtain ⟨C0, hC0⟩ := (isCompact_Icc (a := 0) (b := max X0 0)).exists_bound_of_continuousOn
    hc.continuousOn
  have hpos : ∀ X, 0 ≤ X → |G X| ≤ max C0 (Real.pi / 2 + 1) := by
    intro X hX
    by_cases hXl : X ≤ max X0 0
    · exact (hC0 X ⟨hX, hXl⟩).trans (le_max_left _ _)
    · have h := hX0 X (le_of_lt (lt_of_le_of_lt (le_max_left _ _) (not_le.1 hXl)))
      change dist (G X) (Real.pi / 2) < 1 at h
      rw [Real.dist_eq] at h
      refine le_trans ?_ (le_max_right _ _)
      have := abs_sub_abs_le_abs_sub (G X) (Real.pi / 2)
      rw [abs_of_pos Real.pi_div_two_pos] at this
      linarith
  refine ⟨max C0 (Real.pi / 2 + 1), fun X => ?_⟩
  rcases le_total 0 X with hX | hX
  · exact hpos X hX
  · have := hpos (-X) (by linarith)
    change |∫ u in (0 : ℝ)..(-X), Real.sin u / u| ≤ _ at this
    rwa [integral_sin_div_neg, abs_neg] at this

/-- **Subgoal** (Theorem 2.6, T2.4c7: `∫_0^M sin(a r) / r dr → (π/2) sign a` as `M → ∞`). -/
theorem tendsto_integral_sin_mul_div (a : ℝ) :
    Tendsto (fun M : ℝ => ∫ r in (0 : ℝ)..M, Real.sin (a * r) / r) atTop
      (𝓝 (Real.pi / 2 * (SignType.sign a : ℝ))) := by
  simp_rw [integral_sin_mul_div_eq]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have h := tendsto_integral_sin_div.comp (tendsto_id.const_mul_atTop (neg_pos.2 ha))
    have h' := h.neg
    rw [sign_neg ha, SignType.coe_neg_one, mul_neg_one]
    refine h'.congr fun M => ?_
    simp only [Function.comp_apply, id]
    rw [← integral_sin_div_neg]; congr 1; ring
  · simp
  · rw [sign_pos ha, SignType.coe_one, mul_one]
    exact tendsto_integral_sin_div.comp (tendsto_id.const_mul_atTop ha)

/-- **Subgoal** (Theorem 2.6, T2.4c8a: `∫_ℝ |t| e^{-πt²} dt = 1/π`). -/
theorem integral_abs_mul_gaussian :
    ∫ t : ℝ, |t| * Real.exp (-Real.pi * t ^ 2) = 1 / Real.pi := by
  have h1 : ∫ t : ℝ, |t| * Real.exp (-Real.pi * t ^ 2) =
      ∫ t : ℝ, (fun s : ℝ => s * Real.exp (-Real.pi * s ^ 2)) |t| := by
    congr 1 with t; simp only [sq_abs]
  have h2 : ∫ t in Ioi (0 : ℝ), t * Real.exp (-Real.pi * t ^ 2) =
      ∫ t in Ioi (0 : ℝ), t ^ (1 : ℝ) * Real.exp (-Real.pi * t ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [Real.rpow_one, Real.rpow_two]
  rw [h1, integral_comp_abs (f := fun s : ℝ => s * Real.exp (-Real.pi * s ^ 2))]
  rw [h2, integral_rpow_mul_exp_neg_mul_rpow two_pos (by norm_num) Real.pi_pos]
  norm_num [Real.Gamma_one, Real.rpow_neg_one]
  field_simp

/-- **Subgoal** (Theorem 2.6, T2.4c8b: radial Gamma integral
`∫_0^∞ y^{d-1} · y e^{-πy²} dy = Γ((d+1)/2) / (2 π^{(d+1)/2})`). -/
theorem integral_Ioi_pow_mul_gaussian {d : ℕ} (hd : 0 < d) :
    ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * (y * Real.exp (-Real.pi * y ^ 2)) =
      Real.Gamma (((d : ℝ) + 1) / 2) / (2 * Real.pi ^ (((d : ℝ) + 1) / 2)) := by
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * (y * Real.exp (-Real.pi * y ^ 2)) =
      ∫ y in Ioi (0 : ℝ), y ^ (d : ℝ) * Real.exp (-Real.pi * y ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    rw [Real.rpow_natCast, Real.rpow_two, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]
  have hq : (-1 : ℝ) < d := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  rw [h2, integral_rpow_mul_exp_neg_mul_rpow two_pos hq Real.pi_pos]
  rw [show -((d : ℝ) + 1) / 2 = -(((d : ℝ) + 1) / 2) by ring, Real.rpow_neg Real.pi_pos.le]
  field_simp

/-- **Subgoal** (Theorem 2.6, T2.4c8c: `t ↦ sign t` is measurable on `ℝ`). -/
theorem measurable_sign_real : Measurable fun t : ℝ => ((SignType.sign t : SignType) : ℝ) := by
  have : (fun t : ℝ => ((SignType.sign t : SignType) : ℝ)) =
      (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) - (Iio (0 : ℝ)).indicator (fun _ => (1 : ℝ)) := by
    funext t
    rcases lt_trichotomy t 0 with h | rfl | h
    · simp [sign_neg h, h, not_lt.2 h.le]
    · simp
    · simp [sign_pos h, h, not_lt.2 h.le]
  rw [this]
  exact (measurable_const.indicator measurableSet_Ioi).sub
    (measurable_const.indicator measurableSet_Iio)

/-- **Subgoal** (Theorem 2.6, T2.4c8d: `t · sign t = |t|`). -/
theorem mul_sign_real (t : ℝ) : t * ((SignType.sign t : SignType) : ℝ) = |t| := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · simp [sign_neg h, abs_of_neg h]
  · simp
  · simp [sign_pos h, abs_of_pos h]

/-- **Subgoal** (Theorem 2.6, T2.4c8e: `∫_{ℝ^d} |x_1| e^{-π|x|²} dx = 1/π`
(product structure, T2.4c8a)). -/
theorem integral_abs_coord_gaussian {d : ℕ} (hd : 0 < d) :
    ∫ x : Rd d, |x ⟨0, hd⟩| * Real.exp (-Real.pi * ‖x‖ ^ 2) = 1 / Real.pi := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  set f : Fin (n + 1) → ℝ → ℝ := fun i t =>
    (if i = 0 then |t| else 1) * Real.exp (-Real.pi * t ^ 2) with hf
  have hpt : ∀ y : Fin (n + 1) → ℝ, ∏ i, f i (y i) =
      |y 0| * Real.exp (-Real.pi * ∑ i, y i ^ 2) := by
    intro y
    rw [Finset.prod_mul_distrib, Finset.mul_sum, Real.exp_sum]
    congr 1
    rw [Fin.prod_univ_succ]
    simp
  have hmp := (PiLp.volume_preserving_ofLp (ι := Fin (n + 1)))
  calc ∫ x : Rd (n + 1), |x ⟨0, hd⟩| * Real.exp (-Real.pi * ‖x‖ ^ 2)
      = ∫ x : Rd (n + 1), (fun y : Fin (n + 1) → ℝ => ∏ i, f i (y i)) (WithLp.ofLp x) := by
        congr 1 with x
        simp only []
        rw [hpt, EuclideanSpace.real_norm_sq_eq]
        rfl
    _ = ∫ y : Fin (n + 1) → ℝ, ∏ i, f i (y i) :=
        hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.measurableEmbedding
          (fun y : Fin (n + 1) → ℝ => ∏ i, f i (y i))
    _ = ∏ i, ∫ t, f i t := integral_fintype_prod_eq_prod f
    _ = 1 / Real.pi := by
        rw [Fin.prod_univ_succ]
        simp only [hf, Fin.succ_ne_zero, ↓reduceIte, one_mul]
        rw [integral_abs_mul_gaussian, integral_gaussian, div_self Real.pi_pos.ne',
          Real.sqrt_one]
        simp

/-- **Subgoal** (Theorem 2.6, T2.4c8f: `∫_{ℝ^d} |⟨x,ξ⟩| e^{-π|x|²} dx = |ξ|/π` (reflection taking
`|ξ| e_1` to `ξ`, T2.4c8e)). -/
theorem integral_abs_inner_gaussian {d : ℕ} (hd : 0 < d) (ξ : Rd d) :
    ∫ x : Rd d, |⟪x, ξ⟫| * Real.exp (-Real.pi * ‖x‖ ^ 2) = ‖ξ‖ / Real.pi := by
  set e0 : Rd d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  set w : Rd d := ‖ξ‖ • e0
  have hw : ‖w‖ = ‖ξ‖ := by simp [w, e0, norm_smul]
  set R := (ℝ ∙ (w - ξ))ᗮ.reflection
  have hR : R w = ξ := Submodule.reflection_sub hw
  have key : ∀ x : Rd d, ⟪R x, ξ⟫ = ‖ξ‖ * x ⟨0, hd⟩ := by
    intro x
    rw [← hR, LinearIsometryEquiv.inner_map_map, real_inner_smul_right,
      EuclideanSpace.inner_single_right]
    simp [hw]
  rw [← (R.measurePreserving).integral_comp R.toHomeomorph.measurableEmbedding]
  simp only [key, LinearIsometryEquiv.norm_map, abs_mul, abs_norm, mul_assoc]
  rw [integral_const_mul, integral_abs_coord_gaussian hd]
  ring

/-- **Subgoal** (Theorem 2.6, T2.4c8g: for `v ⊥ ξ`,
`∫ ⟨x,v⟩ sign⟨x,ξ⟩ e^{-π|x|²} dx = 0` (reflection in `v^⊥`)). -/
theorem integral_inner_sign_gaussian_eq_zero {d : ℕ} (ξ v : Rd d) (hv : ⟪v, ξ⟫ = 0) :
    ∫ x : Rd d, ⟪x, v⟫ * ((SignType.sign ⟪x, ξ⟫ : SignType) : ℝ) *
      Real.exp (-Real.pi * ‖x‖ ^ 2) = 0 := by
  set R := (ℝ ∙ v)ᗮ.reflection
  have hRv : R v = -v := Submodule.reflection_orthogonalComplement_singleton_eq_neg v
  have hRξ : R ξ = ξ := Submodule.reflection_mem_subspace_eq_self
    ((Submodule.mem_orthogonal_singleton_iff_inner_right).2 hv)
  have k1 : ∀ x : Rd d, ⟪R x, v⟫ = -⟪x, v⟫ := by
    intro x
    have : v = R (-v) := by rw [map_neg, hRv, neg_neg]
    conv_lhs => rw [this]
    rw [LinearIsometryEquiv.inner_map_map, inner_neg_right]
  have k2 : ∀ x : Rd d, ⟪R x, ξ⟫ = ⟪x, ξ⟫ := by
    intro x
    conv_lhs => rw [← hRξ]
    rw [LinearIsometryEquiv.inner_map_map]
  have h := (R.measurePreserving).integral_comp R.toHomeomorph.measurableEmbedding
    (fun x : Rd d => ⟪x, v⟫ * ((SignType.sign ⟪x, ξ⟫ : SignType) : ℝ) *
      Real.exp (-Real.pi * ‖x‖ ^ 2))
  have hneg : ∀ x : Rd d, -⟪x, v⟫ * ((SignType.sign ⟪x, ξ⟫ : SignType) : ℝ) *
      Real.exp (-Real.pi * ‖x‖ ^ 2) = -(⟪x, v⟫ * ((SignType.sign ⟪x, ξ⟫ : SignType) : ℝ) *
      Real.exp (-Real.pi * ‖x‖ ^ 2)) := fun x => by ring
  simp only [k1, k2, LinearIsometryEquiv.norm_map, hneg, integral_neg] at h
  linarith

/-- **Subgoal** (Theorem 2.6, T2.4c8h: `|x| e^{-π|x|²}` is integrable on `ℝ^d`). -/
theorem integrable_norm_mul_gaussian {d : ℕ} (hd : 0 < d) :
    Integrable fun x : Rd d => ‖x‖ * Real.exp (-Real.pi * ‖x‖ ^ 2) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hfin : Module.finrank ℝ (Rd d) = d := finrank_euclideanSpace_fin
  refine (integrable_fun_norm_addHaar (volume : Measure (Rd d))
    (f := fun r : ℝ => r * Real.exp (-Real.pi * r ^ 2))).2 ?_
  rw [hfin]
  have hq : (-1 : ℝ) < d := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow hq two_pos Real.pi_pos).congr_fun
    (fun y _ => ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  rw [Real.rpow_natCast, Real.rpow_two, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]

/-- **Subgoal** (Theorem 2.6, T2.4c8i: `∫ x_j sign⟨x,ξ⟩ e^{-π|x|²} dx = ξ_j / (π|ξ|)`
(T2.4c8f, T2.4c8g, T2.4c8h)). -/
theorem integral_coord_sign_gaussian {d : ℕ} (hd : 0 < d) (j : Fin d) (ξ : Rd d) (hξ : ξ ≠ 0) :
    ∫ x : Rd d, Rd.coord j x * ((SignType.sign ⟪x, ξ⟫ : SignType) : ℝ) *
      Real.exp (-Real.pi * ‖x‖ ^ 2) = Rd.coord j ξ / (Real.pi * ‖ξ‖) := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  set a := Rd.coord j ξ / ‖ξ‖ ^ 2
  set v : Rd d := Rd.basisVec j - a • ξ
  have hv : ⟪v, ξ⟫ = 0 := by
    simp only [v, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, a]
    rw [real_inner_comm]
    unfold Rd.coord
    field_simp
    ring
  have hdec : ∀ x : Rd d, Rd.coord j x * ((SignType.sign ⟪x, ξ⟫ : SignType) : ℝ) *
      Real.exp (-Real.pi * ‖x‖ ^ 2) =
      a * (|⟪x, ξ⟫| * Real.exp (-Real.pi * ‖x‖ ^ 2)) +
        ⟪x, v⟫ * ((SignType.sign ⟪x, ξ⟫ : SignType) : ℝ) * Real.exp (-Real.pi * ‖x‖ ^ 2) := by
    intro x
    have : Rd.coord j x = a * ⟪x, ξ⟫ + ⟪x, v⟫ := by
      simp only [v, inner_sub_right, real_inner_smul_right]; unfold Rd.coord; ring
    rw [this, ← mul_sign_real]
    ring
  have hG := integrable_norm_mul_gaussian hd
  have hm : Measurable fun x : Rd d => Real.exp (-Real.pi * ‖x‖ ^ 2) := by fun_prop
  have hs : Measurable fun x : Rd d => ((SignType.sign ⟪x, ξ⟫ : SignType) : ℝ) :=
    measurable_sign_real.comp (by fun_prop)
  have hI1 : Integrable fun x : Rd d => |⟪x, ξ⟫| * Real.exp (-Real.pi * ‖x‖ ^ 2) := by
    refine (hG.const_mul ‖ξ‖).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((abs_real_inner_le_norm x ξ).trans_eq (mul_comm _ _)) (Real.exp_pos _).le
  have hI2 : Integrable fun x : Rd d => ⟪x, v⟫ * ((SignType.sign ⟪x, ξ⟫ : SignType) : ℝ) *
      Real.exp (-Real.pi * ‖x‖ ^ 2) := by
    refine (hG.const_mul ‖v‖).mono'
      (((by fun_prop : Measurable fun x : Rd d => ⟪x, v⟫).mul hs).mul hm).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h1 : |((SignType.sign ⟪x, ξ⟫ : SignType) : ℝ)| ≤ 1 := by
      rcases lt_trichotomy ⟪x, ξ⟫ 0 with h | h | h
      · simp [sign_neg h]
      · simp [h]
      · simp [sign_pos h]
    calc |⟪x, v⟫| * |((SignType.sign ⟪x, ξ⟫ : SignType) : ℝ)| ≤ |⟪x, v⟫| * 1 :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ ‖v‖ * ‖x‖ := by rw [mul_one, mul_comm]; exact abs_real_inner_le_norm x v
  simp only [hdec]
  rw [integral_add (hI1.const_mul a) hI2, integral_const_mul,
    integral_abs_inner_gaussian hd, integral_inner_sign_gaussian_eq_zero ξ v hv, add_zero]
  simp only [a]
  field_simp

/-- **Subgoal** (Theorem 2.6, T2.4c8j: polar coordinates for `h` homogeneous of degree `0`:
`∫_{ℝ^d} f(|x|) h(x) dx = ∫_{S^{d-1}} h dσ · ∫_0^∞ y^{d-1} f(y) dy`). -/
theorem integral_mul_homogeneous_polar {d : ℕ} (hd : 0 < d) (f : ℝ → ℝ) (h : Rd d → ℝ)
    (hh : ∀ r : ℝ, 0 < r → ∀ x : Rd d, h (r • x) = h x) :
    ∫ x : Rd d, f ‖x‖ * h x =
      (∫ ω, h (ω : Rd d) ∂(volume : Measure (Rd d)).toSphere) *
        ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * f y := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hfin : Module.finrank ℝ (Rd d) = d := finrank_euclideanSpace_fin
  calc ∫ x : Rd d, f ‖x‖ * h x
      = ∫ x : ({(0 : Rd d)}ᶜ : Set (Rd d)), f ‖x.1‖ * h x.1
          ∂(volume.comap (Subtype.val : ({(0 : Rd d)}ᶜ : Set (Rd d)) → Rd d)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x => f ‖x‖ * h x),
          restrict_compl_singleton]
    _ = ∫ p, h (p.1 : Rd d) * f p.2 ∂((volume : Measure (Rd d)).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (Rd d) - 1))) := by
        rw [← ((volume : Measure (Rd d)).measurePreserving_homeomorphUnitSphereProd).integral_comp
          (Homeomorph.measurableEmbedding _)]
        congr 1 with x
        have hx : 0 < ‖(x : Rd d)‖ := by simpa [-Subtype.coe_prop] using x.2
        rw [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
          hh _ (inv_pos.2 hx), mul_comm]
    _ = (∫ ω, h (ω : Rd d) ∂(volume : Measure (Rd d)).toSphere) *
          ∫ y : Ioi (0 : ℝ), f y ∂(Measure.volumeIoiPow (Module.finrank ℝ (Rd d) - 1)) :=
        integral_prod_mul (fun ω : Metric.sphere (0 : Rd d) 1 => h (ω : Rd d))
          (fun y : Ioi (0 : ℝ) => f y)
    _ = _ := by
        congr 1
        rw [hfin]
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul,
          integral_subtype_comap measurableSet_Ioi fun a => Real.toNNReal (a ^ (d - 1)) • f a,
          setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
        · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), smul_eq_mul]
        · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- **Subgoal** (Theorem 2.6, T2.4c8: spherical identity
`c_d ∫_{S^{d-1}} ω_j (π/2) sign⟨ω,ξ⟩ dσ(ω) = ξ_j / |ξ|` ([Ste70, Ch. II §4.2])). -/
theorem integral_sphere_coord_sign {d : ℕ} (hd : 0 < d) (j : Fin d) (ξ : Rd d) (hξ : ξ ≠ 0) :
    Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
      ∫ ω, Rd.coord j (ω : Rd d) * (Real.pi / 2 * (SignType.sign ⟪(ω : Rd d), ξ⟫ : ℝ))
        ∂(volume : Measure (Rd d)).toSphere =
      Rd.coord j ξ / ‖ξ‖ := by
  set h : Rd d → ℝ := fun x => Rd.coord j x * ((SignType.sign ⟪x, ξ⟫ : SignType) : ℝ) / ‖x‖
  have hh : ∀ r : ℝ, 0 < r → ∀ x : Rd d, h (r • x) = h x := by
    intro r hr x
    simp only [h, Rd.coord, inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      RCLike.conj_to_real, sign_mul, sign_pos hr, one_mul]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have := norm_pos_iff.2 hx
      field_simp
  have hP := integral_mul_homogeneous_polar hd (fun r => r * Real.exp (-Real.pi * r ^ 2)) h hh
  have hL : ∫ x : Rd d, ‖x‖ * Real.exp (-Real.pi * ‖x‖ ^ 2) * h x =
      Rd.coord j ξ / (Real.pi * ‖ξ‖) := by
    rw [← integral_coord_sign_gaussian hd j ξ hξ]
    congr 1 with x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [h, Rd.coord]
    · have := norm_pos_iff.2 hx
      simp only [h]
      field_simp
  have hS : ∫ ω, h (ω : Rd d) ∂(volume : Measure (Rd d)).toSphere =
      ∫ ω, Rd.coord j (ω : Rd d) * ((SignType.sign ⟪(ω : Rd d), ξ⟫ : SignType) : ℝ)
        ∂(volume : Measure (Rd d)).toSphere := by
    congr 1 with ω
    have : ‖(ω : Rd d)‖ = 1 := by simp
    simp only [h, this, div_one]
  rw [hL, hS, integral_Ioi_pow_mul_gaussian hd] at hP
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hG : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hp : 0 < Real.pi ^ (((d : ℝ) + 1) / 2) := by positivity
  simp_rw [← mul_assoc, mul_comm _ (Real.pi / 2), mul_assoc]
  rw [integral_const_mul]
  set I := ∫ ω, Rd.coord j (ω : Rd d) * ((SignType.sign ⟪(ω : Rd d), ξ⟫ : SignType) : ℝ)
    ∂(volume : Measure (Rd d)).toSphere
  have hI : I = Rd.coord j ξ / (Real.pi * ‖ξ‖) * (2 * Real.pi ^ (((d : ℝ) + 1) / 2)) /
      Real.Gamma (((d : ℝ) + 1) / 2) := by
    rw [hP]; field_simp
  rw [hI]
  field_simp

/-- **Subgoal** (Theorem 2.6, T2.4c: the multiplier of the Riesz kernel ([Ste70, Ch. II §4.2]):
`c_d ∫_{|y| < M} y_j / |y|^{d+1} sin(2π⟨y,ξ⟩) dy → ξ_j / |ξ|` as `M → ∞`). -/
theorem tendsto_rieszKernel_sin {d : ℕ} (hd : 0 < d) (j : Fin d) (ξ : Rd d) (hξ : ξ ≠ 0) :
    Tendsto (fun M : ℝ => Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
        ∫ y in Metric.ball (0 : Rd d) M,
          Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * Real.sin (2 * Real.pi * ⟪y, ξ⟫))
      atTop (𝓝 (Rd.coord j ξ / ‖ξ‖)) := by
  rw [← integral_sphere_coord_sign hd j ξ hξ]
  refine Tendsto.const_mul _ ?_
  set σ := (volume : Measure (Rd d)).toSphere
  obtain ⟨C, hC⟩ := exists_bound_integral_sin_div
  have hcoord : ∀ ω : Metric.sphere (0 : Rd d) 1, |Rd.coord j (ω : Rd d)| ≤ 1 := by
    intro ω
    have h1 : ‖(ω : Rd d)‖ = 1 := by simp
    calc |Rd.coord j (ω : Rd d)| ≤ ‖(ω : Rd d)‖ * ‖Rd.basisVec j‖ := by
          unfold Rd.coord; exact abs_real_inner_le_norm _ _
      _ = 1 := by rw [h1, one_mul]; simp [Rd.basisVec]
  have hcont : Continuous fun ω : Metric.sphere (0 : Rd d) 1 => Rd.coord j (ω : Rd d) := by
    unfold Rd.coord; fun_prop
  have hlim : Tendsto (fun M : ℝ => ∫ ω, Rd.coord j (ω : Rd d) *
      (∫ r in (0 : ℝ)..M, Real.sin (2 * Real.pi * ⟪(ω : Rd d), ξ⟫ * r) / r) ∂σ) atTop
      (𝓝 (∫ ω, Rd.coord j (ω : Rd d) *
        (Real.pi / 2 * (SignType.sign ⟪(ω : Rd d), ξ⟫ : ℝ)) ∂σ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun M => ?_) (Eventually.of_forall fun M =>
        Eventually.of_forall fun ω => ?_) (integrable_const C) (Eventually.of_forall fun ω => ?_)
    · simp_rw [integral_sin_mul_div_eq]
      exact (hcont.mul (continuous_integral_sin_div.comp
        (((continuous_const.mul ((continuous_subtype_val.inner continuous_const))).mul
          continuous_const)))).aestronglyMeasurable
    · rw [integral_sin_mul_div_eq, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |Rd.coord j (ω : Rd d)| * |∫ u in (0 : ℝ)..(2 * Real.pi * ⟪(ω : Rd d), ξ⟫ * M),
            Real.sin u / u| ≤ 1 * C := mul_le_mul (hcoord ω) (hC _) (abs_nonneg _) zero_le_one
        _ = C := one_mul C
    · have h := tendsto_integral_sin_mul_div (2 * Real.pi * ⟪(ω : Rd d), ξ⟫)
      have hs : (SignType.sign (2 * Real.pi * ⟪(ω : Rd d), ξ⟫) : ℝ) =
          SignType.sign ⟪(ω : Rd d), ξ⟫ := by
        rw [sign_mul, sign_pos (by positivity : (0 : ℝ) < 2 * Real.pi), one_mul]
      rw [hs] at h
      exact h.const_mul _
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  rw [integral_ball_rieszKernel_sin_eq_sphere hd j ξ hM]

/-- **Subgoal** (Theorem 2.6, T2.4d1: `y ↦ K_j(y) ∫_{B_R} e^{-2πi⟨x,ξ⟩} (f(x-y) - f(x+y))/2 dx`
is integrable (T2.4a0)). -/
theorem integrable_rieszKernel_mul_inner {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f : SchwartzMap (Rd d) ℝ) (ξ : Rd d) (R : ℝ) :
    Integrable fun y : Rd d => ((Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) : ℝ) : ℂ) *
      ∫ x in Metric.ball (0 : Rd d) R, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
        (((f (x - y) - f (x + y)) / 2 : ℝ) : ℂ) := by
  refine (integrable_prod_ball_rieszOdd hd j f ξ R).integral_prod_right.congr
    (Eventually.of_forall fun y => ?_)
  simp only
  rw [← integral_const_mul]
  congr 1 with x
  push_cast; ring

/-- **Subgoal** (Theorem 2.6, T2.4d2: `K_j(y) sin(2π⟨y,ξ⟩)` is integrable on `B_R`
(`|sin(2π⟨y,ξ⟩)| ≤ 2π|ξ||y|`)). -/
theorem integrableOn_rieszKernel_sin {d : ℕ} (hd : 0 < d) (j : Fin d) (ξ : Rd d) (R : ℝ) :
    IntegrableOn (fun y : Rd d =>
      Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * Real.sin (2 * Real.pi * ⟪y, ξ⟫))
      (Metric.ball (0 : Rd d) R) := by
  obtain ⟨C, hC⟩ := rieszKernel_bounds hd j
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hC0 : 0 ≤ C := by
    obtain ⟨y, hy⟩ : ∃ y : Rd d, y ≠ 0 := exists_ne 0
    have h := (hC y hy).1
    have : 0 < ‖y‖ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (norm_pos_iff.2 hy) _
    nlinarith [abs_nonneg (Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1))]
  have hfin : (Module.finrank ℝ (Rd d) : ℝ) = d := by simp
  refine integrableOn_ball_of_norm_le_rpow (C := C * (2 * Real.pi * ‖ξ‖)) (α := (d : ℝ) - 1)
    (by simp; omega) (by rw [hfin]; linarith) (Eventually.of_forall fun y => ?_)
    (Measurable.aestronglyMeasurable ((measurable_rieszKernel j).mul
      (Real.continuous_sin.measurable.comp
        (measurable_const.mul (continuous_id.inner continuous_const).measurable))))
  by_cases hy : y = 0
  · subst hy; simp [Rd.coord]; positivity
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hs : |Real.sin (2 * Real.pi * ⟪y, ξ⟫)| ≤ 2 * Real.pi * ‖ξ‖ * ‖y‖ := by
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    have := abs_real_inner_le_norm y ξ
    nlinarith [Real.two_pi_pos]
  calc |Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1)| * |Real.sin (2 * Real.pi * ⟪y, ξ⟫)|
      ≤ (C * ‖y‖ ^ (-(d : ℝ))) * (2 * Real.pi * ‖ξ‖ * ‖y‖) :=
        mul_le_mul (hC y hy).1 hs (abs_nonneg _) (by positivity)
    _ = C * (2 * Real.pi * ‖ξ‖) * ‖y‖ ^ (-((d : ℝ) - 1)) := by
        rw [show -((d : ℝ) - 1) = -(d : ℝ) + 1 by ring, Real.rpow_add_one hy0.ne']; ring

/-- **Subgoal** (Theorem 2.6, T2.4d3a, our own argument; the paper cites [Ste70]): for Schwartz
`f`, `|f(x - y) - f(x + y)| |x|^{d+1} ≤ A |y|` when `|y| ≤ 1 ≤ |x|/2` (mean value theorem on
`B̄(x, 1)` and the decay `|w|^{d+1} |Df(w)| ≤ C`). -/
theorem norm_sub_mul_pow_le_of_schwartz {d : ℕ} (f : SchwartzMap (Rd d) ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x y : Rd d, ‖y‖ ≤ 1 → 2 ≤ ‖x‖ →
      ‖f (x - y) - f (x + y)‖ * ‖x‖ ^ (d + 1) ≤ A * ‖y‖ := by
  obtain ⟨C, hC0, hC⟩ := (SchwartzMap.fderivCLM ℝ (Rd d) ℝ f).decay (d + 1) 0
  refine ⟨2 * C * 2 ^ (d + 1), by positivity, fun x y hy hx => ?_⟩
  have hx0 : 0 < ‖x‖ := by linarith
  -- `|Df(w)| ≤ C 2^{d+1} |x|^{-(d+1)}` on `B̄(x, 1)`, since `|w| ≥ |x| - 1 ≥ |x|/2`
  have hD : ∀ w ∈ Metric.closedBall x 1,
      ‖fderiv ℝ f w‖ ≤ C * 2 ^ (d + 1) / ‖x‖ ^ (d + 1) := by
    intro w hw
    have hw' : ‖x‖ / 2 ≤ ‖w‖ := by
      have h1 := norm_sub_norm_le x w
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hw
      linarith
    have hCw := hC w
    rw [norm_iteratedFDeriv_zero, SchwartzMap.fderivCLM_apply] at hCw
    have hpow : (‖x‖ / 2) ^ (d + 1) ≤ ‖w‖ ^ (d + 1) := by gcongr
    have hxp : 0 < (‖x‖ / 2) ^ (d + 1) := by positivity
    rw [le_div_iff₀ (by positivity)]
    calc ‖fderiv ℝ f w‖ * ‖x‖ ^ (d + 1) = 2 ^ (d + 1) * ((‖x‖ / 2) ^ (d + 1) *
          ‖fderiv ℝ f w‖) := by rw [div_pow]; field_simp
      _ ≤ 2 ^ (d + 1) * (‖w‖ ^ (d + 1) * ‖fderiv ℝ f w‖) := by gcongr
      _ ≤ 2 ^ (d + 1) * C := by gcongr
      _ = C * 2 ^ (d + 1) := by ring
  have hmv := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => f.differentiableAt) hD
    (show x + y ∈ Metric.closedBall x 1 by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)
    (show x - y ∈ Metric.closedBall x 1 by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)
  have hxy : x - y - (x + y) = -((2 : ℝ) • y) := by rw [two_smul]; abel
  rw [hxy, norm_neg, norm_smul, Real.norm_two] at hmv
  rw [← le_div_iff₀ (by positivity)]
  calc ‖f (x - y) - f (x + y)‖ ≤ C * 2 ^ (d + 1) / ‖x‖ ^ (d + 1) * (2 * ‖y‖) := hmv
    _ = 2 * C * 2 ^ (d + 1) * ‖y‖ / ‖x‖ ^ (d + 1) := by ring


/-- **Subgoal** (Theorem 2.6, T2.4d3b, our own argument; the paper cites [Ste70]): the tail
`∫_{|x| ≥ R} |x|^{-(d+1)} dx → 0` (dominated by `2^{d+1} (1 + |x|)^{-(d+1)}` for `R ≥ 1`). -/
theorem tendsto_lintegral_compl_ball_inv_pow {d : ℕ} :
    Tendsto (fun R : ℝ => ∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ,
      ENNReal.ofReal ((‖x‖ ^ (d + 1))⁻¹)) atTop (𝓝 0) := by
  have hfr : (Module.finrank ℝ (Rd d) : ℝ) < (d : ℝ) + 1 := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hfin := finite_integral_one_add_norm (μ := (volume : Measure (Rd d))) hfr
  set b : Rd d → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (2 ^ (d + 1)) * ENNReal.ofReal ((1 + ‖x‖) ^ (-((d : ℝ) + 1))) with hb
  have hbi : ∫⁻ x, b x ≠ ⊤ := by
    rw [hb, lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  simp_rw [← lintegral_indicator measurableSet_ball.compl]
  have := tendsto_lintegral_filter_of_dominated_convergence (μ := (volume : Measure (Rd d)))
    (l := atTop) (F := fun R x => (Metric.ball (0 : Rd d) R)ᶜ.indicator
      (fun x => ENNReal.ofReal ((‖x‖ ^ (d + 1))⁻¹)) x) (f := fun _ => 0) b
    (Eventually.of_forall fun R => Measurable.indicator (by fun_prop) measurableSet_ball.compl)
    (by
      filter_upwards [eventually_ge_atTop 1] with R hR
      refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ (Metric.ball (0 : Rd d) R)ᶜ
      · rw [indicator_of_mem hx]
        have hxR : R ≤ ‖x‖ := by simpa using hx
        have hx1 : 1 ≤ ‖x‖ := hR.trans hxR
        have hx0 : 0 < ‖x‖ := by linarith
        show _ ≤ ENNReal.ofReal (2 ^ (d + 1)) * ENNReal.ofReal ((1 + ‖x‖) ^ (-((d : ℝ) + 1)))
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_neg (by positivity), show (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
          inv_mul_le_iff₀ (by positivity), ← mul_pow]
        gcongr
        linarith
      · rw [indicator_of_notMem hx]; exact bot_le)
    hbi
    (ae_of_all _ fun x => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ‖x‖] with R hR
      rw [indicator_of_notMem (by simpa using hR)])
  simpa using this


/-- **Subgoal** (Theorem 2.6, T2.4d3c, our own argument; the paper cites [Ste70]): the full
integral equals the T2.4b limit, so `|J_R(y) - (-i sin(2π⟨y,ξ⟩) f̂(ξ))|` is at most the tail
`∫_{|x| ≥ R} |f(x - y) - f(x + y)| dx`. -/
theorem enorm_ball_odd_sub_le {d : ℕ} (f : SchwartzMap (Rd d) ℝ) (ξ y : Rd d) (R : ℝ) :
    ‖(∫ x in Metric.ball (0 : Rd d) R,
        Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
          (((f (x - y) - f (x + y)) / 2 : ℝ) : ℂ)) -
      -(Complex.I * (Real.sin (2 * Real.pi * ⟪y, ξ⟫) : ℂ)) *
        ∫ x, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * (f x : ℂ)‖ₑ ≤
      ∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ, ‖f (x - y) - f (x + y)‖ₑ := by
  set e := fun x : Rd d => Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) with he_def
  have he : ∀ x, ‖e x‖ = 1 := fun x => by simp [e, Complex.norm_exp]
  have hec : Continuous e := by fun_prop
  set h := fun x => e x * (((f (x - y) - f (x + y)) / 2 : ℝ) : ℂ) with hh
  have hhi : Integrable h := by
    have hI : Integrable (fun x => (((f (x - y) - f (x + y)) / 2 : ℝ) : ℂ)) :=
      ((((f.integrable (μ := volume)).comp_sub_right y).sub
        ((f.integrable (μ := volume)).comp_add_right y)).div_const 2).ofReal
    exact hI.bdd_mul (c := 1) hec.aestronglyMeasurable
      (Eventually.of_forall fun x => (he x).le)
  -- the full integral is the limit `-i sin(2π⟨y,ξ⟩) f̂(ξ)` of the ball integrals (T2.4b)
  have hlim : Tendsto (fun R : ℝ => ∫ x in Metric.ball (0 : Rd d) R, h x) atTop
      (𝓝 (∫ x, h x)) := by
    have hS : ∀ R : ℝ, MeasurableSet (Metric.ball (0 : Rd d) R) := fun R => measurableSet_ball
    simp_rw [← integral_indicator (hS _)]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖h x‖)
      (Eventually.of_forall fun R => hhi.aestronglyMeasurable.indicator (hS R))
      (Eventually.of_forall fun R => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)
      hhi.norm (Eventually.of_forall fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ‖x‖] with R hR
    rw [indicator_of_mem (by simpa using hR)]
  have hfull := tendsto_nhds_unique hlim (tendsto_integral_ball_odd f ξ y)
  rw [← hfull, ← integral_add_compl (measurableSet_ball (x := (0 : Rd d)) (ε := R)) hhi,
    sub_add_cancel_left, enorm_neg]
  refine (enorm_integral_le_lintegral_enorm _).trans
    (setLIntegral_mono' measurableSet_ball.compl fun x _ => ?_)
  rw [hh, enorm_mul, ← ofReal_norm (e x), he, ENNReal.ofReal_one, one_mul,
    ← ofReal_norm, Complex.norm_real, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_div, Real.norm_two]
  have := norm_nonneg (f (x - y) - f (x + y))
  linarith


/-- **Subgoal** (Theorem 2.6, T2.4d3d, our own argument; the paper cites [Ste70]): the part
`|y| < 1`: `∫_{B_1} |K_j(y)| ∫_{|x| ≥ R} |f(x - y) - f(x + y)| dx dy → 0`, bounded by
`(∫_{B_1} |K_j| A |y|) · ∫_{|x| ≥ R} |x|^{-(d+1)}` for `R ≥ 2` (T2.4d3a, T2.4d3b). -/
theorem tendsto_lintegral_ball_one_riesz_odd {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f : SchwartzMap (Rd d) ℝ) :
    Tendsto (fun R : ℝ => ∫⁻ y in Metric.ball (0 : Rd d) 1,
      ‖Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1)‖ₑ *
        ∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ, ‖f (x - y) - f (x + y)‖ₑ) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := rieszKernel_bounds hd j
  obtain ⟨A, hA0, hA⟩ := norm_sub_mul_pow_le_of_schwartz f
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hC0 : 0 ≤ C := by
    obtain ⟨y, hy⟩ : ∃ y : Rd d, y ≠ 0 := exists_ne 0
    have h := (hC y hy).1
    have : 0 < ‖y‖ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (norm_pos_iff.2 hy) _
    nlinarith [abs_nonneg (Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1))]
  set K := fun y : Rd d => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) with hK
  set T : ℝ → ℝ≥0∞ := fun R => ∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ,
    ENNReal.ofReal ((‖x‖ ^ (d + 1))⁻¹) with hT
  -- `|K(y)| A |y| ≲ |y|^{1-d}` is integrable on the unit ball
  have hint : IntegrableOn (fun y => ‖K y‖ * (A * ‖y‖)) (Metric.ball (0 : Rd d) 1) := by
    have hfin : (Module.finrank ℝ (Rd d) : ℝ) = d := by simp
    refine integrableOn_ball_of_norm_le_rpow (C := C * A) (α := (d : ℝ) - 1)
      (by simp; omega) (by rw [hfin]; linarith) (Eventually.of_forall fun y => ?_)
      (((measurable_rieszKernel j).norm.mul (measurable_const.mul measurable_norm)
        ).aestronglyMeasurable)
    by_cases hy : y = 0
    · subst hy; simp [hK, Rd.coord]; positivity
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    calc |K y| * (A * ‖y‖) ≤ (C * ‖y‖ ^ (-(d : ℝ))) * (A * ‖y‖) := by
          gcongr; exact (hC y hy).1
      _ = C * A * ‖y‖ ^ (-((d : ℝ) - 1)) := by
          rw [show -((d : ℝ) - 1) = -(d : ℝ) + 1 by ring, Real.rpow_add_one hy0.ne']; ring
  set c1 : ℝ≥0∞ := ∫⁻ y in Metric.ball (0 : Rd d) 1, ‖K y‖ₑ * ENNReal.ofReal (A * ‖y‖)
    with hc1
  have hc1t : c1 ≠ ⊤ := by
    have h := hint.lintegral_lt_top
    refine (lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_ball fun y _ => ?_) h).ne
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  have hlim := ENNReal.Tendsto.const_mul (tendsto_lintegral_compl_ball_inv_pow (d := d))
    (Or.inr hc1t)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 2] with R hR
  -- pointwise: `|f(x - y) - f(x + y)| ≤ A |y| |x|^{-(d+1)}`
  calc ∫⁻ y in Metric.ball (0 : Rd d) 1, ‖K y‖ₑ *
        ∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ, ‖f (x - y) - f (x + y)‖ₑ
      ≤ ∫⁻ y in Metric.ball (0 : Rd d) 1, ‖K y‖ₑ * (ENNReal.ofReal (A * ‖y‖) * T R) := by
        refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
        gcongr
        rw [hT, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_ball.compl fun x hx => ?_
        have hxR : R ≤ ‖x‖ := by simpa using hx
        have hy1 : ‖y‖ ≤ 1 := (mem_ball_zero_iff.1 hy).le
        have hx0 : 0 < ‖x‖ := by linarith
        have h := hA x y hy1 (hR.trans hxR)
        rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact h
    _ = c1 * T R := by
        simp_rw [← mul_assoc]
        exact lintegral_mul_const _ ((measurable_rieszKernel j).enorm.mul (by fun_prop))


/-- **Subgoal** (Theorem 2.6, T2.4d3e, our own argument; the paper cites [Ste70]): inner shell
bound `∫_{|y| < R, |y - w| ≥ R} |y|^{-d} dy ≤ |B_1| ((R / (R - |w|))^d - 1)` for `|w| < R`,
since the region lies in `B(0, R) \ B(0, R - |w|)` where `|y|^{-d} ≤ (R - |w|)^{-d}`. -/
theorem lintegral_ball_compl_shell_le {d : ℕ} {R : ℝ} (w : Rd d) (hw : ‖w‖ < R) :
    ∫⁻ y in Metric.ball (0 : Rd d) R,
        (Metric.ball w R)ᶜ.indicator (fun y => ENNReal.ofReal (‖y‖ ^ (-(d : ℝ)))) y ≤
      ENNReal.ofReal (volume.real (Metric.ball (0 : Rd d) 1) *
        ((R / (R - ‖w‖)) ^ d - 1)) := by
  set V : ℝ := volume.real (Metric.ball (0 : Rd d) 1) with hVdef
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hball : ∀ ρ : ℝ, 0 < ρ → volume (Metric.ball (0 : Rd d) ρ) = ENNReal.ofReal (ρ ^ d * V) := by
    intro ρ hρ
    rw [Measure.addHaar_ball_of_pos _ _ hρ, finrank_euclideanSpace_fin, hVdef, Measure.real,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  set ρ : ℝ := R - ‖w‖ with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; linarith
  have hR : 0 < R := by linarith [norm_nonneg w]
  have hsub : Metric.ball (0 : Rd d) ρ ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (by rw [hρdef]; linarith [norm_nonneg w])
  have hpt : ∀ y ∈ Metric.ball (0 : Rd d) R,
      (Metric.ball w R)ᶜ.indicator (fun y => ENNReal.ofReal (‖y‖ ^ (-(d : ℝ)))) y ≤
        (Metric.ball (0 : Rd d) ρ)ᶜ.indicator
          (fun _ => ENNReal.ofReal (ρ ^ (-(d : ℝ)))) y := by
    intro y _
    by_cases hyw : y ∈ (Metric.ball w R)ᶜ
    · have hyw' : R ≤ ‖y - w‖ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hyw
      have hyρ : ρ ≤ ‖y‖ := by
        have := norm_sub_le y w
        rw [hρdef]; linarith
      have hy2 : y ∈ (Metric.ball (0 : Rd d) ρ)ᶜ := by simpa using hyρ
      rw [indicator_of_mem hyw, indicator_of_mem hy2]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hρ hyρ (by simp))
    · rw [indicator_of_notMem hyw]; exact bot_le
  refine (setLIntegral_mono' measurableSet_ball hpt).trans ?_
  rw [lintegral_indicator_const measurableSet_ball.compl, Measure.restrict_apply
      measurableSet_ball.compl, inter_comm, ← Set.sdiff_eq,
    measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    hball _ hR, hball _ hρ, ← ENNReal.ofReal_sub _ (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [Real.rpow_neg hρ.le, Real.rpow_natCast, div_pow]
  field_simp


/-- **Subgoal** (Theorem 2.6, T2.4d3f, our own argument; the paper cites [Ste70]): for
`g, |z|^d g ∈ L¹`, `∫_{1 ≤ |y| < R} |y|^{-d} ∫_{|x| ≥ R} |g(x - y)| dx dy → 0`, by Tonelli,
the inner shell bound T2.4d3e (`R ≥ 2|z| + 2`), a volume bound otherwise, and dominated
convergence. -/
theorem tendsto_lintegral_ball_shift_far {d : ℕ} {g : Rd d → ℝ} (hg : Integrable g)
    (hgd : Integrable fun z => ‖z‖ ^ d * ‖g z‖) :
    Tendsto (fun R : ℝ => ∫⁻ y in Metric.ball (0 : Rd d) R ∩ (Metric.ball 0 1)ᶜ,
        ENNReal.ofReal (‖y‖ ^ (-(d : ℝ))) * ∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ, ‖g (x - y)‖ₑ)
      atTop (𝓝 0) := by
  set V : ℝ := volume.real (Metric.ball (0 : Rd d) 1) with hVdef
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hball : ∀ ρ : ℝ, 0 < ρ → volume (Metric.ball (0 : Rd d) ρ) = ENNReal.ofReal (ρ ^ d * V) := by
    intro ρ hρ
    rw [Measure.addHaar_ball_of_pos _ _ hρ, finrank_euclideanSpace_fin, hVdef, Measure.real,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  set B : ℝ → Rd d → ℝ := fun R z =>
    if 2 * ‖z‖ + 2 ≤ R then V * ((R / (R - ‖z‖)) ^ d - 1) else V * (2 * ‖z‖ + 2) ^ d
    with hBdef
  have hBm : ∀ R, Measurable (B R) := fun R =>
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)
  set G : ℝ → ℝ≥0∞ := fun R => ∫⁻ z, ENNReal.ofReal (B R z) * ‖g z‖ₑ with hGdef
  have hgm : AEMeasurable (fun z => ‖g z‖ₑ) volume := hg.aestronglyMeasurable.enorm
  -- Tonelli and the shell bounds
  have hle : ∀ R : ℝ, 0 < R → ∫⁻ y in Metric.ball (0 : Rd d) R ∩ (Metric.ball 0 1)ᶜ,
      ENNReal.ofReal (‖y‖ ^ (-(d : ℝ))) * ∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ, ‖g (x - y)‖ₑ ≤
        G R := by
    intro R hR
    set S := Metric.ball (0 : Rd d) R ∩ (Metric.ball 0 1)ᶜ with hSdef
    have hSm : MeasurableSet S := measurableSet_ball.inter measurableSet_ball.compl
    set Φ : Rd d × Rd d → ℝ≥0∞ := fun p =>
      {q : Rd d × Rd d | R ≤ ‖q.2 + q.1‖}.indicator
        (fun q => ENNReal.ofReal (‖q.1‖ ^ (-(d : ℝ)))) p * ‖g p.2‖ₑ with hΦdef
    have hin : ∀ y, ENNReal.ofReal (‖y‖ ^ (-(d : ℝ))) *
        ∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ, ‖g (x - y)‖ₑ = ∫⁻ z, Φ (y, z) := by
      intro y
      rw [← lintegral_indicator measurableSet_ball.compl,
        ← lintegral_add_right_eq_self _ y, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; funext z
      by_cases hz : R ≤ ‖z + y‖
      · have hz' : z + y ∈ (Metric.ball (0 : Rd d) R)ᶜ := by simpa using hz
        simp [hΦdef, hz, hz']
      · have hz' : z + y ∉ (Metric.ball (0 : Rd d) R)ᶜ := by simpa using hz
        simp [hΦdef, hz, hz']
    simp_rw [hin]
    have hΦm : AEMeasurable Φ ((volume.restrict S).prod volume) := by
      refine AEMeasurable.mul ?_ hgm.comp_snd
      refine (Measurable.indicator (by fun_prop) ?_).aemeasurable
      exact measurableSet_le measurable_const (by fun_prop)
    rw [lintegral_lintegral_swap hΦm]
    refine lintegral_mono fun z => ?_
    simp only [hΦdef]
    rw [lintegral_mul_const' _ _ enorm_ne_top]
    gcongr ?_ * _
    by_cases hzR : 2 * ‖z‖ + 2 ≤ R
    · have hzR' : ‖-z‖ < R := by rw [norm_neg]; linarith [norm_nonneg z]
      have hA := lintegral_ball_compl_shell_le (d := d) (-z) hzR'
      rw [norm_neg] at hA
      have hB : B R z = V * ((R / (R - ‖z‖)) ^ d - 1) := by simp [hBdef, hzR]
      rw [hB]
      refine le_trans ?_ hA
      refine (lintegral_mono_set inter_subset_left).trans (le_of_eq ?_)
      refine setLIntegral_congr_fun measurableSet_ball fun y _ => ?_
      by_cases hz : R ≤ ‖z + y‖
      · have hz' : y ∈ (Metric.ball (-z) R)ᶜ := by
          simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, add_comm] using hz
        rw [indicator_of_mem hz']
        rw [indicator_of_mem (show (y, z) ∈ {q : Rd d × Rd d | R ≤ ‖q.2 + q.1‖} from hz)]
      · have hz' : y ∉ (Metric.ball (-z) R)ᶜ := by
          simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, add_comm] using hz
        rw [indicator_of_notMem hz']
        rw [indicator_of_notMem (show (y, z) ∉ {q : Rd d × Rd d | R ≤ ‖q.2 + q.1‖} from hz)]
    · have hB : B R z = V * (2 * ‖z‖ + 2) ^ d := by simp [hBdef, hzR]
      rw [hB]
      have hpt : ∀ y ∈ S, {q : Rd d × Rd d | R ≤ ‖q.2 + q.1‖}.indicator
          (fun q => ENNReal.ofReal (‖q.1‖ ^ (-(d : ℝ)))) (y, z) ≤ 1 := by
        intro y hy
        have hy1 : 1 ≤ ‖y‖ := by simpa using hy.2
        refine (indicator_le_self _ _ _).trans ?_
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        exact Real.rpow_le_one_of_one_le_of_nonpos hy1 (by simp)
      refine (setLIntegral_mono' hSm hpt).trans ?_
      rw [setLIntegral_const, one_mul]
      have h2 : (0 : ℝ) < 2 * ‖z‖ + 2 := by positivity
      calc volume S ≤ volume (Metric.ball (0 : Rd d) (2 * ‖z‖ + 2)) :=
            measure_mono (inter_subset_left.trans (Metric.ball_subset_ball (by linarith)))
        _ = _ := by rw [hball _ h2, mul_comm]
  -- dominated convergence for `G`
  set k : Rd d → ℝ := fun z => V * 4 ^ d * (‖g z‖ + ‖z‖ ^ d * ‖g z‖) with hkdef
  have hk : Integrable k := ((hg.norm.add hgd).const_mul (V * 4 ^ d))
  have hG : Tendsto G atTop (𝓝 0) := by
    have := tendsto_lintegral_filter_of_dominated_convergence' (μ := volume) (l := atTop)
      (F := fun R z => ENNReal.ofReal (B R z) * ‖g z‖ₑ)
      (f := fun _ => 0) (fun z => ‖k z‖ₑ)
      (Eventually.of_forall fun R => ((hBm R).ennreal_ofReal).aemeasurable.mul hgm)
      (by
        refine Eventually.of_forall fun R => ae_of_all _ fun z => ?_
        set a := ‖z‖
        have ha : 0 ≤ a := norm_nonneg _
        have h2 : (1 + a) ^ d ≤ 2 ^ d * (1 + a ^ d) := by
          rcases le_total a 1 with h | h
          · calc (1 + a) ^ d ≤ 2 ^ d := by gcongr; linarith
              _ ≤ 2 ^ d * (1 + a ^ d) := by
                  have : 0 ≤ a ^ d := by positivity
                  nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) d]
          · calc (1 + a) ^ d ≤ (2 * a) ^ d := by gcongr; linarith
              _ = 2 ^ d * a ^ d := mul_pow _ _ _
              _ ≤ 2 ^ d * (1 + a ^ d) := by gcongr; linarith
        have h4 : (4 : ℝ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
        have h1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
        have had : 0 ≤ a ^ d := by positivity
        have hBk : B R z ≤ V * 4 ^ d * (1 + a ^ d) := by
          by_cases hzR : 2 * a + 2 ≤ R
          · have hB : B R z = V * ((R / (R - a)) ^ d - 1) := by simp [hBdef, a, hzR]
            rw [hB]
            have hRa : 0 < R - a := by linarith
            have hq0 : 0 ≤ R / (R - a) := div_nonneg (by linarith) hRa.le
            have hq : R / (R - a) ≤ 2 := by
              rw [div_le_iff₀ hRa]; linarith
            have : (R / (R - a)) ^ d ≤ 2 ^ d := by gcongr
            have : 2 ^ d ≤ (4 : ℝ) ^ d * (1 + a ^ d) := by
              rw [h4]; nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) d]
            rw [mul_assoc]
            gcongr
            linarith
          · have hB : B R z = V * (2 * a + 2) ^ d := by simp [hBdef, a, hzR]
            rw [hB, mul_assoc]
            gcongr
            calc (2 * a + 2) ^ d = 2 ^ d * (1 + a) ^ d := by rw [← mul_pow]; ring_nf
              _ ≤ 2 ^ d * (2 ^ d * (1 + a ^ d)) := by gcongr
              _ = 4 ^ d * (1 + a ^ d) := by rw [h4]; ring
        rw [← ofReal_norm (k z), ← ofReal_norm (g z)]
        refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal hBk) _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hkz : ‖k z‖ = V * 4 ^ d * (‖g z‖ + a ^ d * ‖g z‖) := by
          show ‖V * 4 ^ d * (‖g z‖ + ‖z‖ ^ d * ‖g z‖)‖ = _
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [hkz]; apply le_of_eq; ring)
      (hk.2.ne)
      (ae_of_all _ fun z => by
        set a := ‖z‖
        have hq : Tendsto (fun R : ℝ => (1 - a / R)⁻¹) atTop (𝓝 ((1 - 0)⁻¹)) :=
          (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).inv₀ (by norm_num)
        have hq' : Tendsto (fun R : ℝ => B R z) atTop (𝓝 (V * (((1 - 0)⁻¹) ^ d - 1))) := by
          refine Tendsto.congr' ?_ (((hq.pow d).sub_const 1).const_mul V)
          filter_upwards [eventually_ge_atTop (2 * a + 2)] with R hR
          have hR0 : 0 < R := by linarith [norm_nonneg z]
          have hRa : R - a ≠ 0 := by linarith [norm_nonneg z]
          have hB : B R z = V * ((R / (R - a)) ^ d - 1) := by simp [hBdef, a, hR]
          rw [hB]
          congr 3
          field_simp
        have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hq')
          (Or.inr (enorm_ne_top : ‖g z‖ₑ ≠ ∞))
        simpa using h2)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG
    (Eventually.of_forall fun _ => bot_le)
    ((eventually_gt_atTop 0).mono fun R hR => hle R hR)


/-- **Subgoal** (Theorem 2.6, T2.4d3: inner part of the interchange:
`∫_{B_R} K_j(y) (J_R(y) - (-i sin(2π⟨y,ξ⟩) f̂(ξ))) dy → 0`; our own argument, the paper cites
[Ste70]: the difference is bounded by `|K_j(y)| ∫_{|x| ≥ R} |f(x - y) - f(x + y)| dx` (T2.4d3c),
split into `|y| < 1` (T2.4d3d) and `1 ≤ |y| < R` (T2.4d3f with `|K_j| ≤ C |y|^{-d}`)). -/
theorem tendsto_ball_rieszKernel_inner_sub {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f : SchwartzMap (Rd d) ℝ) (ξ : Rd d) (hξ : ξ ≠ 0) :
    Tendsto (fun R : ℝ => ∫ y in Metric.ball (0 : Rd d) R,
        ((Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) : ℝ) : ℂ) *
          ((∫ x in Metric.ball (0 : Rd d) R,
            Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
              (((f (x - y) - f (x + y)) / 2 : ℝ) : ℂ)) -
          -(Complex.I * (Real.sin (2 * Real.pi * ⟪y, ξ⟫) : ℂ)) *
            ∫ x, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * (f x : ℂ)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := rieszKernel_bounds hd j
  set g : Rd d → ℝ := fun z => f (-z) with hgdef
  have hfI : Integrable (fun z => f z) := f.integrable
  have hfd : Integrable fun z : Rd d => ‖z‖ ^ d * ‖f z‖ := f.integrable_pow_mul volume d
  have hgI : Integrable g := hfI.comp_neg
  have hgd : Integrable fun z : Rd d => ‖z‖ ^ d * ‖g z‖ := by
    simpa [hgdef] using hfd.comp_neg
  have hN := tendsto_lintegral_ball_one_riesz_odd hd j f
  have hS := tendsto_lintegral_ball_shift_far hfI hfd
  have hT := tendsto_lintegral_ball_shift_far hgI hgd
  -- the `f (x + y)` integral over `|x| ≥ R` is the `g (x - y)` integral after `x ↦ -x`
  have hneg : ∀ R : ℝ, ∀ y : Rd d, ∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ, ‖f (x + y)‖ₑ =
      ∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ, ‖g (x - y)‖ₑ := by
    intro R y
    rw [← lintegral_indicator measurableSet_ball.compl,
      ← lintegral_indicator measurableSet_ball.compl, ← lintegral_neg_eq_self]
    congr 1; funext x
    by_cases hx : x ∈ (Metric.ball (0 : Rd d) R)ᶜ
    · have hx' : -x ∈ (Metric.ball (0 : Rd d) R)ᶜ := by simpa using hx
      rw [indicator_of_mem hx, indicator_of_mem hx']
      simp [hgdef, neg_add_eq_sub]
    · have hx' : -x ∉ (Metric.ball (0 : Rd d) R)ᶜ := by simpa using hx
      rw [indicator_of_notMem hx, indicator_of_notMem hx']
  set k : Rd d → ℝ≥0∞ := fun y => ‖Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1)‖ₑ with hkdef
  set U : ℝ → ℝ≥0∞ := fun R => (∫⁻ y in Metric.ball (0 : Rd d) 1, k y *
        ∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ, ‖f (x - y) - f (x + y)‖ₑ) +
      ENNReal.ofReal C * ((∫⁻ y in Metric.ball (0 : Rd d) R ∩ (Metric.ball 0 1)ᶜ,
          ENNReal.ofReal (‖y‖ ^ (-(d : ℝ))) * ∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ, ‖f (x - y)‖ₑ) +
        ∫⁻ y in Metric.ball (0 : Rd d) R ∩ (Metric.ball 0 1)ᶜ,
          ENNReal.ofReal (‖y‖ ^ (-(d : ℝ))) * ∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ, ‖g (x - y)‖ₑ)
    with hUdef
  have hU : Tendsto U atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = 0 + ENNReal.ofReal C * (0 + 0) by simp]
    exact hN.add (ENNReal.Tendsto.const_mul (hS.add hT) (Or.inr ENNReal.ofReal_ne_top))
  refine tendsto_zero_iff_enorm_tendsto_zero.2 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun _ => bot_le) ?_
  intro R
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  refine (lintegral_mono (g := fun y => k y *
      ∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ, ‖f (x - y) - f (x + y)‖ₑ) fun y => ?_).trans ?_
  · rw [enorm_mul]
    have hky : ‖((Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) : ℝ) : ℂ)‖ₑ = k y := by
      rw [hkdef, ← ofReal_norm, Complex.norm_real, ofReal_norm]
    rw [hky]
    exact mul_le_mul_of_nonneg_left (enorm_ball_odd_sub_le f ξ y R)
      (by simp)
  rw [← lintegral_inter_add_sdiff _ (Metric.ball (0 : Rd d) R)
    (measurableSet_ball (x := 0) (ε := 1))]
  refine add_le_add ?_ ?_
  · exact lintegral_mono_set inter_subset_right
  · rw [Set.sdiff_eq, ← lintegral_add_left (f := fun y => ENNReal.ofReal (‖y‖ ^ (-(d : ℝ))) *
        ∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ, ‖f (x - y)‖ₑ)
      ((by fun_prop : Measurable fun y : Rd d => ENNReal.ofReal (‖y‖ ^ (-(d : ℝ)))).mul
        ((f.continuous.comp (continuous_snd.sub continuous_fst)).measurable.enorm
          |>.lintegral_prod_right')), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (measurableSet_ball.inter measurableSet_ball.compl) fun y hy => ?_
    have hy1 : 1 ≤ ‖y‖ := by simpa using hy.2
    have hy0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
    have hK : k y ≤ ENNReal.ofReal C * ENNReal.ofReal (‖y‖ ^ (-(d : ℝ))) := by
      have hC0 : 0 ≤ C := by
        have := (hC y hy0).1
        have hp : 0 < ‖y‖ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
        nlinarith [abs_nonneg (Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1))]
      rw [hkdef, ← ENNReal.ofReal_mul hC0]
      show ‖_‖ₑ ≤ _
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (hC y hy0).1
    have hM : ∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ, ‖f (x - y) - f (x + y)‖ₑ ≤
        (∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ, ‖f (x - y)‖ₑ) +
          ∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ, ‖g (x - y)‖ₑ := by
      rw [← hneg, ← lintegral_add_left (f := fun x => ‖f (x - y)‖ₑ)
        ((f.continuous.comp (continuous_id.sub continuous_const)).measurable.enorm)]
      exact lintegral_mono fun x => enorm_sub_le
    calc k y * ∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ, ‖f (x - y) - f (x + y)‖ₑ
        ≤ (ENNReal.ofReal C * ENNReal.ofReal (‖y‖ ^ (-(d : ℝ)))) *
          ((∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ, ‖f (x - y)‖ₑ) +
            ∫⁻ x in (Metric.ball (0 : Rd d) R)ᶜ, ‖g (x - y)‖ₑ) := by gcongr
      _ = _ := by ring

/-- **Subgoal** (Theorem 2.6, T2.4d4a: shell bound
`∫_{|y| ≥ R, |y - w| < R} |y|^{-d} dy ≤ |B_1| ((1 + |w|/R)^d - 1)`, since the region lies in
`B(0, R + |w|) \ B(0, R)` where `|y|^{-d} ≤ R^{-d}`). -/
theorem lintegral_compl_ball_shell_le {d : ℕ} {R : ℝ} (hR : 0 < R) (w : Rd d) :
    ∫⁻ y in (Metric.ball (0 : Rd d) R)ᶜ,
        (Metric.ball w R).indicator (fun y => ENNReal.ofReal (‖y‖ ^ (-(d : ℝ)))) y ≤
      ENNReal.ofReal (volume.real (Metric.ball (0 : Rd d) 1) *
        ((1 + ‖w‖ / R) ^ d - 1)) := by
  set V : ℝ := volume.real (Metric.ball (0 : Rd d) 1) with hVdef
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hball : ∀ ρ : ℝ, 0 < ρ → volume (Metric.ball (0 : Rd d) ρ) = ENNReal.ofReal (ρ ^ d * V) := by
    intro ρ hρ
    rw [Measure.addHaar_ball_of_pos _ _ hρ, finrank_euclideanSpace_fin, hVdef, Measure.real,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hRw : 0 < R + ‖w‖ := by positivity
  have hsub : Metric.ball (0 : Rd d) R ⊆ Metric.ball 0 (R + ‖w‖) :=
    Metric.ball_subset_ball (by linarith [norm_nonneg w])
  have hpt : ∀ y ∈ (Metric.ball (0 : Rd d) R)ᶜ,
      (Metric.ball w R).indicator (fun y => ENNReal.ofReal (‖y‖ ^ (-(d : ℝ)))) y ≤
        (Metric.ball (0 : Rd d) (R + ‖w‖)).indicator
          (fun _ => ENNReal.ofReal (R ^ (-(d : ℝ)))) y := by
    intro y hy
    have hyR : R ≤ ‖y‖ := by simpa using hy
    by_cases hyw : y ∈ Metric.ball w R
    · have hy2 : y ∈ Metric.ball (0 : Rd d) (R + ‖w‖) := by
        rw [Metric.mem_ball, dist_zero_right]
        rw [Metric.mem_ball, dist_eq_norm] at hyw
        have := norm_sub_le_norm_sub_add_norm_sub y w 0
        simp only [sub_zero] at this
        linarith
      rw [indicator_of_mem hyw, indicator_of_mem hy2]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hR hyR (by simp))
    · rw [indicator_of_notMem hyw]; exact bot_le
  refine (setLIntegral_mono' measurableSet_ball.compl hpt).trans ?_
  rw [lintegral_indicator_const measurableSet_ball, Measure.restrict_apply measurableSet_ball,
    ← Set.sdiff_eq, measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    hball _ hRw, hball _ hR, ← ENNReal.ofReal_sub _ (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h1 : (1 + ‖w‖ / R) ^ d = (R + ‖w‖) ^ d / R ^ d := by
    rw [← div_pow]; congr 1; field_simp
  rw [Real.rpow_neg hR.le, Real.rpow_natCast, h1]
  field_simp

/-- **Subgoal** (Theorem 2.6, T2.4d4b: for `g, |z|^d g ∈ L¹`,
`∫_{|y| ≥ R} |y|^{-d} ∫_{|x| < R} |g(x - y)| dx dy → 0`, by Tonelli, the shell bound T2.4d4a and
dominated convergence). -/
theorem tendsto_lintegral_compl_ball_shift {d : ℕ} {g : Rd d → ℝ} (hg : Integrable g)
    (hgd : Integrable fun z => ‖z‖ ^ d * ‖g z‖) :
    Tendsto (fun R : ℝ => ∫⁻ y in (Metric.ball (0 : Rd d) R)ᶜ,
        ENNReal.ofReal (‖y‖ ^ (-(d : ℝ))) * ∫⁻ x in Metric.ball (0 : Rd d) R, ‖g (x - y)‖ₑ)
      atTop (𝓝 0) := by
  set V : ℝ := volume.real (Metric.ball (0 : Rd d) 1) with hVdef
  have hV0 : 0 ≤ V := measureReal_nonneg
  set G : ℝ → ℝ≥0∞ := fun R =>
    ∫⁻ z, ENNReal.ofReal (V * ((1 + ‖z‖ / R) ^ d - 1)) * ‖g z‖ₑ with hGdef
  have hgm : AEMeasurable (fun z => ‖g z‖ₑ) volume := hg.aestronglyMeasurable.enorm
  -- Tonelli and the shell bound
  have hle : ∀ R : ℝ, 0 < R → ∫⁻ y in (Metric.ball (0 : Rd d) R)ᶜ,
      ENNReal.ofReal (‖y‖ ^ (-(d : ℝ))) * ∫⁻ x in Metric.ball (0 : Rd d) R, ‖g (x - y)‖ₑ ≤
        G R := by
    intro R hR
    set Φ : Rd d × Rd d → ℝ≥0∞ := fun p =>
      {q : Rd d × Rd d | ‖q.2 + q.1‖ < R}.indicator
        (fun q => ENNReal.ofReal (‖q.1‖ ^ (-(d : ℝ)))) p * ‖g p.2‖ₑ with hΦdef
    have hin : ∀ y, ENNReal.ofReal (‖y‖ ^ (-(d : ℝ))) *
        ∫⁻ x in Metric.ball (0 : Rd d) R, ‖g (x - y)‖ₑ = ∫⁻ z, Φ (y, z) := by
      intro y
      rw [← lintegral_indicator measurableSet_ball,
        ← lintegral_add_right_eq_self _ y, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; funext z
      by_cases hz : ‖z + y‖ < R
      · simp [hΦdef, hz]
      · simp [hΦdef, hz]
    simp_rw [hin]
    have hΦm : AEMeasurable Φ ((volume.restrict (Metric.ball (0 : Rd d) R)ᶜ).prod volume) := by
      refine AEMeasurable.mul ?_ hgm.comp_snd
      refine (Measurable.indicator (by fun_prop) ?_).aemeasurable
      exact measurableSet_lt (by fun_prop) measurable_const
    rw [lintegral_lintegral_swap hΦm]
    refine lintegral_mono fun z => ?_
    simp only [hΦdef]
    rw [lintegral_mul_const' _ _ enorm_ne_top]
    gcongr ?_ * _
    have hA := lintegral_compl_ball_shell_le (d := d) hR (-z)
    rw [norm_neg] at hA
    refine le_trans (le_of_eq ?_) hA
    refine setLIntegral_congr_fun measurableSet_ball.compl fun y _ => ?_
    by_cases hz : ‖z + y‖ < R
    · have hz' : y ∈ Metric.ball (-z) R := by
        rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, add_comm]; exact hz
      rw [indicator_of_mem hz']
      rw [indicator_of_mem (show (y, z) ∈ {q : Rd d × Rd d | ‖q.2 + q.1‖ < R} from hz)]
    · have hz' : y ∉ Metric.ball (-z) R := by
        rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, add_comm]; exact hz
      rw [indicator_of_notMem hz']
      rw [indicator_of_notMem (show (y, z) ∉ {q : Rd d × Rd d | ‖q.2 + q.1‖ < R} from hz)]
  -- dominated convergence for `G`
  set k : Rd d → ℝ := fun z => V * 2 ^ d * (‖g z‖ + ‖z‖ ^ d * ‖g z‖) with hkdef
  have hk : Integrable k := ((hg.norm.add hgd).const_mul (V * 2 ^ d))
  have hG : Tendsto G atTop (𝓝 0) := by
    have := tendsto_lintegral_filter_of_dominated_convergence' (μ := volume) (l := atTop)
      (F := fun R z => ENNReal.ofReal (V * ((1 + ‖z‖ / R) ^ d - 1)) * ‖g z‖ₑ)
      (f := fun _ => 0) (fun z => ‖k z‖ₑ)
      (Eventually.of_forall fun R =>
        ((by fun_prop : Measurable fun z : Rd d =>
          ENNReal.ofReal (V * ((1 + ‖z‖ / R) ^ d - 1)))).aemeasurable.mul hgm)
      (by
        filter_upwards [eventually_ge_atTop 1] with R hR
        refine ae_of_all _ fun z => ?_
        have hR0 : 0 < R := by linarith
        set a := ‖z‖
        have ha : 0 ≤ a := norm_nonneg _
        have h1 : (1 + a / R) ^ d ≤ (1 + a) ^ d := by
          gcongr; exact div_le_self ha hR
        have h2 : (1 + a) ^ d ≤ 2 ^ d * (1 + a ^ d) := by
          rcases le_total a 1 with h | h
          · calc (1 + a) ^ d ≤ 2 ^ d := by gcongr; linarith
              _ ≤ 2 ^ d * (1 + a ^ d) := by
                  have : 0 ≤ a ^ d := by positivity
                  nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) d]
          · calc (1 + a) ^ d ≤ (2 * a) ^ d := by gcongr; linarith
              _ = 2 ^ d * a ^ d := mul_pow _ _ _
              _ ≤ 2 ^ d * (1 + a ^ d) := by gcongr; linarith
        have h3 : 1 ≤ (1 + a / R) ^ d := one_le_pow₀ (by
          have : 0 ≤ a / R := by positivity
          linarith)
        rw [← ofReal_norm (k z), ← ofReal_norm (g z), ← ENNReal.ofReal_mul (by
          have : 0 ≤ (1 + a / R) ^ d - 1 := by linarith
          positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hkz : ‖k z‖ = V * 2 ^ d * (‖g z‖ + a ^ d * ‖g z‖) := by
          show ‖V * 2 ^ d * (‖g z‖ + ‖z‖ ^ d * ‖g z‖)‖ = _
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [hkz]
        have hgz : 0 ≤ ‖g z‖ := norm_nonneg _
        have : (1 + a / R) ^ d - 1 ≤ 2 ^ d * (1 + a ^ d) := by linarith
        calc V * ((1 + a / R) ^ d - 1) * ‖g z‖ ≤ V * (2 ^ d * (1 + a ^ d)) * ‖g z‖ := by
              gcongr
          _ = V * 2 ^ d * (‖g z‖ + a ^ d * ‖g z‖) := by ring)
      (hk.2.ne)
      (ae_of_all _ fun z => by
        have h0 : Tendsto (fun R : ℝ => ‖z‖ / R) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have h1 : Tendsto (fun R : ℝ => V * ((1 + ‖z‖ / R) ^ d - 1)) atTop
            (𝓝 (V * ((1 + 0) ^ d - 1))) :=
          (((tendsto_const_nhds.add h0).pow d).sub_const 1).const_mul V
        have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1)
          (Or.inr (enorm_ne_top : ‖g z‖ₑ ≠ ∞))
        simpa using h2)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG
    (Eventually.of_forall fun _ => bot_le)
    ((eventually_gt_atTop 0).mono fun R hR => hle R hR)

/-- **Subgoal** (Theorem 2.6, T2.4d4: tail estimate `∫_{|y| ≥ R} K_j(y) J_R(y) dy → 0`). -/
theorem tendsto_compl_ball_rieszKernel_inner {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f : SchwartzMap (Rd d) ℝ) (ξ : Rd d) (hξ : ξ ≠ 0) :
    Tendsto (fun R : ℝ => ∫ y in (Metric.ball (0 : Rd d) R)ᶜ,
        ((Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) : ℝ) : ℂ) *
          ∫ x in Metric.ball (0 : Rd d) R,
            Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
              (((f (x - y) - f (x + y)) / 2 : ℝ) : ℂ))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := rieszKernel_bounds hd j
  set g : Rd d → ℝ := fun z => f (-z) with hgdef
  have hfI : Integrable (fun z => f z) := f.integrable
  have hfd : Integrable fun z : Rd d => ‖z‖ ^ d * ‖f z‖ := f.integrable_pow_mul volume d
  have hgI : Integrable g := hfI.comp_neg
  have hgd : Integrable fun z : Rd d => ‖z‖ ^ d * ‖g z‖ := by
    simpa [hgdef] using hfd.comp_neg
  have hS := tendsto_lintegral_compl_ball_shift hfI hfd
  have hT := tendsto_lintegral_compl_ball_shift hgI hgd
  -- the inner `f (x + y)` integral is the `g (x - y)` integral after `x ↦ -x`
  have hneg : ∀ R : ℝ, ∀ y : Rd d, ∫⁻ x in Metric.ball (0 : Rd d) R, ‖f (x + y)‖ₑ =
      ∫⁻ x in Metric.ball (0 : Rd d) R, ‖g (x - y)‖ₑ := by
    intro R y
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
      ← lintegral_neg_eq_self]
    congr 1; funext x
    by_cases hx : x ∈ Metric.ball (0 : Rd d) R
    · have hx' : -x ∈ Metric.ball (0 : Rd d) R := by simpa using hx
      rw [indicator_of_mem hx, indicator_of_mem hx']
      simp [hgdef, neg_add_eq_sub]
    · have hx' : -x ∉ Metric.ball (0 : Rd d) R := by simpa using hx
      rw [indicator_of_notMem hx, indicator_of_notMem hx']
  set E : ℝ → ℝ≥0∞ := fun R => ∫⁻ y in (Metric.ball (0 : Rd d) R)ᶜ,
      ‖((Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) : ℝ) : ℂ) *
          ∫ x in Metric.ball (0 : Rd d) R,
            Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
              (((f (x - y) - f (x + y)) / 2 : ℝ) : ℂ)‖ₑ with hEdef
  have hmeas : ∀ (R : ℝ) (h : Rd d → ℝ), Continuous h → Measurable fun y : Rd d =>
      ∫⁻ x in Metric.ball (0 : Rd d) R, ‖h (x - y)‖ₑ := by
    intro R h hh
    exact ((hh.comp (continuous_snd.sub continuous_fst)).measurable.enorm).lintegral_prod_right'
  have hEle : ∀ R : ℝ, 0 < R → E R ≤ ENNReal.ofReal C *
      ((∫⁻ y in (Metric.ball (0 : Rd d) R)ᶜ, ENNReal.ofReal (‖y‖ ^ (-(d : ℝ))) *
          ∫⁻ x in Metric.ball (0 : Rd d) R, ‖f (x - y)‖ₑ) +
        ∫⁻ y in (Metric.ball (0 : Rd d) R)ᶜ, ENNReal.ofReal (‖y‖ ^ (-(d : ℝ))) *
          ∫⁻ x in Metric.ball (0 : Rd d) R, ‖g (x - y)‖ₑ) := by
    intro R hR
    rw [← lintegral_add_left (f := fun y => ENNReal.ofReal (‖y‖ ^ (-(d : ℝ))) *
        ∫⁻ x in Metric.ball (0 : Rd d) R, ‖f (x - y)‖ₑ)
      ((by fun_prop : Measurable fun y : Rd d => ENNReal.ofReal (‖y‖ ^ (-(d : ℝ)))).mul
        (hmeas R _ f.continuous)), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball.compl fun y hy => ?_
    have hyR : R ≤ ‖y‖ := by simpa using hy
    have hy0 : y ≠ 0 := norm_pos_iff.1 (hR.trans_le hyR)
    rw [enorm_mul]
    have hK : ‖((Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) : ℝ) : ℂ)‖ₑ ≤
        ENNReal.ofReal C * ENNReal.ofReal (‖y‖ ^ (-(d : ℝ))) := by
      rw [← ENNReal.ofReal_mul' (by positivity), ← ofReal_norm, Complex.norm_real,
        Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (hC y hy0).1
    have hJ : ‖∫ x in Metric.ball (0 : Rd d) R,
        Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
          (((f (x - y) - f (x + y)) / 2 : ℝ) : ℂ)‖ₑ ≤
        (∫⁻ x in Metric.ball (0 : Rd d) R, ‖f (x - y)‖ₑ) +
          ∫⁻ x in Metric.ball (0 : Rd d) R, ‖g (x - y)‖ₑ := by
      rw [← hneg, ← lintegral_add_left (f := fun x => ‖f (x - y)‖ₑ)
        ((f.continuous.comp (continuous_id.sub continuous_const)).measurable.enorm)]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
      rw [enorm_mul, ← Complex.ofReal_neg, ← ofReal_norm (Complex.exp _),
        Complex.norm_exp_ofReal_mul_I,
        ENNReal.ofReal_one, one_mul, ← ofReal_norm, Complex.norm_real, ← ofReal_norm,
        ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_div, Real.norm_two]
      have := norm_sub_le (f (x - y)) (f (x + y))
      have h0 : 0 ≤ ‖f (x - y) - f (x + y)‖ := norm_nonneg _
      linarith
    calc ‖((Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) : ℝ) : ℂ)‖ₑ * ‖∫ x in Metric.ball (0 : Rd d) R,
          Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
            (((f (x - y) - f (x + y)) / 2 : ℝ) : ℂ)‖ₑ
        ≤ ENNReal.ofReal C * ENNReal.ofReal (‖y‖ ^ (-(d : ℝ))) *
          ((∫⁻ x in Metric.ball (0 : Rd d) R, ‖f (x - y)‖ₑ) +
            ∫⁻ x in Metric.ball (0 : Rd d) R, ‖g (x - y)‖ₑ) := by gcongr
      _ = _ := by ring
  have hE : Tendsto E atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) (hS.add hT)
      (Or.inr ENNReal.ofReal_ne_top)
    rw [add_zero, mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => bot_le) ((eventually_gt_atTop 0).mono hEle)
  have hEr : Tendsto (fun R => (E R).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE
    rw [ENNReal.toReal_zero] at this
    exact this
  refine squeeze_zero_norm (fun R => ?_) hEr
  refine (norm_integral_le_lintegral_norm _).trans (le_of_eq ?_)
  simp only [hEdef, ofReal_norm]

/-- **Subgoal** (Theorem 2.6, T2.4d5: splitting
`∫ k J - ∫_B k s = ∫_B k (J - s) + ∫_{Bᶜ} k J`). -/
theorem integral_sub_setIntegral_split {d : ℕ} {B : Set (Rd d)} (hB : MeasurableSet B)
    {k J s : Rd d → ℂ} (hI : Integrable fun y => k y * J y)
    (hS : IntegrableOn (fun y => k y * s y) B) :
    (∫ y, k y * J y) - ∫ y in B, k y * s y =
      (∫ y in B, k y * (J y - s y)) + ∫ y in Bᶜ, k y * J y := by
  rw [← integral_add_compl hB hI]
  have : ∫ y in B, k y * (J y - s y) = (∫ y in B, k y * J y) - ∫ y in B, k y * s y := by
    rw [← integral_sub hI.integrableOn hS]; congr 1 with y; ring
  rw [this]; ring

/-- **Subgoal** (Theorem 2.6, T2.4d: interchange of `R → ∞` with the `y`-integral in T2.4a:
the difference from `c_d ∫_{B_R} K_j(y) sin(2π⟨y,ξ⟩) dy · (-i f̂(ξ))` tends to `0` (T2.4b pointwise,
tail estimate)). -/
theorem tendsto_riesz_ball_sub {d : ℕ} (hd : 0 < d) (j : Fin d) (f : SchwartzMap (Rd d) ℝ)
    (ξ : Rd d) (hξ : ξ ≠ 0) :
    Tendsto (fun R : ℝ =>
        ((Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) : ℝ) : ℂ) *
          (∫ y, ((Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) : ℝ) : ℂ) *
            ∫ x in Metric.ball (0 : Rd d) R,
              Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
                (((f (x - y) - f (x + y)) / 2 : ℝ) : ℂ)) -
        ((Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
          ∫ y in Metric.ball (0 : Rd d) R,
            Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * Real.sin (2 * Real.pi * ⟪y, ξ⟫) : ℝ) : ℂ) *
          -(Complex.I * ∫ x, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * (f x : ℂ)))
      atTop (𝓝 0) := by
  set c : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)
  set fh := ∫ x, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * (f x : ℂ)
  set K := fun y : Rd d => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) with hK
  set S := fun y : Rd d => Real.sin (2 * Real.pi * ⟪y, ξ⟫) with hS
  set JR := fun (R : ℝ) (y : Rd d) => ∫ x in Metric.ball (0 : Rd d) R,
    Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
      (((f (x - y) - f (x + y)) / 2 : ℝ) : ℂ) with hJR
  have h1 := tendsto_ball_rieszKernel_inner_sub hd j f ξ hξ
  have h2 := tendsto_compl_ball_rieszKernel_inner hd j f ξ hξ
  have h := ((h1.add h2).const_mul (c : ℂ))
  rw [add_zero, mul_zero] at h
  refine h.congr fun R => ?_
  have hI := integrable_rieszKernel_mul_inner hd j f ξ R
  have hS' : IntegrableOn (fun y => ((K y : ℂ)) * (-(Complex.I * (S y : ℂ)) * fh))
      (Metric.ball (0 : Rd d) R) := by
    have := (Integrable.ofReal (integrableOn_rieszKernel_sin hd j ξ R)).mul_const
      (-(Complex.I * fh))
    refine IntegrableOn.congr_fun this (fun y _ => ?_) measurableSet_ball
    show ((K y * S y : ℝ) : ℂ) * -(Complex.I * fh) = (K y : ℂ) * (-(Complex.I * (S y : ℂ)) * fh)
    rw [Complex.ofReal_mul]; ring
  have hsin : (((∫ y in Metric.ball (0 : Rd d) R, K y * S y) : ℝ) : ℂ) * -(Complex.I * fh) =
      ∫ y in Metric.ball (0 : Rd d) R, (K y : ℂ) * (-(Complex.I * (S y : ℂ)) * fh) := by
    rw [← integral_complex_ofReal, ← integral_mul_const]
    congr 1 with y; rw [Complex.ofReal_mul]; ring
  symm
  rw [Complex.ofReal_mul, mul_assoc, hsin, ← mul_sub,
    integral_sub_setIntegral_split measurableSet_ball hI hS']

/-- **Subgoal** (Theorem 2.6, T2.4: the Fourier multiplier of `R_j` is `-i ξ_j/|ξ|` (with
`f̂(ξ) = ∫ e^{-2πi⟨x,ξ⟩} f`), in the weak form `∫ (R_j f) ĝ = ∫ f̂ (multiplier · g)` against
Schwartz `g` — stated through the `L²` pairing of the Fourier transforms). -/
theorem fourier_rieszTransform {d : ℕ} (hd : 0 < d) (j : Fin d) (f : SchwartzMap (Rd d) ℝ)
    (ξ : Rd d) (hξ : ξ ≠ 0) :
    Tendsto (fun R : ℝ => ∫ x in Metric.ball (0 : Rd d) R,
        Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * (rieszTransform d j f x : ℂ))
      atTop (𝓝 (-(Complex.I * (Rd.coord j ξ / ‖ξ‖ : ℝ)) *
        ∫ x, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * (f x : ℂ))) := by
  have hc := ((Complex.continuous_ofReal.tendsto _).comp
    (tendsto_rieszKernel_sin hd j ξ hξ)).mul_const
      (-(Complex.I * ∫ x, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * (f x : ℂ)))
  have h := (tendsto_riesz_ball_sub hd j f ξ hξ).add hc
  simp only [Function.comp_apply, sub_add_cancel, zero_add] at h
  rw [show -(Complex.I * ((Rd.coord j ξ / ‖ξ‖ : ℝ) : ℂ)) *
      ∫ x, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * (f x : ℂ) =
      ((Rd.coord j ξ / ‖ξ‖ : ℝ) : ℂ) *
      -(Complex.I * ∫ x, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * (f x : ℂ))
    by ring]
  exact h.congr fun R => (integral_ball_rieszTransform hd j f ξ R).symm

/-- **Subgoal** (Theorem 2.6, T2.5a, our own argument following [Ste70, Ch. II §4.2]; the paper
cites [Ste70]): `|∫_{B_M} y_j / |y|^{d+1} sin(2π⟨y,ξ⟩) dy|` is bounded uniformly in `M` and
`ξ` (polar formula T2.4c1 and the uniform bound T2.4c6 on `∫_0^X sin u / u du`). -/
theorem exists_bound_integral_ball_rieszKernel_sin {d : ℕ} (hd : 0 < d) (j : Fin d) :
    ∃ B : ℝ, ∀ (M : ℝ) (ξ : Rd d), |∫ y in Metric.ball (0 : Rd d) M,
        Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * Real.sin (2 * Real.pi * ⟪y, ξ⟫)| ≤ B := by
  set σ := (volume : Measure (Rd d)).toSphere
  obtain ⟨C, hC⟩ := exists_bound_integral_sin_div
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hcoord : ∀ ω : Metric.sphere (0 : Rd d) 1, |Rd.coord j (ω : Rd d)| ≤ 1 := by
    intro ω
    have h1 : ‖(ω : Rd d)‖ = 1 := by simp
    calc |Rd.coord j (ω : Rd d)| ≤ ‖(ω : Rd d)‖ * ‖Rd.basisVec j‖ := by
          unfold Rd.coord; exact abs_real_inner_le_norm _ _
      _ = 1 := by rw [h1, one_mul]; simp [Rd.basisVec]
  refine ⟨C * σ.real univ, fun M ξ => ?_⟩
  rcases le_or_gt M 0 with hM | hM
  · rw [Metric.ball_eq_empty.2 hM, Measure.restrict_empty, integral_zero_measure, abs_zero]
    positivity
  rw [integral_ball_rieszKernel_sin_eq_sphere hd j ξ hM, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun ω => ?_)
  rw [integral_sin_mul_div_eq, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |Rd.coord j (ω : Rd d)| * |∫ u in (0 : ℝ)..(2 * Real.pi * ⟪(ω : Rd d), ξ⟫ * M),
        Real.sin u / u| ≤ 1 * C := mul_le_mul (hcoord ω) (hC _) (abs_nonneg _) zero_le_one
    _ = C := one_mul C


/-- **Subgoal** (Theorem 2.6, T2.5b, our own argument following [Ste70]; the paper cites
[Ste70]): Fourier inversion for the odd difference: `(f(x - y) - f(x + y)) / 2 =
∫ e^{2πi⟨ξ,x⟩} (-i sin(2π⟨y,ξ⟩)) f̂(ξ) dξ`. -/
theorem ofReal_odd_eq_integral_fourier {d : ℕ} (f : SchwartzMap (Rd d) ℝ) (x y : Rd d) :
    ((((f (x - y) - f (x + y)) / 2 : ℝ)) : ℂ) =
      ∫ ξ, Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) *
        (-(Complex.I * (Real.sin (2 * Real.pi * ⟪y, ξ⟫) : ℂ))) * 𝓕 (fun z => (f z : ℂ)) ξ := by
  set fc : SchwartzMap (Rd d) ℂ := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f
  have hfc : (fc : Rd d → ℂ) = fun z => (f z : ℂ) := rfl
  have hFi : Integrable (𝓕 (fun z => (f z : ℂ))) := by
    rw [← hfc, ← SchwartzMap.fourier_coe]; exact (𝓕 fc).integrable
  have hinv := fc.continuous.fourierInv_fourier_eq fc.integrable
    (by rw [hfc]; exact hFi)
  rw [hfc] at hinv
  have hpt : ∀ w : Rd d, (f w : ℂ) = ∫ ξ, Complex.exp ((2 * Real.pi * ⟪ξ, w⟫ : ℝ) * Complex.I) *
      𝓕 (fun z => (f z : ℂ)) ξ := by
    intro w
    have := congrFun hinv w
    rw [Real.fourierInv_eq'] at this
    rw [← this]
    simp only [smul_eq_mul]
  have hint : ∀ w : Rd d, Integrable fun ξ =>
      Complex.exp ((2 * Real.pi * ⟪ξ, w⟫ : ℝ) * Complex.I) * 𝓕 (fun z => (f z : ℂ)) ξ := by
    intro w
    refine hFi.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun ξ => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_ofNat]
  rw [hpt (x - y), hpt (x + y), ← integral_sub (hint _) (hint _), ← integral_div]
  congr 1 with ξ
  have e1 : ((2 * Real.pi * ⟪ξ, x - y⟫ : ℝ) : ℂ) =
      (2 * Real.pi * ⟪ξ, x⟫ : ℝ) - (2 * Real.pi * ⟪y, ξ⟫ : ℝ) := by
    rw [inner_sub_right, real_inner_comm y ξ]; push_cast; ring
  have e2 : ((2 * Real.pi * ⟪ξ, x + y⟫ : ℝ) : ℂ) =
      (2 * Real.pi * ⟪ξ, x⟫ : ℝ) + (2 * Real.pi * ⟪y, ξ⟫ : ℝ) := by
    rw [inner_add_right, real_inner_comm y ξ]; push_cast; ring
  rw [e1, e2, Complex.ofReal_sin, Complex.sin]
  generalize ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) = a
  generalize ((2 * Real.pi * ⟪y, ξ⟫ : ℝ) : ℂ) = b
  generalize 𝓕 (fun z => (f z : ℂ)) ξ = F
  rw [sub_mul, add_mul, Complex.exp_sub, Complex.exp_add, neg_mul, Complex.exp_neg]
  generalize Complex.exp (a * Complex.I) = A
  have hb : Complex.exp (b * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  generalize Complex.exp (b * Complex.I) = E at hb ⊢
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  field_simp
  linear_combination (A * F * (1 - E ^ 2)) * hI


/-- **Subgoal** (Theorem 2.6, T2.5c, our own argument following [Ste70]; the paper cites
[Ste70]): on a ball, `∫_{B_M} K_j(y) (f(x - y) - f(x + y)) / 2 dy = ∫ e^{2πi⟨ξ,x⟩}
(-i ∫_{B_M} K_j(y) sin(2π⟨y,ξ⟩) dy) f̂(ξ) dξ` (T2.5b and Fubini, `|K_j sin| ≲ |ξ| |y|^{1-d}`). -/
theorem integral_ball_rieszOdd_eq_fourier {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f : SchwartzMap (Rd d) ℝ)
    (x : Rd d) (M : ℝ) :
    ((∫ y in Metric.ball (0 : Rd d) M,
        Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * ((f (x - y) - f (x + y)) / 2) : ℝ) : ℂ) =
      ∫ ξ, Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) *
        (-(Complex.I * ((∫ y in Metric.ball (0 : Rd d) M,
          Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * Real.sin (2 * Real.pi * ⟪y, ξ⟫) : ℝ) : ℂ))) *
        𝓕 (fun z => (f z : ℂ)) ξ := by
  set K : Rd d → ℝ := fun y => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) with hKdef
  set Fh : Rd d → ℂ := 𝓕 (fun z => (f z : ℂ)) with hFh
  set fc : SchwartzMap (Rd d) ℂ := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f
  have hfc : (fc : Rd d → ℂ) = fun z => (f z : ℂ) := rfl
  have hFS : Fh = ⇑(𝓕 fc : SchwartzMap (Rd d) ℂ) := by rw [hFh, ← hfc, SchwartzMap.fourier_coe]
  have hFc : Continuous Fh := by rw [hFS]; exact (𝓕 fc : SchwartzMap (Rd d) ℂ).continuous
  have hFi : Integrable fun ξ : Rd d => ‖ξ‖ ^ 1 * ‖Fh ξ‖ := by
    rw [hFS]; exact (𝓕 fc : SchwartzMap (Rd d) ℂ).integrable_pow_mul volume 1
  obtain ⟨C, hC⟩ := rieszKernel_bounds hd j
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hC0 : 0 ≤ C := by
    obtain ⟨y, hy⟩ : ∃ y : Rd d, y ≠ 0 := exists_ne 0
    have h := (hC y hy).1
    have : 0 < ‖y‖ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (norm_pos_iff.2 hy) _
    nlinarith [abs_nonneg (Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1))]
  have hfin : (Module.finrank ℝ (Rd d) : ℝ) = d := by simp
  set k : Rd d → ℝ := fun y => C * (2 * Real.pi) * ‖y‖ ^ (-((d : ℝ) - 1)) with hkdef
  have hk : IntegrableOn k (Metric.ball (0 : Rd d) M) := by
    refine integrableOn_ball_of_norm_le_rpow (C := C * (2 * Real.pi)) (α := (d : ℝ) - 1)
      (by simp; omega) (by rw [hfin]; linarith) (Eventually.of_forall fun y => ?_)
      (by fun_prop)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hKs : ∀ y ξ : Rd d, |K y * Real.sin (2 * Real.pi * ⟪y, ξ⟫)| ≤ k y * ‖ξ‖ := by
    intro y ξ
    by_cases hy : y = 0
    · subst hy; simp [hKdef, Rd.coord, hkdef]
      positivity
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    rw [abs_mul]
    have hs : |Real.sin (2 * Real.pi * ⟪y, ξ⟫)| ≤ 2 * Real.pi * ‖ξ‖ * ‖y‖ := by
      refine Real.abs_sin_le_abs.trans ?_
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
      have := abs_real_inner_le_norm y ξ
      nlinarith [Real.two_pi_pos]
    calc |K y| * |Real.sin (2 * Real.pi * ⟪y, ξ⟫)|
        ≤ (C * ‖y‖ ^ (-(d : ℝ))) * (2 * Real.pi * ‖ξ‖ * ‖y‖) :=
          mul_le_mul (hC y hy).1 hs (abs_nonneg _) (by positivity)
      _ = k y * ‖ξ‖ := by
          simp only [hkdef]
          rw [show -((d : ℝ) - 1) = -(d : ℝ) + 1 by ring, Real.rpow_add hy0, Real.rpow_one]; ring
  set G : Rd d → Rd d → ℂ := fun y ξ => Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) *
    (-Complex.I) * Fh ξ * ((K y * Real.sin (2 * Real.pi * ⟪y, ξ⟫) : ℝ) : ℂ) with hGdef
  have hGi : Integrable (Function.uncurry G)
      ((volume.restrict (Metric.ball (0 : Rd d) M)).prod volume) := by
    refine Integrable.mono' (hk.mul_prod hFi) ?_ (Eventually.of_forall fun p => ?_)
    · refine (Measurable.aestronglyMeasurable ?_)
      have hKm : Measurable K := measurable_rieszKernel j
      simp only [hGdef]
      refine Measurable.mul (by fun_prop) (Complex.measurable_ofReal.comp ?_)
      exact (hKm.comp measurable_fst).mul (by fun_prop)
    · obtain ⟨y, ξ⟩ := p
      simp only [Function.uncurry, hGdef, norm_mul, norm_neg, Complex.norm_I,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, pow_one]
      calc 1 * 1 * ‖Fh ξ‖ * (|K y| * |Real.sin (2 * Real.pi * ⟪y, ξ⟫)|)
          ≤ 1 * 1 * ‖Fh ξ‖ * (k y * ‖ξ‖) := 
            mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact hKs y ξ) (by positivity)
        _ = k y * (‖ξ‖ * ‖Fh ξ‖) := by ring
  have hpt : ∀ y : Rd d, ((K y * ((f (x - y) - f (x + y)) / 2) : ℝ) : ℂ) = ∫ ξ, G y ξ := by
    intro y
    rw [Complex.ofReal_mul, ofReal_odd_eq_integral_fourier, ← integral_const_mul]
    congr 1 with ξ
    simp only [hGdef, hFh]; push_cast; ring
  have hrhs : ∀ ξ : Rd d, Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) *
      (-(Complex.I * ((∫ y in Metric.ball (0 : Rd d) M,
        K y * Real.sin (2 * Real.pi * ⟪y, ξ⟫) : ℝ) : ℂ))) * Fh ξ =
      ∫ y in Metric.ball (0 : Rd d) M, G y ξ := by
    intro ξ
    simp only [G]
    rw [integral_const_mul, integral_complex_ofReal]
    ring
  simp only [hKdef] at hpt hrhs
  rw [← integral_complex_ofReal]
  simp_rw [hpt, hrhs]
  exact integral_integral_swap hGi


/-- **Subgoal** (Theorem 2.6, T2.5d, our own argument following [Ste70]; the paper cites
[Ste70]): `R_j f(x) = ∫ e^{2πi⟨ξ,x⟩} (-i ξ_j / |ξ|) f̂(ξ) dξ` for Schwartz `f` (T2.3a, T2.5c,
then `M → ∞` on both sides: T2.4c with dominated convergence via T2.5a). -/
theorem ofReal_rieszTransform_eq_integral_fourier {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f : SchwartzMap (Rd d) ℝ) (x : Rd d) :
    (rieszTransform d j f x : ℂ) =
      ∫ ξ, Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) *
        (-(Complex.I * ((Rd.coord j ξ / ‖ξ‖ : ℝ) : ℂ))) * 𝓕 (fun z => (f z : ℂ)) ξ := by
  set c : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  have hc0 : 0 ≤ c := div_nonneg (Real.Gamma_nonneg_of_nonneg (by positivity)) (by positivity)
  set g : Rd d → ℝ := fun y => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * ((f (x - y) - f (x + y)) / 2)
    with hgdef
  have hg : Integrable g := integrable_rieszOdd hd j f x
  set Fh : Rd d → ℂ := 𝓕 (fun z => (f z : ℂ)) with hFh
  set fc : SchwartzMap (Rd d) ℂ := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f
  have hfc : (fc : Rd d → ℂ) = fun z => (f z : ℂ) := rfl
  have hFS : Fh = ⇑(𝓕 fc : SchwartzMap (Rd d) ℂ) := by rw [hFh, ← hfc, SchwartzMap.fourier_coe]
  have hFi : Integrable Fh := by rw [hFS]; exact (𝓕 fc : SchwartzMap (Rd d) ℂ).integrable
  have hFc : Continuous Fh := by rw [hFS]; exact (𝓕 fc : SchwartzMap (Rd d) ℂ).continuous
  -- the ball integrals converge to the full integral
  have h1 : Tendsto (fun M : ℝ => ∫ y in Metric.ball (0 : Rd d) M, g y) atTop (𝓝 (∫ y, g y)) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
      (F := fun M => (Metric.ball (0 : Rd d) M).indicator g) (f := g) (fun y => ‖g y‖)
      (Eventually.of_forall fun M => (hg.aestronglyMeasurable.indicator measurableSet_ball))
      (Eventually.of_forall fun M => ae_of_all _ fun y => by
        rw [norm_indicator_eq_indicator_norm]
        exact indicator_le_self' (fun _ _ => norm_nonneg _) y)
      hg.norm
      (ae_of_all _ fun y => tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop ‖y‖] with M hM
        rw [indicator_of_mem (by simpa using hM)]))
    simpa only [integral_indicator measurableSet_ball] using this
  have hL : Tendsto (fun M : ℝ => ((c * ∫ y in Metric.ball (0 : Rd d) M, g y : ℝ) : ℂ)) atTop
      (𝓝 (rieszTransform d j f x : ℂ)) := by
    rw [rieszTransform_eq_odd hd j f x]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (h1.const_mul c)
  -- the Fourier side converges by dominated convergence
  obtain ⟨B, hB⟩ := exists_bound_integral_ball_rieszKernel_sin hd j
  have hR : Tendsto (fun M : ℝ => ∫ ξ, Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) *
        (-(Complex.I * ((c * ∫ y in Metric.ball (0 : Rd d) M,
          Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * Real.sin (2 * Real.pi * ⟪y, ξ⟫) : ℝ) : ℂ))) *
        Fh ξ) atTop
      (𝓝 (∫ ξ, Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) *
        (-(Complex.I * ((Rd.coord j ξ / ‖ξ‖ : ℝ) : ℂ))) * Fh ξ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => c * B * ‖Fh ξ‖)
      (Eventually.of_forall fun M => ?_) (Eventually.of_forall fun M =>
        ae_of_all _ fun ξ => ?_) (hFi.norm.const_mul _) ?_
    · refine ((by fun_prop : Continuous fun ξ : Rd d =>
        Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I)).aestronglyMeasurable.mul
          ?_).mul hFc.aestronglyMeasurable
      refine (Complex.continuous_ofReal.comp_aestronglyMeasurable ?_).const_mul _ |>.neg
      refine (AEStronglyMeasurable.const_mul ?_ c)
      refine StronglyMeasurable.aestronglyMeasurable ?_
      refine StronglyMeasurable.integral_prod_right (f := fun ξ y : Rd d =>
        Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * Real.sin (2 * Real.pi * ⟪y, ξ⟫)) ?_
      refine Measurable.stronglyMeasurable ?_
      exact ((measurable_rieszKernel j).comp measurable_snd).mul (by fun_prop)
    · rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0]
      have := hB M ξ
      calc 1 * (1 * (c * |∫ y in Metric.ball (0 : Rd d) M,
            Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * Real.sin (2 * Real.pi * ⟪y, ξ⟫)|)) * ‖Fh ξ‖
          ≤ 1 * (1 * (c * B)) * ‖Fh ξ‖ := by gcongr
        _ = c * B * ‖Fh ξ‖ := by ring
    · have hne : ∀ᵐ ξ : Rd d, ξ ≠ 0 := by
        have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
        have : volume ({0} : Set (Rd d)) = 0 := measure_singleton 0
        exact measure_eq_zero_iff_ae_notMem.1 this
      filter_upwards [hne] with ξ hξ
      have h := tendsto_rieszKernel_sin hd j ξ hξ
      refine (tendsto_const_nhds.mul ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        h).const_mul Complex.I).neg).mul tendsto_const_nhds
  refine tendsto_nhds_unique hL (hR.congr fun M => ?_)
  rw [Complex.ofReal_mul, integral_ball_rieszOdd_eq_fourier hd j f x M, ← integral_const_mul]
  congr 1 with ξ
  push_cast; ring


/-- **Subgoal** (Theorem 2.6, T2.5e, our own argument; the paper cites [Ste70]): for integrable
`h` and Schwartz `φ`, `∫ conj(φ) 𝓕⁻ h = ∫ conj(𝓕 φ) h` (Fubini). -/
theorem integral_conj_mul_fourierInv {d : ℕ} {h : Rd d → ℂ} (hh : Integrable h)
    (φ : SchwartzMap (Rd d) ℂ) :
    ∫ x, (starRingEnd ℂ) (φ x) * 𝓕⁻ h x = ∫ ξ, (starRingEnd ℂ) (𝓕 (φ : Rd d → ℂ) ξ) * h ξ := by
  set G : Rd d → Rd d → ℂ := fun x ξ => (starRingEnd ℂ) (φ x) *
    (Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) * h ξ) with hGdef
  have hGi : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine Integrable.mono' (φ.integrable.norm.mul_prod hh.norm) ?_
      (Eventually.of_forall fun p => ?_)
    · refine AEStronglyMeasurable.mul ?_ ?_
      · exact (φ.continuous.star.comp continuous_fst).aestronglyMeasurable
      · refine AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)) ?_
        exact hh.aestronglyMeasurable.comp_snd
    · obtain ⟨x, ξ⟩ := p
      simp only [Function.uncurry, hGdef, norm_mul, Complex.norm_conj,
        Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  calc ∫ x, (starRingEnd ℂ) (φ x) * 𝓕⁻ h x = ∫ x, ∫ ξ, G x ξ := by
        congr 1 with x
        rw [Real.fourierInv_eq', ← integral_const_mul]
        simp only [smul_eq_mul, hGdef]
    _ = ∫ ξ, ∫ x, G x ξ := integral_integral_swap hGi
    _ = _ := by
        congr 1 with ξ
        rw [fourier_eq_integral_exp, ← integral_conj, ← integral_mul_const]
        congr 1 with x
        simp only [hGdef, map_mul]
        rw [← Complex.exp_conj]
        simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
        rw [real_inner_comm x ξ]
        ring_nf


/-- **Subgoal** (Theorem 2.6, T2.5f, our own argument; the paper cites [Ste70]): for `h ∈ L²`
and Schwartz `φ`, `∫ conj(φ) 𝓕⁻ h = ∫ conj(𝓕 φ) h` with the `L²` inverse Fourier transform
(Plancherel: `𝓕` preserves the `L²` inner product and agrees with Schwartz `𝓕`). -/
theorem integral_conj_mul_fourierInv_L2 {d : ℕ} {h : Rd d → ℂ} (hh : MemLp h 2)
    (φ : SchwartzMap (Rd d) ℂ) :
    ∫ x, (starRingEnd ℂ) (φ x) * (𝓕⁻ (hh.toLp h) : Lp ℂ 2 (volume : Measure (Rd d))) x =
      ∫ ξ, (starRingEnd ℂ) (𝓕 (φ : Rd d → ℂ) ξ) * h ξ := by
  have h1 : ∫ x, (starRingEnd ℂ) (φ x) * (𝓕⁻ (hh.toLp h) : Lp ℂ 2 (volume : Measure (Rd d))) x =
      @inner ℂ _ _ (φ.toLp 2 (volume : Measure (Rd d))) (𝓕⁻ (hh.toLp h)) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp 2 (volume : Measure (Rd d))] with x hx
    rw [hx, RCLike.inner_apply, mul_comm]
  have h2 : @inner ℂ _ _ ((𝓕 φ : SchwartzMap (Rd d) ℂ).toLp 2 (volume : Measure (Rd d)))
      (hh.toLp h) = ∫ ξ, (starRingEnd ℂ) (𝓕 (φ : Rd d → ℂ) ξ) * h ξ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(𝓕 φ : SchwartzMap (Rd d) ℂ).coeFn_toLp 2 (volume : Measure (Rd d)),
      hh.coeFn_toLp] with x hx hx'
    rw [hx, hx', RCLike.inner_apply, mul_comm, SchwartzMap.fourier_coe]
  rw [h1, ← h2, ← SchwartzMap.toLp_fourier_eq, ← Lp.inner_fourier_eq,
    FourierTransform.fourier_fourierInv_eq]


/-- **Subgoal** (Theorem 2.6, T2.5g, our own argument; the paper cites [Ste70]): for
`h ∈ L¹ ∩ L²` the inverse Fourier integral agrees a.e. with the `L²` inverse Fourier transform
(test against smooth compactly supported functions, T2.5e, T2.5f). -/
theorem fourierInv_ae_eq_L2 {d : ℕ} {h : Rd d → ℂ} (hh : Integrable h)
    (hh2 : MemLp h 2) :
    𝓕⁻ h =ᵐ[volume] ((𝓕⁻ (hh2.toLp h) : Lp ℂ 2 (volume : Measure (Rd d))) : Rd d → ℂ) := by
  have hc : Continuous (𝓕⁻ h) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hh.comp_neg
  refine ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num)) fun g hg hgs => ?_
  let φ : 𝓢(Rd d, ℂ) := (hgs.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have hφ : ∀ x, (starRingEnd ℂ) (φ x) = (g x : ℂ) := fun x => by
    show (starRingEnd ℂ) (g x : ℂ) = _
    rw [Complex.conj_ofReal]
  have e1 := integral_conj_mul_fourierInv hh φ
  have e2 := integral_conj_mul_fourierInv_L2 hh2 φ
  simp only [hφ] at e1 e2
  simp only [Complex.real_smul]
  rw [e1, e2]


/-- **Subgoal** (Theorem 2.6, T2.5: `L²` bound `‖R_j f‖_2 ≤ ‖f‖_2` (Plancherel, `|ξ_j|/|ξ| ≤ 1`);
our own argument following [Ste70], which the paper cites: `R_j f = 𝓕⁻(-i ξ_j/|ξ| f̂)` pointwise
(T2.5d), which is a.e. the `L²` inverse transform (T2.5g), then Plancherel). -/
theorem eLpNorm_two_rieszTransform_le {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f : SchwartzMap (Rd d) ℝ) :
    eLpNorm (rieszTransform d j f) 2 volume ≤ eLpNorm (f : Rd d → ℝ) 2 volume := by
  set fc : SchwartzMap (Rd d) ℂ := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f
  have hfc : (fc : Rd d → ℂ) = fun z => (f z : ℂ) := rfl
  set Fh : Rd d → ℂ := 𝓕 (fun z => (f z : ℂ)) with hFh
  have hFS : Fh = ⇑(𝓕 fc : SchwartzMap (Rd d) ℂ) := by rw [hFh, ← hfc, SchwartzMap.fourier_coe]
  set m : Rd d → ℂ := fun ξ => -(Complex.I * ((Rd.coord j ξ / ‖ξ‖ : ℝ) : ℂ)) with hmdef
  have hm : ∀ ξ, ‖m ξ‖ ≤ 1 := by
    intro ξ
    simp only [hmdef, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_norm]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    rw [div_le_one (norm_pos_iff.2 hξ)]
    calc |Rd.coord j ξ| ≤ ‖ξ‖ * ‖Rd.basisVec j‖ := by
          unfold Rd.coord; exact abs_real_inner_le_norm _ _
      _ = ‖ξ‖ := by simp [Rd.basisVec]
  have hmm : Measurable m := by
    simp only [hmdef]
    unfold Rd.coord
    fun_prop
  set h : Rd d → ℂ := fun ξ => m ξ * Fh ξ with hhdef
  have hhle : ∀ ξ, ‖h ξ‖ ≤ ‖Fh ξ‖ := fun ξ => by
    rw [hhdef, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hm ξ))
  have hFm : AEStronglyMeasurable Fh volume := by
    rw [hFS]; exact (𝓕 fc : SchwartzMap (Rd d) ℂ).continuous.aestronglyMeasurable
  have hhm : AEStronglyMeasurable h volume := hmm.aestronglyMeasurable.mul hFm
  have hF1 : Integrable Fh := by rw [hFS]; exact (𝓕 fc : SchwartzMap (Rd d) ℂ).integrable
  have hF2 : MemLp Fh 2 := by rw [hFS]; exact (𝓕 fc : SchwartzMap (Rd d) ℂ).memLp 2
  have hh1 : Integrable h := hF1.mono hhm (Eventually.of_forall hhle)
  have hh2 : MemLp h 2 := hF2.of_le hhm (Eventually.of_forall hhle)
  -- `R_j f` is the inverse Fourier transform of `h`
  have hR : (fun x => (rieszTransform d j f x : ℂ)) = 𝓕⁻ h := by
    funext x
    rw [ofReal_rieszTransform_eq_integral_fourier hd j f x, Real.fourierInv_eq']
    congr 1 with ξ
    simp only [smul_eq_mul, hhdef, hmdef, hFh]
    ring
  have hae := fourierInv_ae_eq_L2 hh1 hh2
  have hRc : Continuous fun x => (rieszTransform d j f x : ℂ) := by
    rw [hR, Real.fourierInv_eq_fourier_comp_neg]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hh1.comp_neg
  have hRr : Continuous (rieszTransform d j f) := by
    have := Complex.continuous_re.comp hRc
    simpa [Function.comp_def] using this
  calc eLpNorm (rieszTransform d j f) 2 volume
      = eLpNorm (fun x => (rieszTransform d j f x : ℂ)) 2 volume :=
        eLpNorm_congr_norm_ae hRr.aestronglyMeasurable hRc.aestronglyMeasurable
          (Eventually.of_forall fun x => by rw [Complex.norm_real])
    _ = eLpNorm ((𝓕⁻ (hh2.toLp h) : Lp ℂ 2 (volume : Measure (Rd d))) : Rd d → ℂ) 2 volume := by
        rw [hR]; exact eLpNorm_congr_ae hae
    _ = eLpNorm h 2 volume := by
        rw [← Lp.enorm_def, ← ofReal_norm,
          show ‖(𝓕⁻ (hh2.toLp h) : Lp ℂ 2 (volume : Measure (Rd d)))‖ = ‖hh2.toLp h‖ by
            rw [← Lp.norm_fourier_eq, FourierTransform.fourier_fourierInv_eq],
          ofReal_norm, Lp.enorm_def]
        exact eLpNorm_congr_ae hh2.coeFn_toLp
    _ ≤ eLpNorm Fh 2 volume := eLpNorm_mono hhm hhle
    _ = eLpNorm (fc : Rd d → ℂ) 2 volume := by
        rw [hFS]
        rw [← eLpNorm_congr_ae ((𝓕 fc : SchwartzMap (Rd d) ℂ).coeFn_toLp 2 volume),
          ← eLpNorm_congr_ae (fc.coeFn_toLp 2 volume), ← Lp.enorm_def, ← Lp.enorm_def,
          ← ofReal_norm, ← ofReal_norm, SchwartzMap.norm_fourier_toL2_eq]
    _ = eLpNorm (f : Rd d → ℝ) 2 volume :=
        eLpNorm_congr_norm_ae fc.continuous.aestronglyMeasurable
          f.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x => by rw [hfc, Complex.norm_real])

/-- **Subgoal** (Theorem 2.6, T2.6a, our own argument following [Ste70]; the paper cites
[Ste70]): the truncation `c_d ∫_{|y| ≥ r} K_j(y) f(x - y) dy` is the inverse Fourier integral of
`-i (ξ_j/|ξ| - c_d ∫_{B_r} K_j(y) sin(2π⟨y,ξ⟩) dy) f̂(ξ)` (full odd integral minus the ball
part: T2.2e, T2.3a, T2.5c, T2.5d). -/
theorem ofReal_rieszTruncation_eq_integral_fourier {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f : SchwartzMap (Rd d) ℝ) (x : Rd d) {r : ℝ} (hr : 0 < r) :
    ((Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
        ∫ y in {y : Rd d | r ≤ ‖y‖}, Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * f (x - y) : ℝ) : ℂ) =
      ∫ ξ, Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) *
        (-(Complex.I * ((Rd.coord j ξ / ‖ξ‖ - Real.Gamma (((d : ℝ) + 1) / 2) /
          Real.pi ^ (((d : ℝ) + 1) / 2) * ∫ y in Metric.ball (0 : Rd d) r,
          Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * Real.sin (2 * Real.pi * ⟪y, ξ⟫) : ℝ) : ℂ))) *
        𝓕 (fun z => (f z : ℂ)) ξ := by
  set c : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  set K : Rd d → ℝ := fun y => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) with hKdef
  set g : Rd d → ℝ := fun y => K y * ((f (x - y) - f (x + y)) / 2) with hgdef
  have hg : Integrable g := integrable_rieszOdd hd j f x
  set Fh : Rd d → ℂ := 𝓕 (fun z => (f z : ℂ)) with hFh
  set fc : SchwartzMap (Rd d) ℂ := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f
  have hfc : (fc : Rd d → ℂ) = fun z => (f z : ℂ) := rfl
  have hFS : Fh = ⇑(𝓕 fc : SchwartzMap (Rd d) ℂ) := by rw [hFh, ← hfc, SchwartzMap.fourier_coe]
  have hFi : Integrable Fh := by rw [hFS]; exact (𝓕 fc : SchwartzMap (Rd d) ℂ).integrable
  have hFc : Continuous Fh := by rw [hFS]; exact (𝓕 fc : SchwartzMap (Rd d) ℂ).continuous
  have hset : {y : Rd d | r ≤ ‖y‖} = (Metric.ball (0 : Rd d) r)ᶜ := by
    ext y; simp
  -- the truncation is the full odd integral minus the ball part
  have h1 : ∫ y in {y : Rd d | r ≤ ‖y‖}, K y * f (x - y) = (∫ y, g y) -
      ∫ y in Metric.ball (0 : Rd d) r, g y := by
    rw [setIntegral_rieszTruncation_eq_half hd j f x hr, hset]
    rw [eq_sub_iff_add_eq, add_comm]
    exact integral_add_compl measurableSet_ball hg
  have hR := ofReal_rieszTransform_eq_integral_fourier hd j f x
  rw [rieszTransform_eq_odd hd j f x] at hR
  have hB := integral_ball_rieszOdd_eq_fourier hd j f x r
  -- integrability of the two Fourier integrands
  obtain ⟨B, hBd⟩ := exists_bound_integral_ball_rieszKernel_sin hd j
  have hS : Integrable fun ξ => Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) *
      (-(Complex.I * ((∫ y in Metric.ball (0 : Rd d) r,
        K y * Real.sin (2 * Real.pi * ⟪y, ξ⟫) : ℝ) : ℂ))) * Fh ξ := by
    refine Integrable.mono' (hFi.norm.const_mul B) ?_ (Eventually.of_forall fun ξ => ?_)
    · refine ((by fun_prop : Continuous fun ξ : Rd d =>
        Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I)).aestronglyMeasurable.mul
          ?_).mul hFc.aestronglyMeasurable
      refine (Complex.continuous_ofReal.comp_aestronglyMeasurable ?_).const_mul _ |>.neg
      refine StronglyMeasurable.aestronglyMeasurable ?_
      refine StronglyMeasurable.integral_prod_right (f := fun ξ y : Rd d =>
        K y * Real.sin (2 * Real.pi * ⟪y, ξ⟫)) ?_
      refine Measurable.stronglyMeasurable ?_
      exact ((measurable_rieszKernel j).comp measurable_snd).mul (by fun_prop)
    · rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_real, Real.norm_eq_abs]
      have := hBd r ξ
      calc 1 * (1 * |∫ y in Metric.ball (0 : Rd d) r,
            K y * Real.sin (2 * Real.pi * ⟪y, ξ⟫)|) * ‖Fh ξ‖ ≤ 1 * (1 * B) * ‖Fh ξ‖ := by
            gcongr
        _ = B * ‖Fh ξ‖ := by ring
  have hM : Integrable fun ξ => Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) *
      (-(Complex.I * ((Rd.coord j ξ / ‖ξ‖ : ℝ) : ℂ))) * Fh ξ := by
    refine Integrable.mono' hFi.norm ?_ (Eventually.of_forall fun ξ => ?_)
    · refine ((by fun_prop : Continuous fun ξ : Rd d =>
        Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I)).aestronglyMeasurable.mul
          ?_).mul hFc.aestronglyMeasurable
      refine Measurable.aestronglyMeasurable ?_
      unfold Rd.coord
      fun_prop
    · rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_norm]
      have hle : |Rd.coord j ξ| / ‖ξ‖ ≤ 1 := by
        rcases eq_or_ne ξ 0 with rfl | hξ
        · simp
        rw [div_le_one (norm_pos_iff.2 hξ)]
        calc |Rd.coord j ξ| ≤ ‖ξ‖ * ‖Rd.basisVec j‖ := by
              unfold Rd.coord; exact abs_real_inner_le_norm _ _
          _ = ‖ξ‖ := by simp [Rd.basisVec]
      calc 1 * (1 * (|Rd.coord j ξ| / ‖ξ‖)) * ‖Fh ξ‖ ≤ 1 * (1 * 1) * ‖Fh ξ‖ := by gcongr
        _ = ‖Fh ξ‖ := by ring
  rw [h1, mul_sub, Complex.ofReal_sub, hR, Complex.ofReal_mul, hB, ← integral_const_mul,
    ← integral_sub hM (hS.const_mul (c : ℂ))]
  congr 1 with ξ
  push_cast; ring


/-- **Subgoal** (Theorem 2.6, T2.6b, our own argument following [Ste70]; the paper cites
[Ste70]): if `g = 𝓕⁻(μ f̂)` pointwise for a measurable multiplier with `|μ| ≤ A`, then
`‖g‖_2 ≤ A ‖f‖_2` (T2.5g and Plancherel; the argument of T2.5 with a general multiplier). -/
theorem eLpNorm_two_le_of_fourier_multiplier {d : ℕ} (f : SchwartzMap (Rd d) ℝ) {g : Rd d → ℝ}
    {μ : Rd d → ℂ}
    (hμm : Measurable μ) {A : ℝ} (hA : 0 ≤ A) (hμ : ∀ ξ, ‖μ ξ‖ ≤ A)
    (hg : ∀ x, (g x : ℂ) = ∫ ξ, Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) * μ ξ *
      𝓕 (fun z => (f z : ℂ)) ξ) :
    eLpNorm g 2 volume ≤ ENNReal.ofReal A * eLpNorm (f : Rd d → ℝ) 2 volume := by
  set fc : SchwartzMap (Rd d) ℂ := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f
  have hfc : (fc : Rd d → ℂ) = fun z => (f z : ℂ) := rfl
  set Fh : Rd d → ℂ := 𝓕 (fun z => (f z : ℂ)) with hFh
  have hFS : Fh = ⇑(𝓕 fc : SchwartzMap (Rd d) ℂ) := by rw [hFh, ← hfc, SchwartzMap.fourier_coe]
  set h : Rd d → ℂ := fun ξ => μ ξ * Fh ξ with hhdef
  have hhle : ∀ ξ, ‖h ξ‖ ≤ ‖(A : ℂ) * Fh ξ‖ := fun ξ => by
    rw [hhdef, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA]
    exact mul_le_mul_of_nonneg_right (hμ ξ) (norm_nonneg _)
  have hFm : AEStronglyMeasurable Fh volume := by
    rw [hFS]; exact (𝓕 fc : SchwartzMap (Rd d) ℂ).continuous.aestronglyMeasurable
  have hhm : AEStronglyMeasurable h volume := hμm.aestronglyMeasurable.mul hFm
  have hF1 : Integrable Fh := by rw [hFS]; exact (𝓕 fc : SchwartzMap (Rd d) ℂ).integrable
  have hF2 : MemLp Fh 2 := by rw [hFS]; exact (𝓕 fc : SchwartzMap (Rd d) ℂ).memLp 2
  have hh1 : Integrable h := (hF1.const_mul (A : ℂ)).mono hhm (Eventually.of_forall hhle)
  have hh2 : MemLp h 2 := (hF2.const_mul (A : ℂ)).of_le hhm (Eventually.of_forall hhle)
  have hR : (fun x => (g x : ℂ)) = 𝓕⁻ h := by
    funext x
    rw [hg x, Real.fourierInv_eq']
    congr 1 with ξ
    simp only [smul_eq_mul, hhdef, hFh]
    ring
  have hae := fourierInv_ae_eq_L2 hh1 hh2
  have hRc : Continuous fun x => (g x : ℂ) := by
    rw [hR, Real.fourierInv_eq_fourier_comp_neg]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hh1.comp_neg
  have hRr : Continuous g := by
    have := Complex.continuous_re.comp hRc
    simpa [Function.comp_def] using this
  calc eLpNorm g 2 volume
      = eLpNorm (fun x => (g x : ℂ)) 2 volume :=
        eLpNorm_congr_norm_ae hRr.aestronglyMeasurable hRc.aestronglyMeasurable
          (Eventually.of_forall fun x => by rw [Complex.norm_real])
    _ = eLpNorm ((𝓕⁻ (hh2.toLp h) : Lp ℂ 2 (volume : Measure (Rd d))) : Rd d → ℂ) 2 volume := by
        rw [hR]; exact eLpNorm_congr_ae hae
    _ = eLpNorm h 2 volume := by
        rw [← Lp.enorm_def, ← ofReal_norm,
          show ‖(𝓕⁻ (hh2.toLp h) : Lp ℂ 2 (volume : Measure (Rd d)))‖ = ‖hh2.toLp h‖ by
            rw [← Lp.norm_fourier_eq, FourierTransform.fourier_fourierInv_eq],
          ofReal_norm, Lp.enorm_def]
        exact eLpNorm_congr_ae hh2.coeFn_toLp
    _ ≤ eLpNorm (fun ξ => (A : ℂ) * Fh ξ) 2 volume := eLpNorm_mono hhm hhle
    _ = ENNReal.ofReal A * eLpNorm Fh 2 volume := by
        rw [show (fun ξ => (A : ℂ) * Fh ξ) = (A : ℂ) • Fh from rfl, eLpNorm_const_smul,
          ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hA]
    _ = ENNReal.ofReal A * eLpNorm (fc : Rd d → ℂ) 2 volume := by
        rw [hFS]
        rw [← eLpNorm_congr_ae ((𝓕 fc : SchwartzMap (Rd d) ℂ).coeFn_toLp 2 volume),
          ← eLpNorm_congr_ae (fc.coeFn_toLp 2 volume), ← Lp.enorm_def, ← Lp.enorm_def,
          ← ofReal_norm, ← ofReal_norm, SchwartzMap.norm_fourier_toL2_eq]
    _ = ENNReal.ofReal A * eLpNorm (f : Rd d → ℝ) 2 volume := by
        rw [eLpNorm_congr_norm_ae fc.continuous.aestronglyMeasurable
          f.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x => by rw [hfc, Complex.norm_real])]


/-- **Subgoal** (Theorem 2.6, T2.6c, our own argument following [Ste70]; the paper cites
[Ste70]): the truncations `c_d ∫_{|y| ≥ r} K_j(y) f(x - y) dy` are bounded on `L²` uniformly in
`r` for Schwartz `f` (multiplier bounded by `1 + c_d B`: T2.5a, T2.6a, T2.6b). -/
theorem exists_eLpNorm_two_rieszTruncation_le {d : ℕ} (hd : 0 < d) (j : Fin d) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : SchwartzMap (Rd d) ℝ) (r : ℝ), 0 < r →
      eLpNorm (fun x => Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
        ∫ y in {y : Rd d | r ≤ ‖y‖}, Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * f (x - y)) 2 volume ≤
        ENNReal.ofReal A * eLpNorm (f : Rd d → ℝ) 2 volume := by
  set c : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  have hc0 : 0 ≤ c := div_nonneg (Real.Gamma_nonneg_of_nonneg (by positivity)) (by positivity)
  obtain ⟨B, hBd⟩ := exists_bound_integral_ball_rieszKernel_sin hd j
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hBd 0 0)
  refine ⟨1 + c * B, by positivity, fun f r hr => ?_⟩
  refine eLpNorm_two_le_of_fourier_multiplier f (μ := fun ξ => -(Complex.I *
    ((Rd.coord j ξ / ‖ξ‖ - c * ∫ y in Metric.ball (0 : Rd d) r,
      Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * Real.sin (2 * Real.pi * ⟪y, ξ⟫) : ℝ) : ℂ)))
    ?_ (by positivity) (fun ξ => ?_) (fun x => ?_)
  · refine (Complex.measurable_ofReal.comp ?_).const_mul _ |>.neg
    refine Measurable.sub (by unfold Rd.coord; fun_prop) (Measurable.const_mul ?_ c)
    refine StronglyMeasurable.measurable ?_
    refine StronglyMeasurable.integral_prod_right (f := fun ξ y : Rd d =>
      Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * Real.sin (2 * Real.pi * ⟪y, ξ⟫)) ?_
    refine Measurable.stronglyMeasurable ?_
    exact ((measurable_rieszKernel j).comp measurable_snd).mul (by fun_prop)
  · rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hle : |Rd.coord j ξ / ‖ξ‖| ≤ 1 := by
      rw [abs_div, abs_norm]
      rcases eq_or_ne ξ 0 with rfl | hξ
      · simp
      rw [div_le_one (norm_pos_iff.2 hξ)]
      calc |Rd.coord j ξ| ≤ ‖ξ‖ * ‖Rd.basisVec j‖ := by
            unfold Rd.coord; exact abs_real_inner_le_norm _ _
        _ = ‖ξ‖ := by simp [Rd.basisVec]
    have h2 := hBd r ξ
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hc0]
    gcongr
  · have := ofReal_rieszTruncation_eq_integral_fourier hd j f x hr
    rw [this]


/-- **Subgoal** (Theorem 2.6, T2.6d, our own argument; the paper cites [Ste70]): the truncated
kernel `K_j 1_{|y| ≥ r}` is in `L²` (`|K_j(y)| ≤ C |y|^{-d}`, T2.1). -/
theorem memLp_two_rieszKernel_truncation {d : ℕ} (hd : 0 < d) (j : Fin d) {r : ℝ} (hr : 0 < r) :
    MemLp ({y : Rd d | r ≤ ‖y‖}.indicator fun y => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1)) 2
      volume := by
  obtain ⟨C, hC⟩ := rieszKernel_bounds hd j
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hC0 : 0 ≤ C := by
    obtain ⟨y, hy⟩ : ∃ y : Rd d, y ≠ 0 := exists_ne 0
    have h := (hC y hy).1
    have : 0 < ‖y‖ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (norm_pos_iff.2 hy) _
    nlinarith [abs_nonneg (Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1))]
  set g0 : Rd d → ℝ := fun y => ((1 + ‖y‖) ^ d)⁻¹ with hg0
  have hfin : (Module.finrank ℝ (Rd d) : ℝ) = d := by simp
  have hg0m : MemLp g0 2 volume := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have hi := integrable_one_add_norm (E := Rd d) (μ := volume) (r := 2 * d)
      (by rw [hfin]; have : (0 : ℝ) < d := by exact_mod_cast hd
          linarith)
    refine hi.congr (Eventually.of_forall fun y => ?_)
    have hp : 0 < 1 + ‖y‖ := by positivity
    simp only [hg0]
    rw [Real.rpow_neg hp.le, inv_pow, ← pow_mul, show (2 : ℝ) * d = ((d * 2 : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_natCast]
  set A : ℝ := C * (1 + 1 / r) ^ d with hA
  refine (hg0m.const_mul A).of_le
    ((measurable_rieszKernel j).indicator (measurableSet_le measurable_const measurable_norm)
      |>.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ {y : Rd d | r ≤ ‖y‖}
  · rw [indicator_of_mem hy]
    have hyr : r ≤ ‖y‖ := hy
    have hy0 : 0 < ‖y‖ := hr.trans_le hyr
    have hyne : y ≠ 0 := norm_pos_iff.1 hy0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ A),
      abs_of_nonneg (by positivity : 0 ≤ g0 y)]
    refine (hC y hyne).1.trans ?_
    have hp : 0 < 1 + ‖y‖ := by positivity
    have h1 : 1 + ‖y‖ ≤ (1 + 1 / r) * ‖y‖ := by
      have : 1 ≤ ‖y‖ / r := by rw [le_div_iff₀ hr]; linarith
      rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
      linarith
    rw [Real.rpow_neg hy0.le, Real.rpow_natCast, hA, hg0]
    simp only
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_inv_mul,
      div_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ hp.le h1 d
  · rw [indicator_of_notMem hy, norm_zero]
    positivity


/-- **Subgoal** (Theorem 2.6, T2.6e, our own argument; the paper cites [Ste70]): for `a, h ∈ L²`,
`y ↦ a(y) h(x - y)` is integrable and `|∫ a(y) h(x - y) dy| ≤ ‖a‖_2 ‖h‖_2` (Hölder). -/
theorem integrable_mul_sub_and_enorm_le {d : ℕ} {a h : Rd d → ℝ} (ha : MemLp a 2 volume)
    (hh : MemLp h 2 volume)
    (x : Rd d) :
    Integrable (fun y => a y * h (x - y)) ∧
      ‖∫ y, a y * h (x - y)‖ₑ ≤ eLpNorm a 2 volume * eLpNorm h 2 volume := by
  have hmp : MeasurePreserving (fun y : Rd d => x - y) volume volume :=
    (volume : Measure (Rd d)).measurePreserving_sub_left x
  have hh' : MemLp (fun y => h (x - y)) 2 volume := hh.comp_measurePreserving hmp
  have hn : eLpNorm (fun y => h (x - y)) 2 volume = eLpNorm h 2 volume :=
    eLpNorm_comp_measurePreserving hh.aestronglyMeasurable hmp
  refine ⟨ha.integrable_mul hh', ?_⟩
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_enorm, ← hn]
  have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) ha.aestronglyMeasurable
    hh'.aestronglyMeasurable (μ := volume)
  · exact this
  · exact (ha.integrable_mul hh').aestronglyMeasurable


/-- **Subgoal** (Theorem 2.6, T2.6f, our own argument following [Ste70]; the paper cites
[Ste70]): the uniform `L²` bound for the truncations extends from Schwartz functions to all
real `g ∈ L²` (density of Schwartz functions, T2.6d, T2.6e pointwise convergence, Fatou). -/
theorem exists_eLpNorm_two_rieszTruncation_le_memLp {d : ℕ} (hd : 0 < d) (j : Fin d) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (r : ℝ), 0 < r → ∀ g : Rd d → ℝ, MemLp g 2 volume →
      eLpNorm (fun x => Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
        ∫ y in {y : Rd d | r ≤ ‖y‖}, Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * g (x - y)) 2 volume ≤
        ENNReal.ofReal A * eLpNorm g 2 volume := by
  obtain ⟨A, hA0, hA⟩ := exists_eLpNorm_two_rieszTruncation_le hd j
  refine ⟨A, hA0, fun r hr g hg => ?_⟩
  set c : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  set S : Set (Rd d) := {y : Rd d | r ≤ ‖y‖} with hSdef
  have hSm : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  set Kr : Rd d → ℝ := S.indicator fun y => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) with hKrdef
  have hKr : MemLp Kr 2 volume := memLp_two_rieszKernel_truncation hd j hr
  have hKrm : Measurable Kr := (measurable_rieszKernel j).indicator hSm
  set T : (Rd d → ℝ) → Rd d → ℝ := fun h x => c * ∫ y, Kr y * h (x - y) with hTdef
  have hT : ∀ (h : Rd d → ℝ) x, c * ∫ y in S, Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * h (x - y) =
      T h x := by
    intro h x
    simp only [hTdef]
    rw [← integral_indicator hSm]
    congr 2 with y
    rw [hKrdef, indicator_mul_left]
  simp_rw [hT]
  -- Schwartz approximants
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hden := SchwartzMap.denseRange_toLpCLM (E := Rd d) (F := ℝ) (p := 2) (by norm_num)
    (μ := volume)
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.1 (hden (hg.toLp g))
  choose φ hφ using hu_mem
  have h1 : Tendsto (fun n => eLpNorm (⇑(φ n) - g) 2 volume) atTop (𝓝 0) := by
    have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u (hg.toLp g)).1 hu_lim
    refine this.congr fun n => eLpNorm_congr_ae ?_
    rw [← hφ n, SchwartzMap.toLpCLM_apply]
    filter_upwards [(φ n).coeFn_toLp 2 volume, hg.coeFn_toLp] with x hx hx'
    simp only [Pi.sub_apply, hx, hx']
  have hφm : ∀ n, MemLp (φ n : Rd d → ℝ) 2 volume := fun n => (φ n).memLp 2
  -- pointwise convergence of the truncations
  have hpt : ∀ x, Tendsto (fun n => T (φ n) x) atTop (𝓝 (T g x)) := by
    intro x
    rw [tendsto_iff_enorm_sub_tendsto_zero]
    have hb : ∀ n, ‖T (φ n) x - T g x‖ₑ ≤
        ‖c‖ₑ * (eLpNorm Kr 2 volume * eLpNorm (⇑(φ n) - g) 2 volume) := by
      intro n
      obtain ⟨hi1, -⟩ := integrable_mul_sub_and_enorm_le hKr (hφm n) x
      obtain ⟨hi2, -⟩ := integrable_mul_sub_and_enorm_le hKr hg x
      obtain ⟨-, hle⟩ := integrable_mul_sub_and_enorm_le hKr ((hφm n).sub hg) x
      simp only [hTdef]
      rw [← mul_sub, enorm_mul, ← integral_sub hi1 hi2]
      refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ hle) bot_le
      congr 2 with y
      simp only [Pi.sub_apply]; ring
    have h2 : Tendsto (fun n => ‖c‖ₑ * (eLpNorm Kr 2 volume * eLpNorm (⇑(φ n) - g) 2 volume))
        atTop (𝓝 (‖c‖ₑ * (eLpNorm Kr 2 volume * 0))) :=
      ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul h1 (Or.inr hKr.eLpNorm_ne_top))
        (Or.inr enorm_ne_top)
    simp only [mul_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => bot_le) hb
  have hTm : ∀ n, AEStronglyMeasurable (T (φ n)) volume := by
    intro n
    refine (StronglyMeasurable.aestronglyMeasurable ?_)
    refine StronglyMeasurable.const_mul ?_ c
    refine StronglyMeasurable.integral_prod_right (f := fun x y : Rd d => Kr y * φ n (x - y)) ?_
    refine Measurable.stronglyMeasurable ?_
    exact (hKrm.comp measurable_snd).mul
      ((φ n).continuous.measurable.comp (measurable_fst.sub measurable_snd))
  have hTg : AEStronglyMeasurable (T g) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hTm (ae_of_all _ hpt)
  have hbound : ∀ n, eLpNorm (T (φ n)) 2 volume ≤
      ENNReal.ofReal A * (eLpNorm g 2 volume + eLpNorm (⇑(φ n) - g) 2 volume) := by
    intro n
    have hA' := hA (φ n) r hr
    have heq : eLpNorm (T (φ n)) 2 volume = eLpNorm (fun x => Real.Gamma (((d : ℝ) + 1) / 2) /
        Real.pi ^ (((d : ℝ) + 1) / 2) * ∫ y in {y : Rd d | r ≤ ‖y‖},
          Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * φ n (x - y)) 2 volume := by
      congr 1; funext x; exact (hT _ x).symm
    rw [heq]
    refine hA'.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
    calc eLpNorm (φ n : Rd d → ℝ) 2 volume = eLpNorm (g + (⇑(φ n) - g)) 2 volume := by
          congr 1; abel
      _ ≤ _ := eLpNorm_add_le (by norm_num)
  have hlim : Tendsto (fun n => ENNReal.ofReal A *
      (eLpNorm g 2 volume + eLpNorm (⇑(φ n) - g) 2 volume)) atTop
      (𝓝 (ENNReal.ofReal A * (eLpNorm g 2 volume + 0))) :=
    ENNReal.Tendsto.const_mul (tendsto_const_nhds.add h1) (Or.inr ENNReal.ofReal_ne_top)
  rw [add_zero] at hlim
  calc eLpNorm (T g) 2 volume ≤ atTop.liminf fun n => eLpNorm (T (φ n)) 2 volume :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm hTm (T g) hTg (ae_of_all _ hpt)
    _ ≤ atTop.liminf fun n => ENNReal.ofReal A *
          (eLpNorm g 2 volume + eLpNorm (⇑(φ n) - g) 2 volume) :=
        liminf_le_liminf (Eventually.of_forall hbound)
    _ = _ := hlim.liminf_eq


/-- **Subgoal** (Theorem 2.6, T2.6g, our own argument; the paper cites [Ste70]): smoothness of
the Riesz kernel: `|K_j(z') - K_j(z)| ≤ C₁ |z' - z| |z|^{-d-1}` when `2|z' - z| ≤ |z|` (mean value
theorem on `B̄(z, |z|/2)` and `|∇K_j(w)| ≤ C |w|^{-d-1}`, T2.1). -/
theorem abs_rieszKernel_sub_le {d : ℕ} (hd : 0 < d) (j : Fin d) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ z z' : Rd d, 2 * ‖z' - z‖ ≤ ‖z‖ →
      |Rd.coord j z' / ‖z'‖ ^ ((d : ℝ) + 1) - Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1)| ≤
        C₁ * ‖z' - z‖ * ‖z‖ ^ (-(d : ℝ) - 1) := by
  obtain ⟨C, hC⟩ := rieszKernel_bounds hd j
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hC0 : 0 ≤ C := by
    obtain ⟨y, hy⟩ : ∃ y : Rd d, y ≠ 0 := exists_ne 0
    have h := (hC y hy).1
    have : 0 < ‖y‖ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (norm_pos_iff.2 hy) _
    nlinarith [abs_nonneg (Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1))]
  refine ⟨C * 2 ^ ((d : ℝ) + 1), by positivity, fun z z' hzz => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · have : z' = 0 := by
      have := norm_nonneg z'; simp at hzz; exact norm_eq_zero.1 (by linarith)
    subst this; simp
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  set s := Metric.closedBall z (‖z‖ / 2) with hs
  have hmem : ∀ w ∈ s, ‖z‖ / 2 ≤ ‖w‖ := by
    intro w hw
    rw [hs, Metric.mem_closedBall, dist_eq_norm] at hw
    have := norm_sub_norm_le z w
    rw [norm_sub_rev] at hw
    linarith
  have hdiff : ∀ w ∈ s, DifferentiableAt ℝ
      (fun z : Rd d => Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1)) w := by
    intro w hw
    have : w ≠ 0 := norm_pos_iff.1 (by linarith [hmem w hw])
    exact (hasFDerivAt_rieszKernel j _ this).differentiableAt
  have hbound : ∀ w ∈ s, ‖fderiv ℝ (fun z : Rd d => Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1)) w‖ ≤
      C * 2 ^ ((d : ℝ) + 1) * ‖z‖ ^ (-(d : ℝ) - 1) := by
    intro w hw
    have hw2 := hmem w hw
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
    refine (hC w hw0).2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    calc ‖w‖ ^ (-(d : ℝ) - 1) ≤ (‖z‖ / 2) ^ (-(d : ℝ) - 1) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hw2
            (by linarith [(d.cast_nonneg : (0:ℝ) ≤ d)])
      _ = 2 ^ ((d : ℝ) + 1) * ‖z‖ ^ (-(d : ℝ) - 1) := by
          rw [Real.div_rpow hz0.le (by norm_num), show -(d : ℝ) - 1 = -((d : ℝ) + 1) by ring,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp
  have hzs : z ∈ s := Metric.mem_closedBall_self (by positivity)
  have hz's : z' ∈ s := by
    rw [hs, Metric.mem_closedBall, dist_eq_norm]; linarith
  have := (convex_closedBall z (‖z‖ / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    hzs hz's
  rw [← Real.norm_eq_abs]
  calc _ ≤ _ := this
    _ = _ := by ring


/-- **Subgoal** (Theorem 2.6, T2.6h, our own argument; the paper cites [Ste70]): the Carleson
volume function on `ℝ^d` is `vol(x, y) = V |x - y|^d` with `V = |B(0, 1)| > 0` (Haar scaling of
balls); used to match the Riesz kernel bounds with Carleson's `IsTwoSidedKernel` form. -/
theorem vol_eq_mul_dist_pow {d : ℕ} (hd : 0 < d) :
    ∃ V : ℝ, 0 < V ∧ ∀ x y : Rd d,
      vol x y = ENNReal.ofReal (V * dist x y ^ d) ∧ Real.vol x y = V * dist x y ^ d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set V := volume.real (Metric.ball (0 : Rd d) 1) with hV
  have hVpos : 0 < V := by
    rw [hV, measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨V, hVpos, fun x y => ?_⟩
  have h1 : vol x y = ENNReal.ofReal (V * dist x y ^ d) := by
    have hf : ENNReal.ofReal (dist x y ^ Module.finrank ℝ (Rd d)) =
        ENNReal.ofReal (dist x y ^ d) := by rw [finrank_euclideanSpace_fin]
    rw [vol, Measure.addHaar_ball _ _ dist_nonneg, hf, hV, measureReal_def,
      ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_toReal
        measure_ball_lt_top.ne, mul_comm]
  refine ⟨h1, ?_⟩
  rw [Real.vol, measureReal_def, ← vol, h1, ENNReal.toReal_ofReal (by positivity)]


/-- **Subgoal** (Theorem 2.6, T2.6i, our own argument; the paper cites [Ste70]): the Riesz
kernel `k(x, y) = c_d (x - y)_j / |x - y|^{d+1}` is a two-sided Calderón–Zygmund kernel in
Carleson's sense (`IsTwoSidedKernel a`) for all large `a`: size bound from T2.1 and smoothness
from T2.6g, matched to `C_K a = 2^{a^3}` and `vol(x, y) = V |x - y|^d` (T2.6h). -/
theorem isTwoSidedKernel_riesz {d : ℕ} (hd : 0 < d) (j : Fin d) :
    ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → IsTwoSidedKernel a (fun x y : Rd d =>
      ((Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
        (Rd.coord j (x - y) / ‖x - y‖ ^ ((d : ℝ) + 1)) : ℝ) : ℂ)) := by
  obtain ⟨C, hC⟩ := rieszKernel_bounds hd j
  obtain ⟨C₁, hC₁0, hC₁⟩ := abs_rieszKernel_sub_le hd j
  obtain ⟨V, hV0, hvol⟩ := vol_eq_mul_dist_pow hd
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set c := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  have hc : 0 < c := div_pos (Real.Gamma_pos_of_pos (by positivity)) (by positivity)
  set k : Rd d → ℝ := fun z => c * (Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1)) with hkdef
  have hC0 : 0 ≤ C := by
    obtain ⟨y, hy⟩ : ∃ y : Rd d, y ≠ 0 := exists_ne 0
    have h := (hC y hy).1
    have : 0 < ‖y‖ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (norm_pos_iff.2 hy) _
    nlinarith [abs_nonneg (Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1))]
  set M := c * (C + C₁) * V with hM
  refine ⟨max 4 ⌈M⌉₊, fun a ha => ?_⟩
  have ha4 : 4 ≤ a := le_trans (le_max_left _ _) ha
  have hCK : M ≤ (C_K a : ℝ) := by
    have h1 : M ≤ a := (Nat.le_ceil M).trans (by exact_mod_cast le_trans (le_max_right _ _) ha)
    have h2 : (a : ℝ) ≤ 2 ^ (a : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self).le
    have h3 : (2 : ℝ) ^ (a : ℝ) ≤ 2 ^ ((a : ℝ) ^ 3) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
      have : (a : ℝ) * 1 ≤ a * a := by gcongr
      have : (a : ℝ) * a * 1 ≤ a * a * a := by gcongr
      nlinarith
    simp only [C_K, NNReal.coe_rpow, NNReal.coe_ofNat]
    linarith
  have hk0 : k 0 = 0 := by simp [hkdef, Rd.coord]
  have hsize : ∀ z : Rd d, |k z| ≤ C_K a / (V * ‖z‖ ^ d) := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · simp [hk0, zero_pow hd.ne']
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h := (hC z hz).1
    rw [Real.rpow_neg hz0.le, Real.rpow_natCast] at h
    rw [le_div_iff₀ (by positivity), hkdef, abs_mul, abs_of_pos hc]
    calc c * |Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1)| * (V * ‖z‖ ^ d)
        ≤ c * (C * (‖z‖ ^ d)⁻¹) * (V * ‖z‖ ^ d) := by gcongr
      _ = c * C * V := by field_simp
      _ ≤ M := by rw [hM]; gcongr; linarith
      _ ≤ _ := hCK
  have hsmooth : ∀ z z' : Rd d, 2 * ‖z' - z‖ ≤ ‖z‖ →
      |k z' - k z| ≤ (‖z' - z‖ / ‖z‖) ^ (a : ℝ)⁻¹ * (C_K a / (V * ‖z‖ ^ d)) := by
    intro z z' hzz
    rcases eq_or_ne z 0 with rfl | hz
    · have : z' = 0 := by
        have := norm_nonneg z'; simp at hzz; exact norm_eq_zero.1 (by linarith)
      subst this; simp only [sub_self, abs_zero, norm_zero]; positivity
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    set t := ‖z' - z‖ / ‖z‖ with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hz0]; linarith [norm_nonneg (z' - z)]
    have hta : t ≤ t ^ (a : ℝ)⁻¹ := by
      conv_lhs => rw [← Real.rpow_one t]
      apply Real.rpow_le_rpow_of_exponent_ge' ht0 ht1 (by positivity)
      apply inv_le_one_of_one_le₀; exact_mod_cast (show 1 ≤ a by omega)
    have h := hC₁ z z' hzz
    have e : ‖z‖ ^ (-(d : ℝ) - 1) = (‖z‖ ^ d)⁻¹ * ‖z‖⁻¹ := by
      rw [Real.rpow_sub hz0, Real.rpow_neg hz0.le, Real.rpow_natCast, Real.rpow_one,
        div_eq_mul_inv]
    rw [e] at h
    have hkk : k z' - k z = c * (Rd.coord j z' / ‖z'‖ ^ ((d : ℝ) + 1) -
        Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1)) := by rw [hkdef]; ring
    rw [hkk, abs_mul, abs_of_pos hc]
    have hCKV : c * C₁ * V ≤ C_K a := by
      refine le_trans ?_ hCK; rw [hM]; gcongr; linarith
    calc c * |Rd.coord j z' / ‖z'‖ ^ ((d : ℝ) + 1) - Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1)|
        ≤ c * (C₁ * ‖z' - z‖ * ((‖z‖ ^ d)⁻¹ * ‖z‖⁻¹)) := by gcongr
      _ = t * (c * C₁ * V / (V * ‖z‖ ^ d)) := by rw [ht]; field_simp
      _ ≤ t ^ (a : ℝ)⁻¹ * (C_K a / (V * ‖z‖ ^ d)) := by
          gcongr
  have hmeas : Measurable (Function.uncurry fun x y : Rd d => ((k (x - y) : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp
      ((measurable_const.mul (measurable_rieszKernel j)).comp (measurable_fst.sub measurable_snd))
  have hreal : ∀ x y : Rd d, Real.vol x y = V * ‖x - y‖ ^ d := fun x y => by
    rw [(hvol x y).2, dist_eq_norm]
  exact
  { measurable_K := hmeas
    norm_K_le_vol_inv := fun x y => by
      simp only [Complex.norm_real, Real.norm_eq_abs, hreal]
      exact hsize (x - y)
    norm_K_sub_le := fun {x y y'} h => by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, hreal,
        dist_eq_norm, dist_eq_norm]
      rw [dist_eq_norm, dist_eq_norm] at h
      have e : (x - y') - (x - y) = y - y' := by abel
      have := hsmooth (x - y) (x - y') (by rw [e]; exact h)
      rwa [e] at this
    enorm_K_sub_le' := fun {x x' y} h => by
      have hr : ‖((k (x - y) : ℝ) : ℂ) - ((k (x' - y) : ℝ) : ℂ)‖ ≤
          (dist x x' / dist x y) ^ (a : ℝ)⁻¹ * (C_K a / Real.vol x y) := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, hreal,
          dist_eq_norm, dist_eq_norm]
        rw [dist_eq_norm, dist_eq_norm] at h
        have e : (x' - y) - (x - y) = x' - x := by abel
        have := hsmooth (x - y) (x' - y) (by rw [e, norm_sub_rev]; exact h)
        rwa [e, norm_sub_rev] at this
      simp_rw [← ofReal_norm, ← ofReal_vol, ← ENNReal.ofReal_coe_nnreal, edist_dist]
      calc
        _ ≤ ENNReal.ofReal ((dist x x' / dist x y) ^ (a : ℝ)⁻¹ * (C_K a / Real.vol x y)) := by
          gcongr
        _ ≤ _ := by
          rw [ENNReal.ofReal_mul']; swap
          · exact div_nonneg NNReal.zero_le_coe measureReal_nonneg
          gcongr
          · rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
            gcongr
            apply ENNReal.ofReal_div_le (by positivity)
          · exact ENNReal.ofReal_div_le measureReal_nonneg }


/-- **Subgoal** (Theorem 2.6, T2.6j1, our own argument; the paper cites [Ste70]): for real
`g ∈ L²`, Carleson's truncated operator `∫_{B(x,r)ᶜ} k(x, y) g(y) dy` of the Riesz kernel is
well defined and equals the truncation `c_d ∫_{|z| ≥ r} K_j(z) g(x - z) dz` (`z = x - y`, T2.6e). -/
theorem czOperator_riesz_ofReal {d : ℕ} (hd : 0 < d) (j : Fin d) {g : Rd d → ℝ}
    (hg : MemLp g 2 volume) {r : ℝ}
    (hr : 0 < r) (x : Rd d) :
    IntegrableOn (fun y => ((Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
        (Rd.coord j (x - y) / ‖x - y‖ ^ ((d : ℝ) + 1)) : ℝ) : ℂ) * (g y : ℂ))
        (Metric.ball x r)ᶜ volume ∧
      czOperator (fun x y : Rd d =>
        ((Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
          (Rd.coord j (x - y) / ‖x - y‖ ^ ((d : ℝ) + 1)) : ℝ) : ℂ)) r (fun y => (g y : ℂ)) x =
        ((Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
          ∫ z in {z : Rd d | r ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z) : ℝ) :
            ℂ) := by
  set c := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  set K : Rd d → ℝ := fun z => Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) with hK
  set S : Set (Rd d) := {z : Rd d | r ≤ ‖z‖} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hmem : ∀ y : Rd d, y ∈ (Metric.ball x r)ᶜ ↔ x - y ∈ S := fun y => by
    simp [hS, Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  set φ : Rd d → ℝ := fun z => S.indicator K z * g (x - z) with hφ
  have hφi : Integrable φ := (integrable_mul_sub_and_enorm_le
    (memLp_two_rieszKernel_truncation hd j hr) hg x).1
  have hpt : ∀ y, (Metric.ball x r)ᶜ.indicator
      (fun y => ((c * (Rd.coord j (x - y) / ‖x - y‖ ^ ((d : ℝ) + 1)) : ℝ) : ℂ) * (g y : ℂ)) y =
        ((c * φ (x - y) : ℝ) : ℂ) := by
    intro y
    by_cases hy : y ∈ (Metric.ball x r)ᶜ
    · rw [indicator_of_mem hy, hφ]
      simp only [indicator_of_mem ((hmem y).1 hy), sub_sub_cancel, hK]
      push_cast; ring
    · rw [indicator_of_notMem hy, hφ]
      simp only [indicator_of_notMem (fun h => hy ((hmem y).2 h))]
      simp
  refine ⟨?_, ?_⟩
  · refine (integrable_indicator_iff measurableSet_ball.compl).1 ?_
    rw [show (Metric.ball x r)ᶜ.indicator _ = _ from funext hpt]
    exact ((hφi.comp_sub_left x).const_mul c).ofReal
  · rw [czOperator, ← integral_indicator measurableSet_ball.compl]
    simp_rw [hpt]
    rw [integral_complex_ofReal, integral_const_mul, integral_sub_left_eq_self φ volume x,
      ← integral_indicator hSm]
    congr 3
    funext z
    simp only [hφ, indicator_mul_left, hK]


/-- **Subgoal** (Theorem 2.6, T2.6j, our own argument; the paper cites [Ste70]): the strong
`(2,2)` hypothesis of Carleson's weak `(1,1)` theorem for the Riesz kernel: real and imaginary
parts (T2.6j1) and the uniform `L²` bound of the truncations (T2.6f), `2A ≤ C_Ts a`. -/
theorem hasBoundedStrongType_czOperator_riesz {d : ℕ} (hd : 0 < d) (j : Fin d) :
    ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → ∀ r : ℝ, 0 < r →
      HasBoundedStrongType (czOperator (fun x y : Rd d =>
        ((Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
          (Rd.coord j (x - y) / ‖x - y‖ ^ ((d : ℝ) + 1)) : ℝ) : ℂ)) r)
        2 2 volume volume (C_Ts a) := by
  obtain ⟨A, hA0, hA⟩ := exists_eLpNorm_two_rieszTruncation_le_memLp hd j
  refine ⟨⌈2 * A⌉₊, fun a ha r hr f hf => ?_⟩
  set c := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  set K₂ : Rd d → Rd d → ℂ := fun x y =>
    ((c * (Rd.coord j (x - y) / ‖x - y‖ ^ ((d : ℝ) + 1)) : ℝ) : ℂ) with hK₂
  set T : (Rd d → ℝ) → Rd d → ℝ := fun g x =>
    c * ∫ z in {z : Rd d | r ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z) with hT
  have hKm : Measurable (Function.uncurry K₂) :=
    Complex.measurable_ofReal.comp
      ((measurable_const.mul (measurable_rieszKernel j)).comp (measurable_fst.sub measurable_snd))
  have hf2 : MemLp f 2 volume := hf.memLp 2
  set u : Rd d → ℝ := fun y => (f y).re with hu
  set v : Rd d → ℝ := fun y => (f y).im with hv
  have hu2 : MemLp u 2 volume := hf2.re
  have hv2 : MemLp v 2 volume := hf2.im
  have hj : ∀ g : Rd d → ℝ, MemLp g 2 volume → ∀ x,
      IntegrableOn (fun y => K₂ x y * (g y : ℂ)) (Metric.ball x r)ᶜ volume ∧
        czOperator K₂ r (fun y => (g y : ℂ)) x = (T g x : ℂ) :=
    fun g hg x => czOperator_riesz_ofReal hd j hg hr x
  have hTm : ∀ g : Rd d → ℝ, MemLp g 2 volume → AEStronglyMeasurable (T g) volume := by
    intro g hg
    have h : AEStronglyMeasurable (fun x => czOperator K₂ r (fun y => (g y : ℂ)) x) volume :=
      @czOperator_aestronglyMeasurable' (Rd d) d _
        (InnerProductSpace.DoublingMeasure.mono (by simp)) r K₂ hKm _
        (Complex.measurable_ofReal.comp_aemeasurable
          hg.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have h2 := Complex.continuous_re.comp_aestronglyMeasurable h
    refine h2.congr (Eventually.of_forall fun x => ?_)
    simp only [(hj g hg x).2, Complex.ofReal_re]
  have hpt : ∀ x, czOperator K₂ r f x = (T u x : ℂ) + Complex.I * (T v x : ℂ) := by
    intro x
    rw [← (hj u hu2 x).2, ← (hj v hv2 x).2, czOperator, czOperator, czOperator,
      ← integral_const_mul, ← integral_add (hj u hu2 x).1 ((hj v hv2 x).1.const_mul _)]
    congr 1; funext y
    conv_lhs => rw [← Complex.re_add_im (f y)]
    simp only [hu, hv]; ring
  have hTf : AEStronglyMeasurable (czOperator K₂ r f) volume :=
    @czOperator_aestronglyMeasurable' (Rd d) d _
      (InnerProductSpace.DoublingMeasure.mono (by simp)) r K₂ hKm _ hf2.aestronglyMeasurable
  refine ⟨hTf, ?_⟩
  have hnorm : ∀ x, ‖czOperator K₂ r f x‖ ≤ ‖T u x‖ + ‖T v x‖ := by
    intro x
    rw [hpt]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
  have hre : eLpNorm u 2 volume ≤ eLpNorm f 2 volume :=
    eLpNorm_mono hu2.aestronglyMeasurable fun y => by
      rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
  have him : eLpNorm v 2 volume ≤ eLpNorm f 2 volume :=
    eLpNorm_mono hv2.aestronglyMeasurable fun y => by
      rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm _
  have hC : ENNReal.ofReal A + ENNReal.ofReal A ≤ (C_Ts a : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_add hA0 hA0, ← two_mul]
    have h1 : 2 * A ≤ a := (Nat.le_ceil _).trans (by exact_mod_cast ha)
    have h2 : a ≤ 2 ^ a ^ 3 :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.le_self_pow (by norm_num) a))
    calc ENNReal.ofReal (2 * A) ≤ ENNReal.ofReal a := ENNReal.ofReal_le_ofReal h1
      _ = (a : ℝ≥0∞) := ENNReal.ofReal_natCast a
      _ ≤ ((2 ^ a ^ 3 : ℕ) : ℝ≥0∞) := by exact_mod_cast h2
      _ = (C_Ts a : ℝ≥0∞) := by simp [C_Ts]
  calc eLpNorm (czOperator K₂ r f) 2 volume
      ≤ eLpNorm (fun x => ‖T u x‖ + ‖T v x‖) 2 volume :=
        eLpNorm_mono_real hTf fun x => hnorm x
    _ ≤ eLpNorm (fun x => ‖T u x‖) 2 volume + eLpNorm (fun x => ‖T v x‖) 2 volume :=
        eLpNorm_add_le (f := fun x => ‖T u x‖) (g := fun x => ‖T v x‖) (by norm_num)
    _ = eLpNorm (T u) 2 volume + eLpNorm (T v) 2 volume := by
        rw [eLpNorm_norm _ (hTm u hu2), eLpNorm_norm _ (hTm v hv2)]
    _ ≤ ENNReal.ofReal A * eLpNorm u 2 volume + ENNReal.ofReal A * eLpNorm v 2 volume :=
        add_le_add (hA r hr u hu2) (hA r hr v hv2)
    _ ≤ ENNReal.ofReal A * eLpNorm f 2 volume + ENNReal.ofReal A * eLpNorm f 2 volume := by
        gcongr
    _ = (ENNReal.ofReal A + ENNReal.ofReal A) * eLpNorm f 2 volume := by ring
    _ ≤ (C_Ts a : ℝ≥0∞) * eLpNorm f 2 volume := by gcongr


/-- **Subgoal** (Theorem 2.6, T2.6k, our own argument; the paper cites [Ste70]): weak type
`(1,1)` of the truncated Riesz operators, uniformly in `r > 0`, on bounded real data with
finite-measure support: Carleson's `czOperator_weak_1_1` with T2.6i, T2.6j, doubling `2^d ≤ 2^a`. -/
theorem weakType_one_rieszTruncation {d : ℕ} (hd : 0 < d) (j : Fin d) :
    ∃ C : ℝ≥0, ∀ r : ℝ, 0 < r → ∀ g : Rd d → ℝ, BoundedFiniteSupport g volume →
      ∀ t : ℝ, 0 < t →
        ENNReal.ofReal t * volume {x | t < |Real.Gamma (((d : ℝ) + 1) / 2) /
          Real.pi ^ (((d : ℝ) + 1) / 2) *
            ∫ z in {z : Rd d | r ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z)|} ≤
          C * eLpNorm g 1 volume := by
  obtain ⟨a₀, ha₀⟩ := isTwoSidedKernel_riesz hd j
  obtain ⟨a₁, ha₁⟩ := hasBoundedStrongType_czOperator_riesz hd j
  set a := max (max a₀ a₁) (max 4 d) with hadef
  refine ⟨C10_0_3 a, fun r hr g hg t ht => ?_⟩
  set c := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  set K₂ : Rd d → Rd d → ℂ := fun x y =>
    ((c * (Rd.coord j (x - y) / ‖x - y‖ ^ ((d : ℝ) + 1)) : ℝ) : ℂ) with hK₂
  have hK := ha₀ a (by omega)
  have hT := ha₁ a (by omega) r hr
  have hdA : (2 : ℝ≥0) ^ Module.finrank ℝ (Rd d) ≤ ((defaultA a : ℕ) : ℝ≥0) := by
    simp only [finrank_euclideanSpace_fin, defaultA, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hW := @czOperator_weak_1_1 (Rd d) a _ (InnerProductSpace.DoublingMeasure.mono hdA) r K₂
    hK (by omega) hr hT
  set G : Rd d → ℂ := fun y => (g y : ℂ) with hG
  have hGb : BoundedFiniteSupport G volume := by
    refine ⟨hg.memLp_top.ofReal, ?_⟩
    have : Function.support G = Function.support g := by
      ext y; simp [hG]
    rw [this]; exact hg.measure_support_lt
  obtain ⟨hTm, hTw⟩ := hW G hGb
  rw [wnorm_one hTm] at hTw
  have h1 := (le_iSup (fun s : ℝ≥0 => (s : ℝ≥0∞) * distribution (czOperator K₂ r G) s volume)
    t.toNNReal).trans hTw
  have hset : {x | t < |c * ∫ z in {z : Rd d | r ≤ ‖z‖},
      Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z)|} =
      {x | ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < ‖czOperator K₂ r G x‖ₑ} := by
    ext x
    simp only [mem_ofPred_eq]
    rw [(czOperator_riesz_ofReal hd j (hg.memLp 2) hr x).2, ← ofReal_norm, Complex.norm_real,
      Real.norm_eq_abs, ENNReal.ofNNReal_toNNReal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
  have hnorm : eLpNorm G 1 volume = eLpNorm g 1 volume :=
    eLpNorm_congr_norm_ae hGb.aestronglyMeasurable hg.aestronglyMeasurable
      (Eventually.of_forall fun y => Complex.norm_real _)
  rw [hset, ← ENNReal.ofNNReal_toNNReal, ← hnorm]
  exact h1


/-- **Subgoal** (Theorem 2.6, T2.6l0, our own argument; the paper cites [Ste70]): weak-type
bounds pass to pointwise limits: if `F_n → G` pointwise and `t μ{|F_n| > t} ≤ B` for all `n`, then
`t μ{|G| > t} ≤ B` (`{|G| > t} ⊆ ⋃_M ⋂_{n ≥ M} {|F_n| > t}`, continuity from below). -/
theorem weak_bound_of_tendsto {X : Type*} [MeasurableSpace X] (μ : Measure X) {F : ℕ → X → ℝ}
    {G : X → ℝ}
    (hF : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x))) {t : ℝ} {B : ℝ≥0∞}
    (hB : ∀ n, ENNReal.ofReal t * μ {x | t < |F n x|} ≤ B) :
    ENNReal.ofReal t * μ {x | t < |G x|} ≤ B := by
  set S : ℕ → Set X := fun M => ⋂ n ≥ M, {x | t < |F n x|} with hS
  have hmono : Monotone S := by
    intro M M' hMM' x hx
    simp only [hS, mem_iInter] at hx ⊢
    exact fun n hn => hx n (hMM'.trans hn)
  have hsub : {x | t < |G x|} ⊆ ⋃ M, S M := by
    intro x hx
    have h := ((hF x).abs.eventually (lt_mem_nhds hx))
    obtain ⟨M, hM⟩ := eventually_atTop.1 h
    exact mem_iUnion.2 ⟨M, by simp only [hS, mem_iInter]; exact fun n hn => hM n hn⟩
  calc ENNReal.ofReal t * μ {x | t < |G x|} ≤ ENNReal.ofReal t * μ (⋃ M, S M) := by
        gcongr
    _ = ⨆ M, ENNReal.ofReal t * μ (S M) := by
        rw [hmono.measure_iUnion, ENNReal.mul_iSup]
    _ ≤ B := by
        refine iSup_le fun M => le_trans ?_ (hB M)
        gcongr
        intro x hx
        simp only [hS, mem_iInter] at hx
        exact hx M le_rfl


/-- **Subgoal** (Theorem 2.6, T2.6l, our own argument; the paper cites [Ste70]): weak type
`(1,1)` of the truncated Riesz operators on Schwartz `f`, uniformly in `r > 0`: apply T2.6k to
`f 1_{B(0, N+1)}`, dominated convergence (T2.6e) as `N → ∞`, and T2.6l0. -/
theorem weakType_one_rieszTruncation_schwartz {d : ℕ} (hd : 0 < d) (j : Fin d) :
    ∃ C : ℝ≥0, ∀ r : ℝ, 0 < r → ∀ (f : SchwartzMap (Rd d) ℝ) (t : ℝ), 0 < t →
        ENNReal.ofReal t * volume {x | t < |Real.Gamma (((d : ℝ) + 1) / 2) /
          Real.pi ^ (((d : ℝ) + 1) / 2) *
            ∫ z in {z : Rd d | r ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * f (x - z)|} ≤
          C * eLpNorm (f : Rd d → ℝ) 1 volume := by
  obtain ⟨C, hC⟩ := weakType_one_rieszTruncation hd j
  refine ⟨C, fun r hr f t ht => ?_⟩
  set c := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  set K : Rd d → ℝ := fun z => Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) with hK
  set S : Set (Rd d) := {z : Rd d | r ≤ ‖z‖} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  set g : ℕ → Rd d → ℝ := fun N => (Metric.ball (0 : Rd d) (N + 1)).indicator f with hg
  have hgb : ∀ N, BoundedFiniteSupport (g N) volume := by
    intro N
    refine ⟨(f.memLp ⊤ volume).indicator
      (Metric.isOpen_ball (x := (0 : Rd d))).measurableSet.nullMeasurableSet, ?_⟩
    exact lt_of_le_of_lt (measure_mono Set.support_indicator_subset)
      (measure_ball_lt_top (x := (0 : Rd d)) (r := N + 1))
  have hgn : ∀ N, eLpNorm (g N) 1 volume ≤ eLpNorm (f : Rd d → ℝ) 1 volume := fun N =>
    eLpNorm_indicator_le _ measurableSet_ball.nullMeasurableSet
  refine weak_bound_of_tendsto volume (F := fun N x => c * ∫ z in S, K z * g N (x - z))
    (fun x => ?_) (fun N => (hC r hr (g N) (hgb N) t ht).trans (by gcongr; exact hgn N))
  refine Tendsto.const_mul c ?_
  have hint : Integrable (fun z => S.indicator K z * f (x - z)) :=
    (integrable_mul_sub_and_enorm_le (memLp_two_rieszKernel_truncation hd j hr)
      (f.memLp 2 volume) x).1
  have hint' : IntegrableOn (fun z => K z * f (x - z)) S volume := by
    refine (integrable_indicator_iff hSm).1 ?_
    convert hint using 1
    funext z; simp only [indicator_mul_left]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖K z * f (x - z)‖)
    (fun N => ?_) hint'.norm (fun N => Eventually.of_forall fun z => ?_)
    (Eventually.of_forall fun z => ?_)
  · refine ((measurable_rieszKernel j).aestronglyMeasurable.mul ?_)
    have hm := ((f.memLp ⊤ volume).indicator
      (Metric.isOpen_ball (x := (0 : Rd d)) (ε := N + 1)).measurableSet.nullMeasurableSet)
    exact (hm.aestronglyMeasurable.comp_measurePreserving
      ((volume : Measure (Rd d)).measurePreserving_sub_left x)).restrict
  · simp only [hg, norm_mul]
    gcongr
    by_cases hz : x - z ∈ Metric.ball (0 : Rd d) (N + 1)
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, norm_zero]; exact norm_nonneg _
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x - z‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have : x - z ∈ Metric.ball (0 : Rd d) (n + 1) := by
      rw [mem_ball_zero_iff]
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    simp only [hg, hK, indicator_of_mem this]


/-- **Subgoal** (Theorem 2.6, T2.6: weak type `(1,1)` of `R_j` (Calderón–Zygmund decomposition,
T2.1, T2.5; cf. Carleson's `WeakCalderonZygmund`)). -/
theorem weakType_one_rieszTransform {d : ℕ} (hd : 0 < d) (j : Fin d) :
    ∃ C : ℝ≥0, ∀ (f : SchwartzMap (Rd d) ℝ) (t : ℝ), 0 < t →
      ENNReal.ofReal t * volume {x | t < |rieszTransform d j f x|} ≤
        C * eLpNorm (f : Rd d → ℝ) 1 volume := by
  obtain ⟨C, hC⟩ := weakType_one_rieszTruncation_schwartz hd j
  refine ⟨C, fun f t ht => ?_⟩
  have hr : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  refine weak_bound_of_tendsto volume (F := fun n x =>
    Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
      ∫ z in {z : Rd d | 1 / ((n : ℝ) + 1) ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * f (x - z))
    (fun x => ?_) (fun n => hC _ (hr n) f t ht)
  obtain ⟨L, hL⟩ := tendsto_rieszTruncation hd j f x
  have hR : rieszTransform d j f x = L := by
    rw [rieszTransform]; exact hL.limUnder_eq
  rw [hR]
  have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun n => hr n)
  exact hL.comp hseq

/-- **Subgoal** (Theorem 2.6, T2.7a, our own argument; the paper cites [Ste70]): for `r > 0`
and `g ∈ L¹ ∪ L²`, `z ↦ K_j(z) g(x - z)` is integrable on `{|z| ≥ r}` (`K_j` is bounded there by
T2.1 for `L¹`; T2.6d, T2.6e for `L²`), so the truncated operator is additive on `L¹ ∪ L²`. -/
theorem integrableOn_rieszTruncation {d : ℕ} (hd : 0 < d) (j : Fin d) {r : ℝ} (hr : 0 < r)
    {g : Rd d → ℝ}
    (hg : MemLp g 1 volume ∨ MemLp g 2 volume) (x : Rd d) :
    IntegrableOn (fun z => Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z))
      {z : Rd d | r ≤ ‖z‖} volume := by
  set S : Set (Rd d) := {z : Rd d | r ≤ ‖z‖} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  rcases hg with hg1 | hg2
  · obtain ⟨C, hC⟩ := rieszKernel_bounds hd j
    have hgi : IntegrableOn (fun z => g (x - z)) S volume :=
      ((memLp_one_iff_integrable.1 hg1).comp_sub_left x).integrableOn
    refine hgi.bdd_mul (c := |C| * r ^ (-(d : ℝ)))
      (measurable_rieszKernel j).aestronglyMeasurable ?_
    refine (ae_restrict_iff' hSm).2 (Eventually.of_forall fun z hz => ?_)
    have hz : r ≤ ‖z‖ := hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hr hz)
    rw [Real.norm_eq_abs]
    refine (hC z hz0).1.trans ?_
    calc C * ‖z‖ ^ (-(d : ℝ)) ≤ |C| * ‖z‖ ^ (-(d : ℝ)) := by
          gcongr; exact le_abs_self C
      _ ≤ |C| * r ^ (-(d : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hz
            (show -(d : ℝ) ≤ 0 by linarith [(d.cast_nonneg : (0:ℝ) ≤ d)])) (abs_nonneg C)
  · have hint := (integrable_mul_sub_and_enorm_le (memLp_two_rieszKernel_truncation hd j hr)
      hg2 x).1
    refine (integrable_indicator_iff hSm).1 ?_
    convert hint using 1
    funext z; by_cases hz : r ≤ ‖z‖ <;> simp [hS, indicator, hz]


/-- **Subgoal** (Theorem 2.6, T2.7b, our own argument; the paper cites [Ste70]): the truncated
Riesz operator maps a.e.-strongly measurable `g` to an a.e.-strongly measurable function (replace
`g` by a measurable version, `z ↦ x - z` preserves volume; Fubini measurability). -/
theorem aestronglyMeasurable_rieszTruncation {d : ℕ} (j : Fin d) (r : ℝ) {g : Rd d → ℝ}
    (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (fun x => Real.Gamma (((d : ℝ) + 1) / 2) /
      Real.pi ^ (((d : ℝ) + 1) / 2) *
        ∫ z in {z : Rd d | r ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z)) volume := by
  set S : Set (Rd d) := {z : Rd d | r ≤ ‖z‖} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  set K : Rd d → ℝ := fun z => Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) with hK
  set g' := hg.mk g with hg'
  have hg'm : StronglyMeasurable g' := hg.stronglyMeasurable_mk
  have heq : ∀ x, ∫ z in S, K z * g (x - z) = ∫ z, S.indicator K z * g' (x - z) := by
    intro x
    have hmp : MeasurePreserving (fun z : Rd d => x - z) volume volume :=
      (volume : Measure (Rd d)).measurePreserving_sub_left x
    have hae : (fun z => g (x - z)) =ᵐ[volume] fun z => g' (x - z) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hg.ae_eq_mk
    rw [← integral_indicator hSm]
    refine integral_congr_ae (hae.mono fun z hz => ?_)
    by_cases h : z ∈ S
    · simp only [indicator_of_mem h, hz]
    · simp only [indicator_of_notMem h, zero_mul]
  have hjm : StronglyMeasurable (fun p : Rd d × Rd d => S.indicator K p.2 * g' (p.1 - p.2)) :=
    (((measurable_rieszKernel j).indicator hSm).comp measurable_snd).mul
      (hg'm.measurable.comp (measurable_fst.sub measurable_snd)) |>.stronglyMeasurable
  have hm : StronglyMeasurable (fun x : Rd d =>
      ∫ z, S.indicator K z * g' (x - z) ∂(volume : Measure (Rd d))) :=
    hjm.integral_prod_right'
  refine (hm.aestronglyMeasurable.const_mul (Real.Gamma (((d : ℝ) + 1) / 2) /
      Real.pi ^ (((d : ℝ) + 1) / 2))).congr (Eventually.of_forall fun x => ?_)
  exact congrArg _ (heq x).symm


/-- **Subgoal** (Theorem 2.6, T2.7c, our own argument; the paper cites [Ste70]): weak type
`(1,1)` of the truncated Riesz operators on all of `L¹`, uniformly in `r > 0`: T2.6k on the
cutoffs `g 1_{|g| ≤ N, |y| < N+1}`, dominated convergence (T2.7a) and T2.6l0. -/
theorem weakType_one_rieszTruncation_L1 {d : ℕ} (hd : 0 < d) (j : Fin d) :
    ∃ C : ℝ≥0, ∀ r : ℝ, 0 < r → ∀ g : Rd d → ℝ, MemLp g 1 volume → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * volume {x | t < |Real.Gamma (((d : ℝ) + 1) / 2) /
        Real.pi ^ (((d : ℝ) + 1) / 2) *
          ∫ z in {z : Rd d | r ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z)|} ≤
        C * eLpNorm g 1 volume := by
  obtain ⟨C, hC⟩ := weakType_one_rieszTruncation hd j
  refine ⟨C, fun r hr g hg t ht => ?_⟩
  set c := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  set K : Rd d → ℝ := fun z => Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) with hK
  set S : Set (Rd d) := {z : Rd d | r ≤ ‖z‖} with hS
  set g' := hg.aestronglyMeasurable.mk g with hg'
  have hg'm : StronglyMeasurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hgg' : g =ᵐ[volume] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hg'1 : MemLp g' 1 volume := hg.ae_eq hgg'
  have heq : ∀ x, ∫ z in S, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z) =
      ∫ z in S, K z * g' (x - z) := by
    intro x
    have hmp : MeasurePreserving (fun z : Rd d => x - z) volume volume :=
      (volume : Measure (Rd d)).measurePreserving_sub_left x
    have hae : (fun z => g (x - z)) =ᵐ[volume] fun z => g' (x - z) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hgg'
    exact integral_congr_ae (ae_restrict_of_ae (hae.mono fun z hz => by simp only [hz, hK]))
  have hnorm : eLpNorm g 1 volume = eLpNorm g' 1 volume := eLpNorm_congr_ae hgg'
  simp_rw [heq, hnorm]
  set B : ℕ → Set (Rd d) := fun N => {y | |g' y| ≤ N} ∩ Metric.ball (0 : Rd d) (N + 1) with hB
  have hBm : ∀ N, MeasurableSet (B N) := fun N =>
    (measurableSet_le hg'm.measurable.abs measurable_const).inter measurableSet_ball
  set gN : ℕ → Rd d → ℝ := fun N => (B N).indicator g' with hgN
  have hgb : ∀ N, BoundedFiniteSupport (gN N) volume := by
    intro N
    refine ⟨memLp_top_of_bound
      (hg'm.aestronglyMeasurable.indicator (hBm N)) N (Eventually.of_forall fun y => ?_), ?_⟩
    · by_cases hy : y ∈ B N
      · rw [hgN]; simp only [indicator_of_mem hy, Real.norm_eq_abs]; exact hy.1
      · rw [hgN]; simp only [indicator_of_notMem hy, norm_zero]; positivity
    · exact lt_of_le_of_lt (measure_mono (Set.support_indicator_subset.trans inter_subset_right))
        (measure_ball_lt_top (x := (0 : Rd d)) (r := N + 1))
  have hgn : ∀ N, eLpNorm (gN N) 1 volume ≤ eLpNorm g' 1 volume := fun N =>
    eLpNorm_indicator_le _ (hBm N).nullMeasurableSet
  refine weak_bound_of_tendsto volume (F := fun N x => c * ∫ z in S, K z * gN N (x - z))
    (fun x => ?_) (fun N => (hC r hr (gN N) (hgb N) t ht).trans (by gcongr; exact hgn N))
  refine Tendsto.const_mul c ?_
  have hint : IntegrableOn (fun z => K z * g' (x - z)) S volume :=
    integrableOn_rieszTruncation hd j hr (Or.inl hg'1) x
  refine tendsto_integral_of_dominated_convergence (fun z => ‖K z * g' (x - z)‖)
    (fun N => ?_) hint.norm (fun N => Eventually.of_forall fun z => ?_)
    (Eventually.of_forall fun z => ?_)
  · refine ((measurable_rieszKernel j).aestronglyMeasurable.mul ?_)
    exact ((hg'm.aestronglyMeasurable.indicator (hBm N)).comp_measurePreserving
      ((volume : Measure (Rd d)).measurePreserving_sub_left x)).restrict
  · simp only [hgN, norm_mul]
    gcongr
    by_cases hz : x - z ∈ B N
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, norm_zero]; exact norm_nonneg _
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (max ‖x - z‖ |g' (x - z)|)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have : x - z ∈ B n := by
      refine ⟨?_, ?_⟩
      · show |g' (x - z)| ≤ n
        linarith [le_max_right ‖x - z‖ |g' (x - z)|]
      · rw [mem_ball_zero_iff]; linarith [le_max_left ‖x - z‖ |g' (x - z)|]
    simp only [hgN, indicator_of_mem this]


/-- **Subgoal** (Theorem 2.6, T2.7d, our own argument; the paper cites [Ste70]): `L^p` bound
of the truncated Riesz operators for `1 < p < 2`, uniformly in `r > 0`: Carleson's Marcinkiewicz
theorem `exists_hasStrongType_real_interpolation` from weak `(1,1)` (T2.7c) and `(2,2)` (T2.6f). -/
theorem eLpNorm_rieszTruncation_le_of_lt_two {d : ℕ} (hd : 0 < d) (j : Fin d)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    ∃ C : ℝ≥0, ∀ r : ℝ, 0 < r → ∀ g : Rd d → ℝ, MemLp g (ENNReal.ofReal p) volume →
      eLpNorm (fun x => Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
          ∫ z in {z : Rd d | r ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z))
          (ENNReal.ofReal p) volume ≤
        C * eLpNorm g (ENNReal.ofReal p) volume := by
  obtain ⟨C₀', hC₀'⟩ := weakType_one_rieszTruncation_L1 hd j
  obtain ⟨A, hA0, hA⟩ := exists_eLpNorm_two_rieszTruncation_le_memLp hd j
  set C₀ : ℝ≥0 := C₀' + 1 with hC₀
  set C₁ : ℝ≥0 := A.toNNReal + 1 with hC₁
  set t : ℝ≥0∞ := ENNReal.ofReal (2 - 2 / p) with htdef
  have hp0 : 0 < p := by linarith
  have h2p : 2 / p < 2 := by rw [div_lt_iff₀ hp0]; linarith
  have h2p' : 1 < 2 / p := by rw [lt_div_iff₀ hp0]; linarith
  have ht : t ∈ Ioo 0 1 := by
    refine ⟨ENNReal.ofReal_pos.2 (by linarith), ?_⟩
    rw [htdef, ENNReal.ofReal_lt_one]; linarith
  have hexp : (ENNReal.ofReal p)⁻¹ = (1 - t) / 1 + t / 2 := by
    have e1 : 1 - t = ENNReal.ofReal (2 / p - 1) := by
      rw [htdef, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
      congr 1; ring
    have e2 : t / 2 = ENNReal.ofReal (1 - 1 / p) := by
      rw [htdef, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
        ← ENNReal.ofReal_div_of_pos two_pos]
      congr 1; ring
    have h1p : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
    rw [e1, e2, div_one, ← ENNReal.ofReal_add (by linarith) (by linarith),
      ← ENNReal.ofReal_inv_of_pos hp0]
    congr 1; ring
  refine ⟨C_realInterpolation 1 2 1 2 (ENNReal.ofReal p) C₀ C₁ 1 t, fun r hr g hg => ?_⟩
  set T : (Rd d → ℝ) → Rd d → ℝ := fun g x =>
    Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
      ∫ z in {z : Rd d | r ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z) with hT
  have hmT : ∀ f : Rd d → ℝ, AEStronglyMeasurable f volume → AEStronglyMeasurable (T f) volume :=
    fun f hf => aestronglyMeasurable_rieszTruncation j r hf
  have hsub : AESubadditiveOn T (fun f => MemLp f 1 volume ∨ MemLp f 2 volume) 1 volume := by
    intro f g hf hg
    refine Eventually.of_forall fun x => ?_
    have hadd : T (f + g) x = T f x + T g x := by
      simp only [hT, Pi.add_apply, mul_add]
      rw [integral_add (integrableOn_rieszTruncation hd j hr hf x)
        (integrableOn_rieszTruncation hd j hr hg x)]
      ring
    rw [hadd, one_mul]
    exact enorm_add_le _ _
  have h₀ : HasWeakType T 1 1 volume volume C₀ := by
    intro f hf
    refine ⟨hmT f hf.aestronglyMeasurable, ?_⟩
    rw [wnorm_one (hmT f hf.aestronglyMeasurable)]
    refine iSup_le fun s => ?_
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    have hs0 : (0 : ℝ) < s := by positivity
    have hset : distribution (T f) s volume = volume {x | (s : ℝ) < |T f x|} := by
      rw [distribution]
      congr 1; ext x
      simp only [mem_setOf_eq, Real.enorm_eq_ofReal_abs]
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg s)
    rw [hset, ← ENNReal.ofReal_coe_nnreal]
    refine (hC₀' r hr f hf s hs0).trans ?_
    gcongr
    rw [hC₀]; exact_mod_cast le_self_add
  have h₁ : HasWeakType T 2 2 volume volume C₁ := by
    intro f hf
    refine ⟨hmT f hf.aestronglyMeasurable, ?_⟩
    refine (wnorm_le_eLpNorm (hmT f hf.aestronglyMeasurable) (by norm_num)).trans ?_
    refine (hA r hr f hf).trans ?_
    gcongr
    rw [hC₁, ENNReal.ofReal]
    exact_mod_cast le_self_add
  have hS := exists_hasStrongType_real_interpolation (T := T) (μ := volume) (ν := volume)
    (p₀ := 1) (p₁ := 2) (q₀ := 1) (q₁ := 2) (p := ENNReal.ofReal p) (q := ENNReal.ofReal p)
    ⟨one_pos, le_rfl⟩ ⟨two_pos, le_rfl⟩ (by norm_num) le_rfl ht (by positivity)
    (by positivity) hexp hexp (fun f hf => hmT f hf.aestronglyMeasurable) hsub h₀ h₁
  exact (hS g hg).2


/-- **Subgoal** (Theorem 2.6, T2.7: Marcinkiewicz interpolation between T2.6 and T2.5:
`‖R_j f‖_p ≤ C_p ‖f‖_p` for `1 < p ≤ 2` (cf. Carleson's `RealInterpolation`)). -/
theorem eLpNorm_rieszTransform_le_of_le_two {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ}
    (hp : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0, ∀ f : SchwartzMap (Rd d) ℝ,
      eLpNorm (rieszTransform d j f) (ENNReal.ofReal p) volume ≤
        C * eLpNorm (f : Rd d → ℝ) (ENNReal.ofReal p) volume := by
  rcases hp2.lt_or_eq with hp2 | rfl
  · obtain ⟨C, hC⟩ := eLpNorm_rieszTruncation_le_of_lt_two hd j hp hp2
    refine ⟨C, fun f => ?_⟩
    have hr : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
    set F : ℕ → Rd d → ℝ := fun n x =>
      Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
        ∫ z in {z : Rd d | 1 / ((n : ℝ) + 1) ≤ ‖z‖},
          Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * f (x - z) with hF
    have hFm : ∀ n, AEStronglyMeasurable (F n) volume := fun n =>
      aestronglyMeasurable_rieszTruncation j _ f.continuous.aestronglyMeasurable
    have hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (rieszTransform d j f x)) := by
      intro x
      obtain ⟨L, hL⟩ := tendsto_rieszTruncation hd j f x
      have hR : rieszTransform d j f x = L := by
        rw [rieszTransform]; exact hL.limUnder_eq
      rw [hR]
      have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun n => hr n)
      exact hL.comp hseq
    have hRm : AEStronglyMeasurable (rieszTransform d j f) volume :=
      aestronglyMeasurable_of_tendsto_ae atTop hFm (ae_of_all _ hlim)
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hFm _ hRm (ae_of_all _ hlim)).trans ?_
    exact liminf_le_of_frequently_le' (Frequently.of_forall fun n =>
      hC _ (hr n) f (f.memLp _ volume))
  · refine ⟨1, fun f => ?_⟩
    rw [ENNReal.ofReal_ofNat, ENNReal.coe_one, one_mul]
    exact eLpNorm_two_rieszTransform_le hd j f

/-- **Subgoal** (Theorem 2.6, T2.8a, our own argument; the paper cites [Ste70]): for Schwartz
`f`, `R_j f` is bounded: integrate the uniform bound T2.3b on the odd part (`|y|^{1-d}` is
integrable on the unit ball, `‖f(x ∓ ·)‖₁ = ‖f‖₁`). -/
theorem abs_rieszTransform_le_const {d : ℕ} (hd : 0 < d) (j : Fin d) (f : SchwartzMap (Rd d) ℝ) :
    ∃ B : ℝ, ∀ x : Rd d, |rieszTransform d j f x| ≤ B := by
  obtain ⟨C, hC0, hC⟩ := norm_rieszOdd_le hd j f
  set c := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  have hc : 0 < c := div_pos (Real.Gamma_pos_of_pos (by positivity)) (by positivity)
  set M := SchwartzMap.seminorm ℝ 0 1 f
  set φ : Rd d → ℝ := (Metric.ball (0 : Rd d) 1).indicator
    (fun y => C * M * ‖y‖ ^ (-((d : ℝ) - 1))) with hφ
  have hfin : (Module.finrank ℝ (Rd d) : ℝ) = d := by simp
  have hφi : Integrable φ := by
    refine (integrable_indicator_iff measurableSet_ball).2 ?_
    refine integrableOn_ball_of_norm_le_rpow (C := C * M) (α := (d : ℝ) - 1) (by simp; omega)
      (by rw [hfin]; linarith) (Eventually.of_forall fun y => ?_)
      ((measurable_const.mul (measurable_norm.pow_const _)).aestronglyMeasurable)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hfi : Integrable (fun y : Rd d => ‖f y‖) := (f.integrable (μ := volume)).norm
  refine ⟨c * ((∫ y, φ y) + C * ((∫ y, ‖f y‖) + ∫ y, ‖f y‖)), fun x => ?_⟩
  have hs : Integrable (fun y : Rd d => ‖f (x - y)‖) :=
    ((f.integrable (μ := volume)).comp_sub_left x).norm
  have ha : Integrable (fun y : Rd d => ‖f (x + y)‖) :=
    ((f.integrable (μ := volume)).comp_add_left x).norm
  have hr : Integrable (fun y : Rd d => C * (‖f (x - y)‖ + ‖f (x + y)‖)) :=
    (hs.add ha).const_mul C
  have hb : Integrable (fun y : Rd d => φ y + C * (‖f (x - y)‖ + ‖f (x + y)‖)) := hφi.add hr
  have h1 : ∫ y, ‖f (x - y)‖ = ∫ y, ‖f y‖ := integral_sub_left_eq_self (fun y => ‖f y‖) volume x
  have h2 : ∫ y, ‖f (x + y)‖ = ∫ y, ‖f y‖ := integral_add_left_eq_self (fun y => ‖f y‖) x
  rw [rieszTransform_eq_odd hd j f x, abs_mul, abs_of_pos hc]
  gcongr
  refine (norm_integral_le_of_norm_le hb (Eventually.of_forall fun y => hC x y)).trans
    (le_of_eq ?_)
  rw [integral_add hφi hr, integral_const_mul, integral_add hs ha, h1, h2]


/-- **Subgoal** (Theorem 2.6, T2.8b, our own argument; the paper cites [Ste70]): for Schwartz
`f` and `p ≥ 2`, `R_j f ∈ L^p`: `R_j f ∈ L²` (T2.5) and is bounded (T2.8a), so it equals its
truncation at height `B`, which is in `L^p` (Carleson's `trunc_Lp_Lq_higher`). -/
theorem memLp_rieszTransform_of_two_le {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp : 2 ≤ p)
    (f : SchwartzMap (Rd d) ℝ) :
    MemLp (rieszTransform d j f) (ENNReal.ofReal p) volume := by
  have hr : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  set F : ℕ → Rd d → ℝ := fun n x =>
    Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
      ∫ z in {z : Rd d | 1 / ((n : ℝ) + 1) ≤ ‖z‖},
        Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * f (x - z) with hF
  have hFm : ∀ n, AEStronglyMeasurable (F n) volume := fun n =>
    aestronglyMeasurable_rieszTruncation j _ f.continuous.aestronglyMeasurable
  have hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (rieszTransform d j f x)) := by
    intro x
    obtain ⟨L, hL⟩ := tendsto_rieszTruncation hd j f x
    have hR : rieszTransform d j f x = L := by
      rw [rieszTransform]; exact hL.limUnder_eq
    rw [hR]
    have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun n => hr n)
    exact hL.comp hseq
  have hRm : AEStronglyMeasurable (rieszTransform d j f) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hFm (ae_of_all _ hlim)
  have h2 : MemLp (rieszTransform d j f) 2 volume :=
    (eLpNorm_two_rieszTransform_le hd j f).trans_lt (f.memLp 2 volume).eLpNorm_lt_top
  obtain ⟨B, hB⟩ := abs_rieszTransform_le_const hd j f
  have hq : (2 : ℝ≥0∞) ∈ Ioc 0 (ENNReal.ofReal p) :=
    ⟨by norm_num, by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp⟩
  have h := trunc_Lp_Lq_higher hq h2 (t := ENNReal.ofReal B) ENNReal.ofReal_ne_top
  convert h using 1
  funext x
  simp only [trnc, trunc, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal (hB x), ite_true]


/-- **Subgoal** (Theorem 2.6, T2.8c1, our own argument; the paper cites [Ste70]): Hölder for
real integrals, `‖∫ u v‖ ≤ ‖u‖_P ‖v‖_Q` for conjugate `P, Q`
(Mathlib's `eLpNorm_smul_le_mul_eLpNorm`). -/
theorem enorm_integral_mul_le {d : ℕ} {P Q : ℝ≥0∞} [ENNReal.HolderConjugate P Q] {u v : Rd d → ℝ}
    (hu : AEStronglyMeasurable u volume) (hv : AEStronglyMeasurable v volume) :
    ‖∫ x, u x * v x‖ₑ ≤ eLpNorm u P volume * eLpNorm v Q volume := by
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have h := eLpNorm_smul_le_mul_eLpNorm (p := P) (q := Q) (r := 1) hu hv
  rw [eLpNorm_one_eq_lintegral_enorm] at h
  · exact h
  · exact hu.mul hv


/-- **Subgoal** (Theorem 2.6, T2.8c2, our own argument; the paper cites [Ste70]): norming
function. If `h ∈ L^p`, `1 < p < ∞`, and `‖∫ h G‖ ≤ M ‖G‖_{p'}` for all `G ∈ L^{p'}`, then
`‖h‖_p ≤ M`. Test against `G = |h|^{p-2} h`, so `h G = |h|^p` and
`‖G‖_{p'} = ‖h‖_p^{p-1}`. -/
theorem eLpNorm_le_of_dual {d : ℕ} {p : ℝ} (hp : 1 < p) {h : Rd d → ℝ}
    (hh : MemLp h (ENNReal.ofReal p) volume) {M : ℝ≥0∞}
    (hM : ∀ G : Rd d → ℝ, MemLp G (ENNReal.ofReal (p / (p - 1))) volume →
      ‖∫ x, h x * G x‖ₑ ≤ M * eLpNorm G (ENNReal.ofReal (p / (p - 1))) volume) :
    eLpNorm h (ENNReal.ofReal p) volume ≤ M := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set G : Rd d → ℝ := fun x => |h x| ^ (p - 2) * h x with hGdef
  have hnG : ∀ x, ‖G x‖ = ‖h x‖ ^ (p - 1) := by
    intro x
    simp only [hGdef, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rcases eq_or_lt_of_le (abs_nonneg (h x)) with h0 | h0
    · rw [← h0]; simp [Real.zero_rpow hp1.ne']
    · rw [← Real.rpow_add_one h0.ne']; congr 1; ring
  have hhG : ∀ x, h x * G x = ‖h x‖ ^ p := by
    intro x
    simp only [hGdef, Real.norm_eq_abs]
    rcases eq_or_lt_of_le (abs_nonneg (h x)) with h0 | h0
    · have : h x = 0 := abs_eq_zero.1 h0.symm
      rw [this]; simp [Real.zero_rpow hp0.ne']
    · have hsq : h x * h x = |h x| * |h x| := (abs_mul_abs_self _).symm
      calc h x * (|h x| ^ (p - 2) * h x) = |h x| ^ (p - 2) * (h x * h x) := by ring
        _ = |h x| ^ (p - 2) * |h x| * |h x| := by rw [hsq]; ring
        _ = |h x| ^ p := by
          rw [← Real.rpow_add_one h0.ne', ← Real.rpow_add_one h0.ne']; congr 1; ring
  have hGm : AEStronglyMeasurable G volume :=
    ((continuous_abs.comp_aestronglyMeasurable hh.aestronglyMeasurable).aemeasurable.pow_const
      (p - 2)).aestronglyMeasurable.mul hh.aestronglyMeasurable
  have hPQ : ENNReal.ofReal p / ENNReal.ofReal (p - 1) = ENNReal.ofReal (p / (p - 1)) :=
    (ENNReal.ofReal_div_of_pos hp1).symm
  have hQ1 : ENNReal.ofReal (p / (p - 1)) * ENNReal.ofReal (p - 1) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  have hr : MemLp (fun x => ‖h x‖ ^ (p - 1)) (ENNReal.ofReal (p / (p - 1))) volume := by
    have := hh.norm_rpow_div (ENNReal.ofReal (p - 1))
    rwa [ENNReal.toReal_ofReal hp1.le, hPQ] at this
  have hGL : MemLp G (ENNReal.ofReal (p / (p - 1))) volume :=
    hr.congr_norm hGm (ae_of_all _ fun x => by
      rw [hnG x,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
  have hGn : eLpNorm G (ENNReal.ofReal (p / (p - 1))) volume =
      eLpNorm h (ENNReal.ofReal p) volume ^ (p - 1) := by
    rw [eLpNorm_congr_norm_ae (g := fun x => ‖h x‖ ^ (p - 1)) hGm hr.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [hnG x, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]),
      eLpNorm_norm_rpow _ hh.aestronglyMeasurable hp1, hQ1]
  have key := hM G hGL
  rw [hGn] at key
  simp only [hhG] at key
  have hN := hh.eLpNorm_eq_integral_rpow_norm (by simpa using hp0) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp0.le] at hN
  have hI0 : 0 ≤ ∫ x, ‖h x‖ ^ p := integral_nonneg fun x => by positivity
  set I := ∫ x, ‖h x‖ ^ p with hI
  have hn0 : 0 ≤ I ^ p⁻¹ := Real.rpow_nonneg hI0 _
  set n := I ^ p⁻¹ with hn
  rw [hN] at key ⊢
  rw [ENNReal.ofReal_rpow_of_nonneg hn0 hp1.le, Real.enorm_eq_ofReal hI0] at key
  by_cases hMt : M = ⊤
  · simp [hMt]
  rw [← ENNReal.ofReal_toReal hMt] at key ⊢
  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at key
  have key' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key
  rcases eq_or_lt_of_le hn0 with h0 | h0
  · rw [← h0]; simp
  apply ENNReal.ofReal_le_ofReal
  have hnp : n * n ^ (p - 1) = I := by
    rw [Real.rpow_sub_one h0.ne', mul_div_cancel₀ _ h0.ne', hn, Real.rpow_inv_rpow hI0 hp0.ne']
  have hpos : 0 < n ^ (p - 1) := Real.rpow_pos_of_pos h0 _
  rw [← hnp] at key'
  exact le_of_mul_le_mul_right key' hpos


/-- **Subgoal** (Theorem 2.6, T2.8c3, our own argument; the paper cites [Ste70]): density
extension. If `h ∈ L^P` and `‖∫ h g‖ ≤ M ‖g‖_Q` for every Schwartz `g` (`P, Q` conjugate,
`1 ≤ Q < ∞`), the same bound holds for every `G ∈ L^Q`: approximate `G` by Schwartz functions
in `L^Q` and pass to the limit using T2.8c1. -/
theorem enorm_integral_mul_le_of_schwartz {d : ℕ} {P Q : ℝ≥0∞} [ENNReal.HolderConjugate P Q]
    (hQ : Q ≠ ⊤)
    [Fact (1 ≤ Q)] {h : Rd d → ℝ} (hh : MemLp h P volume) {M : ℝ≥0∞}
    (hM : ∀ g : SchwartzMap (Rd d) ℝ,
      ‖∫ x, h x * g x‖ₑ ≤ M * eLpNorm (g : Rd d → ℝ) Q volume)
    (G : Rd d → ℝ) (hG : MemLp G Q volume) :
    ‖∫ x, h x * G x‖ₑ ≤ M * eLpNorm G Q volume := by
  have hQ0 : Q ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ Q)).ne'
  by_cases hMt : M = ⊤
  · by_cases hG0 : eLpNorm G Q volume = 0
    · have hGae := (eLpNorm_eq_zero_iff hQ0).1 hG0
      have : ∫ x, h x * G x = 0 := by
        rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
        · simp
        · filter_upwards [hGae] with x hx; simp [hx]
      simp [this]
    · simp [hMt, hG0]
  have hden := SchwartzMap.denseRange_toLpCLM (E := Rd d) (F := ℝ) (p := Q) hQ
    (μ := volume)
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.1 (hden (hG.toLp G))
  choose φ hφ using hu_mem
  have h1 : Tendsto (fun n => eLpNorm (⇑(φ n) - G) Q volume) atTop (𝓝 0) := by
    have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u (hG.toLp G)).1 hu_lim
    refine this.congr fun n => eLpNorm_congr_ae ?_
    rw [← hφ n, SchwartzMap.toLpCLM_apply]
    filter_upwards [(φ n).coeFn_toLp Q volume, hG.coeFn_toLp] with x hx hx'
    simp only [Pi.sub_apply, hx, hx']
  have hφm : ∀ n, MemLp (φ n : Rd d → ℝ) Q volume := fun n => (φ n).memLp Q
  have hb : ∀ n, ‖∫ x, h x * G x‖ₑ ≤ M * (eLpNorm G Q volume +
      eLpNorm (⇑(φ n) - G) Q volume) + eLpNorm h P volume * eLpNorm (⇑(φ n) - G) Q volume := by
    intro n
    have hi1 : Integrable (fun x => h x * φ n x) volume := hh.integrable_mul (hφm n)
    have hi2 : Integrable (fun x => h x * G x) volume := hh.integrable_mul hG
    have hd : ‖(∫ x, h x * φ n x) - ∫ x, h x * G x‖ₑ ≤
        eLpNorm h P volume * eLpNorm (⇑(φ n) - G) Q volume := by
      rw [← integral_sub hi1 hi2]
      refine le_of_eq_of_le ?_ (enorm_integral_mul_le (P := P) (Q := Q)
        hh.aestronglyMeasurable ((hφm n).sub hG).aestronglyMeasurable)
      congr 2 with x
      simp only [Pi.sub_apply]; ring
    have hn : eLpNorm (φ n : Rd d → ℝ) Q volume ≤
        eLpNorm G Q volume + eLpNorm (⇑(φ n) - G) Q volume := by
      have := eLpNorm_add_le (μ := volume) (p := Q) (f := G) (g := ⇑(φ n) - G)
        (Fact.out : (1 : ℝ≥0∞) ≤ Q)
      simpa only [add_sub_cancel] using this
    calc ‖∫ x, h x * G x‖ₑ
        = ‖(∫ x, h x * φ n x) - ((∫ x, h x * φ n x) - ∫ x, h x * G x)‖ₑ := by
          rw [sub_sub_cancel]
      _ ≤ ‖∫ x, h x * φ n x‖ₑ + ‖(∫ x, h x * φ n x) - ∫ x, h x * G x‖ₑ := enorm_sub_le
      _ ≤ _ := add_le_add ((hM (φ n)).trans (mul_le_mul_of_nonneg_left hn bot_le)) hd
  have hT : Tendsto (fun n => M * (eLpNorm G Q volume + eLpNorm (⇑(φ n) - G) Q volume) +
      eLpNorm h P volume * eLpNorm (⇑(φ n) - G) Q volume) atTop
      (𝓝 (M * (eLpNorm G Q volume + 0) + eLpNorm h P volume * 0)) :=
    (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add h1) (Or.inr hMt)).add
      (ENNReal.Tendsto.const_mul h1 (Or.inr hh.eLpNorm_ne_top))
  simp only [add_zero, mul_zero] at hT
  exact ge_of_tendsto' hT hb


/-- **Subgoal** (Theorem 2.6, T2.8: duality (T2.3, T2.7 at the conjugate exponent):
`‖R_j f‖_p ≤ C_p ‖f‖_p` for `2 ≤ p < ∞`). -/
theorem eLpNorm_rieszTransform_le_of_two_le {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ}
    (hp : 2 ≤ p) :
    ∃ C : ℝ≥0, ∀ f : SchwartzMap (Rd d) ℝ,
      eLpNorm (rieszTransform d j f) (ENNReal.ofReal p) volume ≤
        C * eLpNorm (f : Rd d → ℝ) (ENNReal.ofReal p) volume := by
  rcases hp.lt_or_eq with hp2 | rfl
  swap
  · exact eLpNorm_rieszTransform_le_of_le_two hd j one_lt_two le_rfl
  have hp1 : 1 < p := by linarith
  have hq1 : 1 < p / (p - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have hq2 : p / (p - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨C, hC⟩ := eLpNorm_rieszTransform_le_of_le_two hd j hq1 hq2
  refine ⟨C, fun f => ?_⟩
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal (p / (p - 1))) :=
    ((Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl).ennrealOfReal
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / (p - 1))) :=
    ⟨ENNReal.one_le_ofReal.2 hq1.le⟩
  have hRf := memLp_rieszTransform_of_two_le hd j hp f
  refine eLpNorm_le_of_dual hp1 hRf fun G hG => ?_
  refine enorm_integral_mul_le_of_schwartz ENNReal.ofReal_ne_top hRf (fun g => ?_) G hG
  rw [integral_rieszTransform_mul hd j f g, enorm_neg]
  have hRg := (memLp_rieszTransform_of_two_le hd j le_rfl g).aestronglyMeasurable
  calc ‖∫ x, f x * rieszTransform d j g x‖ₑ
      ≤ eLpNorm (f : Rd d → ℝ) (ENNReal.ofReal p) volume *
          eLpNorm (rieszTransform d j g) (ENNReal.ofReal (p / (p - 1))) volume :=
        enorm_integral_mul_le (f.memLp 1).aestronglyMeasurable hRg
    _ ≤ eLpNorm (f : Rd d → ℝ) (ENNReal.ofReal p) volume *
          (C * eLpNorm (g : Rd d → ℝ) (ENNReal.ofReal (p / (p - 1))) volume) :=
        mul_le_mul_of_nonneg_left (hC g) bot_le
    _ = _ := by ring

/-- **Subgoal** (Theorem 2.6, T2.9a, our own argument; the paper cites [Ste70]): adjointness
of the truncations on `L¹`: `∫ (T_r f) g = -∫ f (T_r g)` for integrable `f, g` (Fubini, `K_j`
bounded on `{|z| ≥ r}` by T2.1, translation, and oddness of `K_j 1_{|z| ≥ r}`). -/
theorem integral_rieszTruncation_mul {d : ℕ} (hd : 0 < d) (j : Fin d) {r : ℝ} (hr : 0 < r)
    {f g : Rd d → ℝ} (hf : Integrable f) (hg : Integrable g) :
    ∫ x, (∫ z in {z : Rd d | r ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * f (x - z)) * g x =
      -∫ x, f x * ∫ z in {z : Rd d | r ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z) := by
  obtain ⟨C, hC⟩ := rieszKernel_bounds hd j
  set K := fun y : Rd d => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) with hK
  set S := {y : Rd d | r ≤ ‖y‖} with hSdef
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hKm : Measurable K := measurable_rieszKernel j
  set SK : Rd d → ℝ := S.indicator K with hSK
  have hSKm : Measurable SK := hKm.indicator hS
  have hC0 : 0 ≤ C := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨y, hy⟩ : ∃ y : Rd d, y ≠ 0 := exists_ne 0
    have h := (hC y hy).1
    have : 0 < ‖y‖ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (norm_pos_iff.2 hy) _
    nlinarith [abs_nonneg (K y)]
  set B := C * r ^ (-(d : ℝ)) with hB
  have hSKb : ∀ z, ‖SK z‖ ≤ B := by
    intro z
    by_cases hz : z ∈ S
    · rw [hSK, indicator_of_mem hz]
      have hz' : r ≤ ‖z‖ := hz
      have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hr hz')
      rw [Real.norm_eq_abs]
      refine (hC z hz0).1.trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr hz' (neg_nonpos.2 (Nat.cast_nonneg d))) hC0
    · rw [hSK, indicator_of_notMem hz, norm_zero]; positivity
  have hSKodd : ∀ z, SK (-z) = -SK z := by
    intro z
    have hmem : (-z ∈ S) ↔ (z ∈ S) := by simp only [hSdef, mem_ofPred_eq, norm_neg]
    by_cases hz : z ∈ S
    · rw [hSK, indicator_of_mem hz, indicator_of_mem (hmem.2 hz)]; exact rieszKernel_neg j z
    · rw [hSK, indicator_of_notMem hz, indicator_of_notMem (fun h => hz (hmem.1 h)), neg_zero]
  -- product integrability
  have hprod : ∀ {u v : Rd d → ℝ}, Integrable u → Integrable v →
      Integrable (fun p : Rd d × Rd d => v p.1 * (SK p.2 * u (p.1 - p.2)))
        (volume.prod volume) := by
    intro u v hu hv
    have h1 : Integrable (fun p : Rd d × Rd d => v p.1 * u (0 - p.2)) (volume.prod volume) :=
      hv.mul_prod (hu.comp_sub_left 0)
    have h2 : Integrable (fun p : Rd d × Rd d => v p.1 * u (p.1 - p.2)) (volume.prod volume) := by
      have := (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable h1
      refine this.congr (ae_of_all _ fun p => ?_)
      simp only [Function.comp_apply, zero_sub, neg_sub]
    refine Integrable.mono' (h2.norm.const_mul B) ?_ (ae_of_all _ fun p => ?_)
    · exact (hv.aestronglyMeasurable.comp_fst).mul
        ((hSKm.comp measurable_snd).aestronglyMeasurable.mul
          (hu.aestronglyMeasurable.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_sub volume volume)))
    · rw [norm_mul, norm_mul, norm_mul]
      calc ‖v p.1‖ * (‖SK p.2‖ * ‖u (p.1 - p.2)‖) ≤ ‖v p.1‖ * (B * ‖u (p.1 - p.2)‖) := by
            gcongr; exact hSKb _
        _ = B * (‖v p.1‖ * ‖u (p.1 - p.2)‖) := by ring
  have hT : ∀ (u : Rd d → ℝ) x, ∫ z in S, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * u (x - z) =
      ∫ z, SK z * u (x - z) := by
    intro u x
    rw [← integral_indicator hS]
    congr 1 with z
    simp only [hSK, indicator_mul_left]; rfl
  have hI : ∀ {u v : Rd d → ℝ}, Integrable u → Integrable v →
      ∫ x, (∫ z, SK z * u (x - z)) * v x = ∫ z, SK z * ∫ x, v x * u (x - z) := by
    intro u v hu hv
    calc ∫ x, (∫ z, SK z * u (x - z)) * v x = ∫ x, ∫ z, v x * (SK z * u (x - z)) := by
          congr 1 with x; rw [mul_comm, ← integral_const_mul]
      _ = ∫ z, ∫ x, v x * (SK z * u (x - z)) := integral_integral_swap (hprod hu hv)
      _ = ∫ z, SK z * ∫ x, v x * u (x - z) := by
          congr 1 with z; rw [← integral_const_mul]; congr 1 with x; ring
  have htr : ∀ z, ∫ x, g x * f (x - z) = ∫ x, f x * g (x - -z) := by
    intro z
    rw [← integral_add_right_eq_self (fun x => g x * f (x - z)) z]
    congr 1 with x
    simp only [add_sub_cancel_right, sub_neg_eq_add]; ring
  simp only [hT f, hT g]
  rw [hI hf hg, show (∫ x, f x * ∫ z, SK z * g (x - z)) = ∫ x, (∫ z, SK z * g (x - z)) * f x by
    congr 1 with x; ring, hI hg hf]
  simp only [htr]
  rw [← integral_neg_eq_self (fun z => SK z * ∫ x, f x * g (x - -z)) volume, ← integral_neg]
  congr 1 with z
  rw [hSKodd, neg_neg]; ring


/-- **Subgoal** (Theorem 2.6, T2.9b, our own argument; the paper cites [Ste70]): for
`g ∈ L¹ ∩ L²`, `r > 0` and `p ≥ 2`, the truncation `T_r g` lies in `L^p`: it is in `L²` (T2.6f)
and bounded by `c_d C r^{-d} ‖g‖₁` (T2.1). -/
theorem memLp_rieszTruncation_of_two_le {d : ℕ} (hd : 0 < d) (j : Fin d) {r : ℝ} (hr : 0 < r)
    {g : Rd d → ℝ} (hg1 : MemLp g 1 volume) (hg2 : MemLp g 2 volume) {p : ℝ} (hp : 2 ≤ p) :
    MemLp (fun x => Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
      ∫ z in {z : Rd d | r ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z))
      (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC⟩ := rieszKernel_bounds hd j
  obtain ⟨A, hA0, hA⟩ := exists_eLpNorm_two_rieszTruncation_le_memLp hd j
  set c : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  set S := {z : Rd d | r ≤ ‖z‖} with hSdef
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hgi : Integrable g := memLp_one_iff_integrable.1 hg1
  have hC0 : 0 ≤ C := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨y, hy⟩ : ∃ y : Rd d, y ≠ 0 := exists_ne 0
    have h := (hC y hy).1
    have : 0 < ‖y‖ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (norm_pos_iff.2 hy) _
    nlinarith [abs_nonneg (Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1))]
  set B := C * r ^ (-(d : ℝ)) with hB
  have hKb : ∀ z ∈ S, ‖Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1)‖ ≤ B := by
    intro z hz
    have hz' : r ≤ ‖z‖ := hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hr hz')
    rw [Real.norm_eq_abs]
    refine (hC z hz0).1.trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr hz' (neg_nonpos.2 (Nat.cast_nonneg d))) hC0
  set T := fun x => c * ∫ z in S, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z) with hTdef
  have hTb : ∀ x, |T x| ≤ |c| * (B * ∫ z, ‖g z‖) := by
    intro x
    simp only [hTdef, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    have hi : Integrable (fun z => B * ‖g (x - z)‖) := (hgi.comp_sub_left x).norm.const_mul B
    calc ‖∫ z in S, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z)‖
        ≤ ∫ z in S, B * ‖g (x - z)‖ := by
          refine norm_integral_le_of_norm_le hi.integrableOn ?_
          refine (ae_restrict_mem hS).mono fun z hz => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hKb z hz) (norm_nonneg _)
      _ ≤ ∫ z, B * ‖g (x - z)‖ :=
          setIntegral_le_integral hi (ae_of_all _ fun z => by positivity)
      _ = B * ∫ z, ‖g z‖ := by
          rw [integral_const_mul, integral_sub_left_eq_self (fun z => ‖g z‖) volume x]
  have hTm : AEStronglyMeasurable T volume :=
    aestronglyMeasurable_rieszTruncation j r hg2.aestronglyMeasurable
  have h2 : MemLp T 2 volume :=
    (hA r hr g hg2).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg2.eLpNorm_lt_top)
  have hq : (2 : ℝ≥0∞) ∈ Ioc 0 (ENNReal.ofReal p) :=
    ⟨by norm_num, by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp⟩
  set M := |c| * (B * ∫ z, ‖g z‖)
  have h := trunc_Lp_Lq_higher hq h2 (t := ENNReal.ofReal M) ENNReal.ofReal_ne_top
  convert h using 1
  funext x
  simp only [trnc, trunc, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal (hTb x), ite_true]


/-- **Subgoal** (Theorem 2.6, T2.9c, our own argument; the paper cites [Ste70]): `L^p` bound
of the truncations for `p > 2`, uniformly in `r > 0`, on `g ∈ L¹ ∩ L²`: duality (T2.8c2, T2.8c3)
with adjointness (T2.9a), a priori membership (T2.9b) and the `p' < 2` bound (T2.7d). -/
theorem eLpNorm_rieszTruncation_le_of_two_lt {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ r : ℝ, 0 < r → ∀ g : Rd d → ℝ, MemLp g 1 volume → MemLp g 2 volume →
      eLpNorm (fun x => Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
          ∫ z in {z : Rd d | r ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z))
          (ENNReal.ofReal p) volume ≤
        C * eLpNorm g (ENNReal.ofReal p) volume := by
  have hp1 : 1 < p := by linarith
  have hq1 : 1 < p / (p - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have hq2 : p / (p - 1) < 2 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  obtain ⟨C, hC⟩ := eLpNorm_rieszTruncation_le_of_lt_two hd j hq1 hq2
  refine ⟨C, fun r hr g hg1 hg2 => ?_⟩
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal (p / (p - 1))) :=
    ((Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl).ennrealOfReal
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / (p - 1))) :=
    ⟨ENNReal.one_le_ofReal.2 hq1.le⟩
  set c : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  have hTg := memLp_rieszTruncation_of_two_le hd j hr hg1 hg2 hp.le
  refine eLpNorm_le_of_dual hp1 hTg fun G hG => ?_
  refine enorm_integral_mul_le_of_schwartz ENNReal.ofReal_ne_top hTg (fun φ => ?_) G hG
  have hφi : Integrable (φ : Rd d → ℝ) := φ.integrable
  have hadj := integral_rieszTruncation_mul hd j hr (memLp_one_iff_integrable.1 hg1) hφi
  have e : ∫ x, c * (∫ z in {z : Rd d | r ≤ ‖z‖},
        Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z)) * φ x =
      -∫ x, g x * (c * ∫ z in {z : Rd d | r ≤ ‖z‖},
        Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * φ (x - z)) := by
    simp only [mul_assoc, integral_const_mul]
    rw [hadj]
    simp only [mul_left_comm (g _) c, integral_const_mul]
    ring
  rw [e, enorm_neg]
  have hTφm := aestronglyMeasurable_rieszTruncation j r
    (φ.continuous.aestronglyMeasurable (μ := volume))
  calc _ ≤ eLpNorm g (ENNReal.ofReal p) volume *
        eLpNorm (fun x => c * ∫ z in {z : Rd d | r ≤ ‖z‖},
          Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * φ (x - z)) (ENNReal.ofReal (p / (p - 1))) volume :=
        enorm_integral_mul_le hg2.aestronglyMeasurable hTφm
    _ ≤ eLpNorm g (ENNReal.ofReal p) volume *
          (C * eLpNorm (φ : Rd d → ℝ) (ENNReal.ofReal (p / (p - 1))) volume) :=
        mul_le_mul_of_nonneg_left (hC r hr φ (φ.memLp _)) bot_le
    _ = _ := by ring


/-- **Subgoal** (Theorem 2.6, T2.9d, our own argument; the paper cites [Ste70]): `L^p` bound of
the truncations for every `1 < p < ∞`, uniformly in `r > 0`, on `L¹ ∩ L² ∩ L^p`
(T2.7d, T2.6f, T2.9c). -/
theorem eLpNorm_rieszTruncation_le {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ r : ℝ, 0 < r → ∀ g : Rd d → ℝ, MemLp g 1 volume → MemLp g 2 volume →
      MemLp g (ENNReal.ofReal p) volume →
      eLpNorm (fun x => Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
          ∫ z in {z : Rd d | r ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z))
          (ENNReal.ofReal p) volume ≤
        C * eLpNorm g (ENNReal.ofReal p) volume := by
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · obtain ⟨C, hC⟩ := eLpNorm_rieszTruncation_le_of_lt_two hd j hp hp2
    exact ⟨C, fun r hr g _ _ hgp => hC r hr g hgp⟩
  · obtain ⟨A, hA0, hA⟩ := exists_eLpNorm_two_rieszTruncation_le_memLp hd j
    refine ⟨A.toNNReal, fun r hr g _ hg2 _ => ?_⟩
    rw [ENNReal.ofReal_ofNat, ENNReal.ofNNReal_toNNReal]
    exact hA r hr g hg2
  · obtain ⟨C, hC⟩ := eLpNorm_rieszTruncation_le_of_two_lt hd j hp2
    exact ⟨C, fun r hr g hg1 hg2 _ => hC r hr g hg1 hg2⟩


/-- **Subgoal** (Theorem 2.6, T2.9e, our own argument; the paper cites [Ste70]): the uncentred
Hardy-Littlewood maximal function is bounded on `L^p(ℝ^d)` for `1 < p` (vendored Carleson
`hasStrongType_maximalFunction`). -/
theorem eLpNorm_globalMaximalFunction_le {d : ℕ} {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ f : Rd d → ℝ, MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (globalMaximalFunction volume 1 f) (ENNReal.ofReal p) volume ≤
        C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp' : (1 : ℝ≥0) < p.toNNReal := by
    rw [← Real.toNNReal_one]; exact (Real.toNNReal_lt_toNNReal_iff (by linarith)).2 hp
  exact ⟨_, fun f hf => (hasStrongType_maximalFunction zero_lt_one hp' f hf).2⟩


/-- **Subgoal** (Theorem 2.6, T2.9f, our own argument; the paper cites [Ste70]): Cotlar's
inequality for the Riesz truncations of a real bounded finitely supported `g`, from the
vendored Carleson `cotlar_estimate` via T2.6j1. -/
theorem cotlar_rieszTruncation {d : ℕ} (hd : 0 < d) (j : Fin d) :
    ∃ C : ℝ≥0, ∀ r R : ℝ, 0 < r → r ≤ R → ∀ g : Rd d → ℝ, BoundedFiniteSupport g volume →
      ∀ x : Rd d,
        ‖Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
            ∫ z in {z : Rd d | R ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z)‖ₑ ≤
          4 * globalMaximalFunction volume 1 (fun y => Real.Gamma (((d : ℝ) + 1) / 2) /
            Real.pi ^ (((d : ℝ) + 1) / 2) *
            ∫ z in {z : Rd d | r ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (y - z)) x +
          C * globalMaximalFunction volume 1 g x := by
  obtain ⟨a₀, ha₀⟩ := isTwoSidedKernel_riesz hd j
  obtain ⟨a₁, ha₁⟩ := hasBoundedStrongType_czOperator_riesz hd j
  set a := max (max a₀ a₁) (max 4 d) with hadef
  refine ⟨C10_1_5 a, fun r R hr hrR g hg x => ?_⟩
  set c := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  set K₂ : Rd d → Rd d → ℂ := fun x y =>
    ((c * (Rd.coord j (x - y) / ‖x - y‖ ^ ((d : ℝ) + 1)) : ℝ) : ℂ) with hK₂
  have hK := ha₀ a (by omega)
  have hT : ∀ r > 0, HasBoundedStrongType (czOperator K₂ r) 2 2 volume volume (C_Ts a) :=
    fun r hr => ha₁ a (by omega) r hr
  have hdA : (2 : ℝ≥0) ^ Module.finrank ℝ (Rd d) ≤ ((defaultA a : ℕ) : ℝ≥0) := by
    simp only [finrank_euclideanSpace_fin, defaultA, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  set G : Rd d → ℂ := fun y => (g y : ℂ) with hG
  have hGb : BoundedFiniteSupport G volume := by
    refine ⟨hg.memLp_top.ofReal, ?_⟩
    have : Function.support G = Function.support g := by
      ext y; simp [hG]
    rw [this]; exact hg.measure_support_lt
  have hW := @cotlar_estimate (Rd d) a _ (InnerProductSpace.DoublingMeasure.mono hdA) r R K₂
    x hK (by omega) hT G hGb ⟨hr, hrR⟩
  have hR : 0 < R := hr.trans_le hrR
  have e1 : czOperator K₂ R G x = ((c * ∫ z in {z : Rd d | R ≤ ‖z‖},
      Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z) : ℝ) : ℂ) :=
    (czOperator_riesz_ofReal hd j (hg.memLp 2) hR x).2
  have e2 : czOperator K₂ r G = fun y => ((c * ∫ z in {z : Rd d | r ≤ ‖z‖},
      Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (y - z) : ℝ) : ℂ) :=
    funext fun y => (czOperator_riesz_ofReal hd j (hg.memLp 2) hr y).2
  have hen : ∀ t : ℝ, ‖(t : ℂ)‖ₑ = ‖t‖ₑ := fun t => by
    simp only [enorm, Complex.nnnorm_real]
  have e3 : ∀ u : Rd d → ℝ, globalMaximalFunction volume 1 (fun y => (u y : ℂ)) x =
      globalMaximalFunction volume 1 u x := by
    intro u; simp only [globalMaximalFunction, maximalFunction, hen]
  rw [e1, e2, e3, hen, show G = fun y => (g y : ℂ) from rfl, e3] at hW
  exact hW


/-- **Subgoal** (Theorem 2.6, T2.9g, our own argument; the paper cites [Ste70]): nontangential
Cotlar bound: for `r < R` and `x' ∈ B(x, R)`, `‖T_R g x'‖ₑ ≤ 4 M(T_r g) x + C M g x` (T2.9f plus
the vendored Carleson `estimate_x_shift`). -/
theorem cotlar_rieszTruncation_ball {d : ℕ} (hd : 0 < d) (j : Fin d) :
    ∃ C : ℝ≥0, ∀ r R : ℝ, 0 < r → r < R → ∀ g : Rd d → ℝ, BoundedFiniteSupport g volume →
      ∀ x x' : Rd d, x' ∈ Metric.ball x R →
        ‖Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
            ∫ z in {z : Rd d | R ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x' - z)‖ₑ ≤
          4 * globalMaximalFunction volume 1 (fun y => Real.Gamma (((d : ℝ) + 1) / 2) /
            Real.pi ^ (((d : ℝ) + 1) / 2) *
            ∫ z in {z : Rd d | r ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (y - z)) x +
          C * globalMaximalFunction volume 1 g x := by
  obtain ⟨C₀, hC₀⟩ := cotlar_rieszTruncation hd j
  obtain ⟨a₀, ha₀⟩ := isTwoSidedKernel_riesz hd j
  set a := max (max a₀ 4) d with hadef
  refine ⟨C₀ + C10_1_2 a, fun r R hr hrR g hg x x' hx' => ?_⟩
  set c := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  set K₂ : Rd d → Rd d → ℂ := fun x y =>
    ((c * (Rd.coord j (x - y) / ‖x - y‖ ^ ((d : ℝ) + 1)) : ℝ) : ℂ) with hK₂
  have hK := ha₀ a (by omega)
  have hdA : (2 : ℝ≥0) ^ Module.finrank ℝ (Rd d) ≤ ((defaultA a : ℕ) : ℝ≥0) := by
    simp only [finrank_euclideanSpace_fin, defaultA, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  set G : Rd d → ℂ := fun y => (g y : ℂ) with hG
  have hGb : BoundedFiniteSupport G volume := by
    refine ⟨hg.memLp_top.ofReal, ?_⟩
    have : Function.support G = Function.support g := by
      ext y; simp [hG]
    rw [this]; exact hg.measure_support_lt
  have hR : 0 < R := hr.trans hrR
  have hxx : dist x x' ≤ R := by rw [dist_comm]; exact (Metric.mem_ball.1 hx').le
  have hS := @estimate_x_shift (Rd d) a _ (InnerProductSpace.DoublingMeasure.mono hdA) R K₂
    x x' hK (by omega) G hGb hR hxx
  have hen : ∀ t : ℝ, ‖(t : ℂ)‖ₑ = ‖t‖ₑ := fun t => by
    simp only [enorm, Complex.nnnorm_real]
  have e3 : globalMaximalFunction volume 1 G x = globalMaximalFunction volume 1 g x := by
    simp only [globalMaximalFunction, maximalFunction, hG, hen]
  have e1 : ∀ y, czOperator K₂ R G y = ((c * ∫ z in {z : Rd d | R ≤ ‖z‖},
      Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (y - z) : ℝ) : ℂ) :=
    fun y => (czOperator_riesz_ofReal hd j (hg.memLp 2) hR y).2
  rw [e1, e1, e3, edist_eq_enorm_sub, ← Complex.ofReal_sub, hen] at hS
  have hC := hC₀ r R hr hrR.le g hg x
  calc _ ≤ ‖c * ∫ z in {z : Rd d | R ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z)‖ₑ +
        ‖(c * ∫ z in {z : Rd d | R ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z)) -
          c * ∫ z in {z : Rd d | R ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x' - z)‖ₑ := by
        have key : ∀ u v : ℝ, ‖v‖ₑ ≤ ‖u‖ₑ + ‖u - v‖ₑ := fun u v => by
          simpa using enorm_sub_le (a := u) (b := u - v)
        exact key _ _
    _ ≤ _ := by
        rw [ENNReal.coe_add, add_mul, ← add_assoc]
        exact add_le_add hC hS


/-- **Subgoal** (Theorem 2.6, T2.9h, our own argument; the paper cites [Ste70]): the nontangential
supremum `x ↦ ⨆_{R > r, x' ∈ B(x, R)} ‖φ R x'‖ₑ` is lower semicontinuous, hence measurable (as in
the vendored Carleson `lowerSemicontinuous_simpleNontangentialOperator`). -/
theorem measurable_nontangentialSup {d : ℕ} (φ : ℝ → Rd d → ℝ) (r : ℝ) :
    Measurable fun x : Rd d =>
      ⨆ (R : ℝ) (_ : r < R) (x' : Rd d) (_ : x' ∈ Metric.ball x R), ‖φ R x'‖ₑ := by
  refine LowerSemicontinuous.measurable ?_
  simp_rw [lowerSemicontinuous_iff_isOpen_preimage, preimage, mem_Ioi, lt_iSup_iff,
    ← iUnion_ofPred, Metric.mem_ball_comm, exists_prop]
  intro y
  apply isOpen_iUnion; intro R
  apply isOpen_iUnion; intro hR
  apply isOpen_iUnion; intro x'
  by_cases hx' : y < ‖φ R x'‖ₑ
  · simp_rw [hx', and_true, ofPred_mem_eq, Metric.isOpen_ball]
  · simp [hx']


/-- **Subgoal** (Theorem 2.6, T2.9i, our own argument; the paper cites [Ste70]): the nontangential
maximal truncation `⨆_{R > r, x' ∈ B(x, R)} ‖T_R g x'‖ₑ` is bounded on `L^p`, uniformly in `r > 0`,
for real bounded finitely supported `g` (T2.9g pointwise, T2.9e, T2.9d, T2.9h). -/
theorem eLpNorm_nontangentialSup_le {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ r : ℝ, 0 < r → ∀ g : Rd d → ℝ, BoundedFiniteSupport g volume →
      eLpNorm (fun x : Rd d => ⨆ (R : ℝ) (_ : r < R) (x' : Rd d) (_ : x' ∈ Metric.ball x R),
          ‖Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
            ∫ z in {z : Rd d | R ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x' - z)‖ₑ)
          (ENNReal.ofReal p) volume ≤ C * eLpNorm g (ENNReal.ofReal p) volume := by
  obtain ⟨C1, hC1⟩ := cotlar_rieszTruncation_ball hd j
  obtain ⟨CM, hCM⟩ := eLpNorm_globalMaximalFunction_le (d := d) hp
  obtain ⟨CT, hCT⟩ := eLpNorm_rieszTruncation_le hd j hp
  refine ⟨4 * CM * CT + C1 * CM, fun r hr g hg => ?_⟩
  set c := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  set T : Rd d → ℝ := fun y => c *
    ∫ z in {z : Rd d | r ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (y - z) with hT
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp.le
  have hgp := hg.memLp (ENNReal.ofReal p)
  have hTb := hCT r hr g (hg.memLp 1) (hg.memLp 2) hgp
  have hTp : MemLp T (ENNReal.ofReal p) volume :=
    hTb.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hgp.eLpNorm_lt_top)
  have hM1m : AEStronglyMeasurable (globalMaximalFunction volume 1 T) volume :=
    measurable_maximalFunction.aestronglyMeasurable
  have hM2m : AEStronglyMeasurable (globalMaximalFunction volume 1 g) volume :=
    measurable_maximalFunction.aestronglyMeasurable
  have hpt : ∀ x, (⨆ (R : ℝ) (_ : r < R) (x' : Rd d) (_ : x' ∈ Metric.ball x R),
      ‖c * ∫ z in {z : Rd d | R ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x' - z)‖ₑ) ≤
      4 * globalMaximalFunction volume 1 T x + C1 * globalMaximalFunction volume 1 g x := by
    intro x
    refine iSup_le fun R => iSup_le fun hR => iSup_le fun x' => iSup_le fun hx' => ?_
    exact hC1 r R hr hR g hg x x' hx'
  have hFm := measurable_nontangentialSup (fun R y => c *
    ∫ z in {z : Rd d | R ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (y - z)) r
  have h1 := eLpNorm_mono_enorm (p := ENNReal.ofReal p) (μ := volume) hFm.aestronglyMeasurable
    (g := fun x => 4 * globalMaximalFunction volume 1 T x +
      (C1 : ℝ≥0∞) * globalMaximalFunction volume 1 g x)
    (fun x => by simp only [enorm_eq_self]; exact hpt x)
  have h2 := eLpNorm_add_le (μ := volume) (f := fun x => 4 * globalMaximalFunction volume 1 T x)
    (g := fun x => (C1 : ℝ≥0∞) * globalMaximalFunction volume 1 g x) hp1
  rw [eLpNorm_const_mul_ennreal hM1m, eLpNorm_const_mul_ennreal hM2m] at h2
  refine h1.trans (h2.trans ?_)
  calc 4 * eLpNorm (globalMaximalFunction volume 1 T) (ENNReal.ofReal p) volume +
        (C1 : ℝ≥0∞) * eLpNorm (globalMaximalFunction volume 1 g) (ENNReal.ofReal p) volume
      ≤ 4 * (CM * (CT * eLpNorm g (ENNReal.ofReal p) volume)) +
        (C1 : ℝ≥0∞) * (CM * eLpNorm g (ENNReal.ofReal p) volume) := by
        gcongr
        · exact (hCM T hTp).trans (by gcongr)
        · exact hCM g hgp
    _ = _ := by push_cast; ring


/-- **Subgoal** (Theorem 2.6, T2.9j, our own argument; the paper cites [Ste70]): the truncated
kernel `K_j 1_{|y| ≥ r}` is in `L^q` for every `1 < q < ∞` (`|K_j(y)| ≤ C |y|^{-d}`, T2.1). -/
theorem memLp_rieszKernel_truncation {d : ℕ} (hd : 0 < d) (j : Fin d) {r : ℝ} (hr : 0 < r)
    {q : ℝ} (hq : 1 < q) :
    MemLp ({y : Rd d | r ≤ ‖y‖}.indicator fun y => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1))
      (ENNReal.ofReal q) volume := by
  obtain ⟨C, hC⟩ := rieszKernel_bounds hd j
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hC0 : 0 ≤ C := by
    obtain ⟨y, hy⟩ : ∃ y : Rd d, y ≠ 0 := exists_ne 0
    have h := (hC y hy).1
    have : 0 < ‖y‖ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (norm_pos_iff.2 hy) _
    nlinarith [abs_nonneg (Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1))]
  set g0 : Rd d → ℝ := fun y => (1 + ‖y‖) ^ (-(d : ℝ)) with hg0
  have hfin : (Module.finrank ℝ (Rd d) : ℝ) = d := by simp
  have hq0 : ENNReal.ofReal q ≠ 0 := by simp; linarith
  have hg0m : MemLp g0 (ENNReal.ofReal q) volume := by
    rw [← integrable_norm_rpow_iff (by fun_prop) hq0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith)]
    have hi := integrable_one_add_norm (E := Rd d) (μ := volume) (r := d * q)
      (by rw [hfin]; have : (0 : ℝ) < d := by exact_mod_cast hd
          nlinarith)
    refine hi.congr (Eventually.of_forall fun y => ?_)
    have hp : 0 < 1 + ‖y‖ := by positivity
    simp only [hg0]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp.le _), ← Real.rpow_mul hp.le]
    ring_nf
  set A : ℝ := C * (1 + 1 / r) ^ d with hA
  refine (hg0m.const_mul A).of_le
    ((measurable_rieszKernel j).indicator (measurableSet_le measurable_const measurable_norm)
      |>.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ {y : Rd d | r ≤ ‖y‖}
  · rw [indicator_of_mem hy]
    have hyr : r ≤ ‖y‖ := hy
    have hy0 : 0 < ‖y‖ := hr.trans_le hyr
    have hyne : y ≠ 0 := norm_pos_iff.1 hy0
    have hp : 0 < 1 + ‖y‖ := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ A),
      abs_of_nonneg (Real.rpow_nonneg hp.le _)]
    refine (hC y hyne).1.trans ?_
    have h1 : 1 + ‖y‖ ≤ (1 + 1 / r) * ‖y‖ := by
      have : 1 ≤ ‖y‖ / r := by rw [le_div_iff₀ hr]; linarith
      rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
      linarith
    rw [Real.rpow_neg hy0.le, Real.rpow_natCast, Real.rpow_neg hp.le, Real.rpow_natCast,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_inv_mul,
      div_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ hp.le h1 d
  · rw [indicator_of_notMem hy, norm_zero]
    positivity


/-- **Subgoal** (Theorem 2.6, T2.9k, our own argument; the paper cites [Ste70]): for `f ∈ L^p`,
`1 < p`, the truncated integral at every `x` converges absolutely and is bounded by
`‖K_j 1_{|y| ≥ r}‖_{p'} ‖f‖_p` (Hölder with T2.9j). -/
theorem integrableOn_rieszTruncation_memLp {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp : 1 < p)
    {r : ℝ} (hr : 0 < r)
    {f : Rd d → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume) (x : Rd d) :
    IntegrableOn (fun z => Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * f (x - z))
        {z : Rd d | r ≤ ‖z‖} volume ∧
      ‖∫ z in {z : Rd d | r ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * f (x - z)‖ₑ ≤
        eLpNorm ({y : Rd d | r ≤ ‖y‖}.indicator fun y => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1))
          (ENNReal.ofReal (p / (p - 1))) volume * eLpNorm f (ENNReal.ofReal p) volume := by
  have hq1 : 1 < p / (p - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have : ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) :=
    (((Real.holderConjugate_iff_eq_conjExponent hp).2 rfl).ennrealOfReal).symm
  set S : Set (Rd d) := {z : Rd d | r ≤ ‖z‖} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hK := memLp_rieszKernel_truncation hd j hr hq1
  have hmp : MeasurePreserving (fun y : Rd d => x - y) volume volume :=
    (volume : Measure (Rd d)).measurePreserving_sub_left x
  have hf' : MemLp (fun y => f (x - y)) (ENNReal.ofReal p) volume := hf.comp_measurePreserving hmp
  have hn : eLpNorm (fun y => f (x - y)) (ENNReal.ofReal p) volume =
      eLpNorm f (ENNReal.ofReal p) volume :=
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp
  have hI : Integrable (fun z => S.indicator (fun y => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1)) z *
      f (x - z)) := hK.integrable_mul hf'
  have he : (fun z => S.indicator (fun y => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1)) z * f (x - z)) =
      S.indicator (fun z => Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * f (x - z)) := by
    funext z; by_cases hz : z ∈ S <;> simp [hz]
  rw [he] at hI
  refine ⟨(integrable_indicator_iff hSm).1 hI, ?_⟩
  rw [← integral_indicator hSm, ← he, ← hn]
  exact enorm_integral_mul_le hK.aestronglyMeasurable hf'.aestronglyMeasurable


/-- **Subgoal** (Theorem 2.6, T2.9l, our own argument; the paper cites [Ste70]): Fatou for `eLpNorm`
of `ℝ≥0∞`-valued functions: `F ≤ liminf G_n` pointwise gives `‖F‖_p ≤ liminf ‖G_n‖_p`. -/
theorem eLpNorm_le_liminf_ennreal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {p : ℝ} (hp : 0 < p)
    {F : α → ℝ≥0∞} {G : ℕ → α → ℝ≥0∞} (hF : AEMeasurable F μ)
    (hG : ∀ n, AEMeasurable (G n) μ) (h : ∀ x, F x ≤ liminf (fun n => G n x) atTop) :
    eLpNorm F (ENNReal.ofReal p) μ ≤
      liminf (fun n => eLpNorm (G n) (ENNReal.ofReal p) μ) atTop := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top hF.aestronglyMeasurable]
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top
    (hG _).aestronglyMeasurable, enorm_eq_self, hpt]
  have hip : 0 < 1 / p := by positivity
  have hcomm : ∀ (q : ℝ) (hq : 0 < q) (u : ℕ → ℝ≥0∞),
      liminf u atTop ^ q = liminf (fun n => u n ^ q) atTop := by
    intro q hq u
    change ENNReal.orderIsoRpow q hq (liminf u atTop) =
      liminf (fun n => ENNReal.orderIsoRpow q hq (u n)) atTop
    refine OrderIso.liminf_apply (ENNReal.orderIsoRpow q hq) ?_ ?_ ?_ ?_ <;> isBoundedDefault
  rw [← hcomm _ hip]
  refine ENNReal.rpow_le_rpow ?_ hip.le
  calc ∫⁻ x, F x ^ p ∂μ ≤ ∫⁻ x, liminf (fun n => G n x ^ p) atTop ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [← hcomm _ hp]
        exact ENNReal.rpow_le_rpow (h x) hp.le
    _ ≤ _ := lintegral_liminf_le' fun n => (hG n).pow_const _


/-- **Subgoal** (Theorem 2.6, T2.9m, our own argument; the paper cites [Ste70]): the nontangential
maximal truncation is bounded on `L^p`, uniformly in `r > 0`, for every real `f ∈ L^p` (smooth
compactly supported approximants, T2.9i, Hölder T2.9k pointwise, Fatou T2.9l). -/
theorem eLpNorm_nontangentialSup_le_memLp {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ r : ℝ, 0 < r → ∀ f : Rd d → ℝ, MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (fun x : Rd d => ⨆ (R : ℝ) (_ : r < R) (x' : Rd d) (_ : x' ∈ Metric.ball x R),
          ‖Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
            ∫ z in {z : Rd d | R ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * f (x' - z)‖ₑ)
          (ENNReal.ofReal p) volume ≤ C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC⟩ := eLpNorm_nontangentialSup_le hd j hp
  refine ⟨C, fun r hr f hf => ?_⟩
  set c := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  set T : ℝ → (Rd d → ℝ) → Rd d → ℝ := fun R h y => c *
    ∫ z in {z : Rd d | R ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * h (y - z) with hT
  set N : (Rd d → ℝ) → Rd d → ℝ≥0∞ := fun h x =>
    ⨆ (R : ℝ) (_ : r < R) (x' : Rd d) (_ : x' ∈ Metric.ball x R), ‖T R h x'‖ₑ with hN
  change eLpNorm (N f) (ENNReal.ofReal p) volume ≤ C * eLpNorm f (ENNReal.ofReal p) volume
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp.le
  have hε : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose φ hφc hφs hφe using fun n : ℕ =>
    hf.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top hp1 (hε n)
  have hb : ∀ n, BoundedFiniteSupport (φ n) volume := fun n =>
    ⟨(hφs n).continuous.memLp_top_of_hasCompactSupport (hφc n) volume,
      measure_mono (subset_tsupport _) |>.trans_lt (hφc n).isCompact.measure_lt_top⟩
  have hφp : ∀ n, MemLp (φ n) (ENNReal.ofReal p) volume := fun n => (hb n).memLp _
  have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  -- pointwise convergence of each truncation
  have hconv : ∀ R, 0 < R → ∀ y, Tendsto (fun n => T R (φ n) y) atTop (𝓝 (T R f y)) := by
    intro R hR y
    rw [tendsto_iff_enorm_sub_tendsto_zero]
    set B := eLpNorm ({w : Rd d | R ≤ ‖w‖}.indicator fun w => Rd.coord j w / ‖w‖ ^ ((d : ℝ) + 1))
      (ENNReal.ofReal (p / (p - 1))) volume with hB
    have hq1 : 1 < p / (p - 1) := by
      rw [one_lt_div (by linarith)]; linarith
    have hBt : B ≠ ⊤ := (memLp_rieszKernel_truncation hd j hR hq1).eLpNorm_ne_top
    have hle : ∀ n, ‖T R (φ n) y - T R f y‖ₑ ≤
        ‖c‖ₑ * (B * ENNReal.ofReal (1 / ((n : ℝ) + 1))) := by
      intro n
      obtain ⟨hi1, -⟩ := integrableOn_rieszTruncation_memLp hd j hp hR (hφp n) y
      obtain ⟨hi2, -⟩ := integrableOn_rieszTruncation_memLp hd j hp hR hf y
      obtain ⟨-, hk⟩ := integrableOn_rieszTruncation_memLp hd j hp hR ((hφp n).sub hf) y
      simp only [hT]
      rw [← mul_sub, enorm_mul, ← integral_sub hi1 hi2]
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (hk.trans ?_)) bot_le
      · congr 2 with z
        simp only [Pi.sub_apply]; ring
      · refine mul_le_mul_of_nonneg_left ?_ bot_le
        rw [eLpNorm_sub_comm]; exact hφe n
    have h2 : Tendsto (fun n : ℕ => ‖c‖ₑ * (B * ENNReal.ofReal (1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (‖c‖ₑ * (B * 0))) :=
      ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul h0 (Or.inr hBt))
        (Or.inr enorm_ne_top)
    simp only [mul_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le) hle
  -- pointwise Fatou for the nontangential supremum
  have hpt : ∀ x, N f x ≤ liminf (fun n => N (φ n) x) atTop := by
    intro x
    refine iSup_le fun R => iSup_le fun hR => iSup_le fun x' => iSup_le fun hx' => ?_
    have hR0 : 0 < R := hr.trans hR
    have ht := (continuous_enorm.tendsto _).comp (hconv R hR0 x')
    rw [← ht.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    simp only [Function.comp, hN]
    exact le_iSup_of_le R (le_iSup_of_le hR (le_iSup_of_le x' (le_iSup_of_le hx' le_rfl)))
  have hNm : ∀ h : Rd d → ℝ, AEMeasurable (N h) volume := fun h =>
    (measurable_nontangentialSup (fun R y => T R h y) r).aemeasurable
  have hbound : ∀ n, eLpNorm (N (φ n)) (ENNReal.ofReal p) volume ≤
      C * (eLpNorm f (ENNReal.ofReal p) volume + ENNReal.ofReal (1 / ((n : ℝ) + 1))) := by
    intro n
    refine (hC r hr (φ n) (hb n)).trans (mul_le_mul_of_nonneg_left ?_ bot_le)
    calc eLpNorm (φ n) (ENNReal.ofReal p) volume =
          eLpNorm (f - (f - φ n)) (ENNReal.ofReal p) volume := by congr 1; abel
      _ ≤ eLpNorm f (ENNReal.ofReal p) volume + eLpNorm (f - φ n) (ENNReal.ofReal p) volume :=
          eLpNorm_sub_le hp1
      _ ≤ _ := add_le_add le_rfl (hφe n)
  have hlim : Tendsto (fun n : ℕ =>
      (C : ℝ≥0∞) * (eLpNorm f (ENNReal.ofReal p) volume + ENNReal.ofReal (1 / ((n : ℝ) + 1))))
      atTop (𝓝 (C * (eLpNorm f (ENNReal.ofReal p) volume + 0))) :=
    ENNReal.Tendsto.const_mul (tendsto_const_nhds.add h0) (Or.inr ENNReal.coe_ne_top)
  rw [add_zero] at hlim
  calc eLpNorm (N f) (ENNReal.ofReal p) volume ≤
        liminf (fun n => eLpNorm (N (φ n)) (ENNReal.ofReal p) volume) atTop :=
        eLpNorm_le_liminf_ennreal volume (by linarith) (hNm f) (fun n => hNm (φ n)) hpt
    _ ≤ liminf (fun n : ℕ => (C : ℝ≥0∞) *
          (eLpNorm f (ENNReal.ofReal p) volume + ENNReal.ofReal (1 / ((n : ℝ) + 1)))) atTop :=
        liminf_le_liminf (Eventually.of_forall hbound)
    _ = _ := hlim.liminf_eq


/-- **Subgoal** (Theorem 2.6, T2.9n, our own argument; the paper cites [Ste70]): weak-type bound
for the maximal truncation `T_* f = ⨆_{R > 0} ‖T_R f‖ₑ` of real `f ∈ L^p`: `|{T_* f > t}| ≤
(C ‖f‖_p / t)^p` (T2.9m with `r = 1/(n+1)`, continuity from below, Chebyshev). -/
theorem volume_maximalTruncation_gt_le {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ f : Rd d → ℝ, MemLp f (ENNReal.ofReal p) volume → ∀ t : ℝ≥0, t ≠ 0 →
      volume {x : Rd d | (t : ℝ≥0∞) < ⨆ (R : ℝ) (_ : 0 < R),
          ‖Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
            ∫ z in {z : Rd d | R ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * f (x - z)‖ₑ} ≤
        (t : ℝ≥0∞)⁻¹ ^ p * (C * eLpNorm f (ENNReal.ofReal p) volume) ^ p := by
  obtain ⟨C, hC⟩ := eLpNorm_nontangentialSup_le_memLp hd j hp
  refine ⟨C, fun f hf t ht => ?_⟩
  set c := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  set T : ℝ → Rd d → ℝ := fun R y => c *
    ∫ z in {z : Rd d | R ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * f (y - z) with hT
  set N : ℕ → Rd d → ℝ≥0∞ := fun n x =>
    ⨆ (R : ℝ) (_ : 1 / ((n : ℝ) + 1) < R) (x' : Rd d) (_ : x' ∈ Metric.ball x R),
      ‖T R x'‖ₑ with hN
  set A : ℕ → Set (Rd d) := fun n => {x | (t : ℝ≥0∞) ≤ N n x} with hA
  have hAm : Monotone A := by
    intro n m hnm x (hx : (t : ℝ≥0∞) ≤ N n x)
    show (t : ℝ≥0∞) ≤ N m x
    refine le_trans hx ?_
    refine iSup_le fun R => iSup_le fun hR => iSup_le fun x' => iSup_le fun hx' => ?_
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
    exact le_iSup_of_le R (le_iSup_of_le (h1.trans_lt hR) (le_iSup_of_le x'
      (le_iSup_of_le hx' le_rfl)))
  have hsub : {x : Rd d | (t : ℝ≥0∞) < ⨆ (R : ℝ) (_ : 0 < R), ‖T R x‖ₑ} ⊆ ⋃ n, A n := by
    intro x (hx : (t : ℝ≥0∞) < ⨆ (R : ℝ) (_ : 0 < R), ‖T R x‖ₑ)
    obtain ⟨R, hR⟩ := lt_iSup_iff.1 hx
    obtain ⟨hR0, hRt⟩ := lt_iSup_iff.1 hR
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hR0
    refine mem_iUnion.2 ⟨n, ?_⟩
    show (t : ℝ≥0∞) ≤ N n x
    exact hRt.le.trans (le_iSup_of_le R (le_iSup_of_le hn (le_iSup_of_le x
      (le_iSup_of_le (Metric.mem_ball_self (hR0)) le_rfl))))
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp; linarith
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  refine (measure_mono hsub).trans ?_
  rw [hAm.measure_iUnion]
  refine iSup_le fun n => ?_
  have hb := meas_ge_le_mul_pow_eLpNorm_enorm volume hp0 ENNReal.ofReal_ne_top (f := N n)
    (ε := (t : ℝ≥0∞)) (by simpa using ht) (fun h => absurd h ENNReal.coe_ne_top)
  simp only [enorm_eq_self, hpt] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
  exact ENNReal.rpow_le_rpow (hC (1 / ((n : ℝ) + 1)) (by positivity) f hf) (by linarith)


/-- **Subgoal** (Theorem 2.6, T2.9o, our own argument; the paper cites [Ste70]): a real function
that is uniformly within every `δ > 0` of some convergent function along a nontrivial filter
converges (Cauchy criterion; the Banach-principle step). -/
theorem exists_tendsto_of_approx {l : Filter ℝ} [l.NeBot] {g : ℝ → ℝ}
    (h : ∀ δ > 0, ∃ u : ℝ → ℝ, (∃ L, Tendsto u l (𝓝 L)) ∧ ∀ᶠ ε in l, |g ε - u ε| ≤ δ) :
    ∃ L, Tendsto g l (𝓝 L) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun e he => ?_⟩)
  obtain ⟨u, ⟨L, hL⟩, hgu⟩ := h (e / 5) (by positivity)
  have hb : ∀ᶠ s in l, dist (u s) L < e / 5 := hL (Metric.ball_mem_nhds L (by positivity))
  set S := {s | |g s - u s| ≤ e / 5 ∧ dist (u s) L < e / 5} with hS
  have hSl : S ∈ l := hgu.and hb
  refine ⟨g '' S, image_mem_map hSl, ?_⟩
  rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩ _ ⟨s', ⟨hs1', hs2'⟩, rfl⟩
  rw [Real.dist_eq] at hs2 hs2' ⊢
  obtain ⟨a1, a2⟩ := abs_le.1 hs1
  obtain ⟨b1, b2⟩ := abs_lt.1 hs2
  obtain ⟨c1, c2⟩ := abs_le.1 hs1'
  obtain ⟨d1, d2⟩ := abs_lt.1 hs2'
  exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩


/-- **Subgoal** (Theorem 2.6, T2.9p, our own argument; the paper cites [Ste70]): for real
`f ∈ L^p`, `1 < p`, the truncations `T_ε f(x)` converge as `ε → 0⁺` for a.e. `x` (Banach
principle: Schwartz density T4.2, convergence T2.2, weak bound T2.9n, Cauchy step T2.9o). -/
theorem ae_exists_tendsto_rieszTruncation {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp : 1 < p)
    {f : Rd d → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∀ᵐ x ∂volume, ∃ L : ℝ, Tendsto (fun ε => Real.Gamma (((d : ℝ) + 1) / 2) /
      Real.pi ^ (((d : ℝ) + 1) / 2) *
        ∫ z in {z : Rd d | ε ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * f (x - z))
      (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨C, hC⟩ := volume_maximalTruncation_gt_le hd j hp
  obtain ⟨φ, hφ⟩ := exists_schwartz_tendsto hp.le hf
  set c := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  set T : ℝ → (Rd d → ℝ) → Rd d → ℝ := fun R h y => c *
    ∫ z in {z : Rd d | R ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * h (y - z) with hT
  set Ts : (Rd d → ℝ) → Rd d → ℝ≥0∞ := fun h x => ⨆ (R : ℝ) (_ : 0 < R), ‖T R h x‖ₑ with hTs
  set B : ℕ → Set (Rd d) := fun k =>
    {x | ∀ n, ENNReal.ofReal (1 / ((k : ℝ) + 1)) < Ts (fun y => f y - φ n y) x} with hB
  have hφp : ∀ n, MemLp (φ n : Rd d → ℝ) (ENNReal.ofReal p) volume := fun n => (φ n).memLp _
  have hdiff : ∀ n : ℕ, MemLp (fun y => f y - φ n y) (ENNReal.ofReal p) volume :=
    fun n => hf.sub (hφp n)
  -- each `B k` is null
  have hBk : ∀ k, volume (B k) = 0 := by
    intro k
    set t : ℝ≥0 := (1 / ((k : ℝ) + 1)).toNNReal with ht
    have ht0 : t ≠ 0 := by
      rw [ht]; exact (Real.toNNReal_pos.2 (by positivity)).ne'
    have hle : ∀ n, volume (B k) ≤
        (t : ℝ≥0∞)⁻¹ ^ p * (C * eLpNorm (fun y => f y - φ n y) (ENNReal.ofReal p) volume) ^ p := by
      intro n
      refine (measure_mono fun x hx => ?_).trans (hC _ (hdiff n) t ht0)
      exact hx n
    have hlim : Tendsto (fun n : ℕ => (t : ℝ≥0∞)⁻¹ ^ p *
        (C * eLpNorm (fun y => f y - φ n y) (ENNReal.ofReal p) volume) ^ p) atTop
        (𝓝 ((t : ℝ≥0∞)⁻¹ ^ p * ((C : ℝ≥0∞) * 0) ^ p)) := by
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr (by
        exact (ENNReal.rpow_lt_top_of_nonneg (by linarith)
          (ENNReal.inv_ne_top.2 (by simpa using ht0))).ne))
      refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.coe_ne_top)
      refine hφ.congr fun n => ?_
      exact eLpNorm_sub_comm (φ n : Rd d → ℝ) f _ _
    rw [mul_zero, ENNReal.zero_rpow_of_pos (by linarith), mul_zero] at hlim
    exact le_antisymm (ge_of_tendsto' hlim hle) bot_le
  -- outside `⋃ k, B k` the truncations converge
  refine ae_iff.2 (measure_mono_null (fun x hx => ?_) (measure_iUnion_null hBk))
  simp only [mem_ofPred_eq] at hx
  by_contra hxB
  simp only [mem_iUnion, hB, mem_ofPred_eq, not_exists, not_forall, not_lt] at hxB
  apply hx
  refine exists_tendsto_of_approx fun δ hδ => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨n, hn⟩ := hxB k
  obtain ⟨L, hL⟩ := tendsto_rieszTruncation hd j (φ n) x
  refine ⟨fun ε => T ε (φ n) x, ⟨L, hL⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  obtain ⟨hi1, -⟩ := integrableOn_rieszTruncation_memLp hd j hp hε hf x
  obtain ⟨hi2, -⟩ := integrableOn_rieszTruncation_memLp hd j hp hε (hφp n) x
  have hlin : T ε (fun y => f y - φ n y) x = c *
      (∫ z in {z : Rd d | ε ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * f (x - z)) -
      T ε (φ n) x := by
    simp only [hT]
    rw [← mul_sub, ← integral_sub hi1 hi2]
    congr 2 with z; ring
  have h1 : ‖T ε (fun y => f y - φ n y) x‖ₑ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
    (le_iSup₂ (f := fun R (_ : 0 < R) => ‖T R (fun y => f y - φ n y) x‖ₑ) ε hε).trans hn
  rw [hlin, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity),
    Real.norm_eq_abs] at h1
  exact h1.trans hk.le


/-- **Subgoal** (Theorem 2.6, T2.9: `R_j` on all of `L^p`, `1 < p < ∞`: the principal value
exists a.e. (maximal truncated operator) and `‖R_j f‖_p ≤ C_p ‖f‖_p`). -/
theorem memLp_rieszTransform {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ f : Rd d → ℝ, MemLp f (ENNReal.ofReal p) →
      MemLp (rieszTransform d j f) (ENNReal.ofReal p) ∧
        eLpNorm (rieszTransform d j f) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC⟩ := eLpNorm_nontangentialSup_le_memLp hd j hp
  refine ⟨C, fun f hf => ?_⟩
  set c := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  set T : ℝ → Rd d → ℝ := fun R y => c *
    ∫ z in {z : Rd d | R ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * f (y - z) with hT
  have hpos : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity⟩
  have hae : ∀ᵐ x ∂volume, Tendsto (fun n : ℕ => T (1 / ((n : ℝ) + 1)) x) atTop
      (𝓝 (rieszTransform d j f x)) := by
    filter_upwards [ae_exists_tendsto_rieszTruncation hd j hp hf] with x ⟨L, hL⟩
    have hR : rieszTransform d j f x = L := hL.limUnder_eq
    rw [hR]
    exact hL.comp hpos
  have hm : ∀ n : ℕ, AEStronglyMeasurable (T (1 / ((n : ℝ) + 1))) volume := fun n =>
    aestronglyMeasurable_rieszTruncation j _ hf.aestronglyMeasurable
  have hRm : AEStronglyMeasurable (rieszTransform d j f) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hm hae
  have hb : ∀ n : ℕ, eLpNorm (T (1 / ((n : ℝ) + 1))) (ENNReal.ofReal p) volume ≤
      C * eLpNorm f (ENNReal.ofReal p) volume := by
    intro n
    have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) / 2 := by positivity
    refine le_trans ?_ (hC _ hr f hf)
    refine eLpNorm_mono_enorm (hm n) fun x => ?_
    rw [enorm_eq_self]
    have hlt : 1 / ((n : ℝ) + 1) / 2 < 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    exact le_iSup_of_le (1 / ((n : ℝ) + 1)) (le_iSup_of_le hlt (le_iSup_of_le x
      (le_iSup_of_le (Metric.mem_ball_self (by positivity)) le_rfl)))
  have hle : eLpNorm (rieszTransform d j f) (ENNReal.ofReal p) volume ≤
      C * eLpNorm f (ENNReal.ofReal p) volume := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hm _ hRm hae).trans ?_
    refine (liminf_le_liminf (Eventually.of_forall hb)).trans ?_
    rw [liminf_const]
  exact ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top), hle⟩

/-- **Subgoal** (Theorem 2.6, T2.10: `R_j` is linear on `L^p`). -/
theorem rieszTransform_add {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp : 1 < p)
    {f g : Rd d → ℝ} (hf : MemLp f (ENNReal.ofReal p)) (hg : MemLp g (ENNReal.ofReal p)) :
    rieszTransform d j (f + g) =ᵐ[volume] rieszTransform d j f + rieszTransform d j g := by
  filter_upwards [ae_exists_tendsto_rieszTruncation hd j hp hf,
    ae_exists_tendsto_rieszTruncation hd j hp hg] with x ⟨Lf, hLf⟩ ⟨Lg, hLg⟩
  have hsum := hLf.add hLg
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
        ∫ z in {z : Rd d | ε ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * f (x - z)) +
      (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
        ∫ z in {z : Rd d | ε ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z)) =
      Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
        ∫ z in {z : Rd d | ε ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * (f + g) (x - z) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    obtain ⟨hi1, -⟩ := integrableOn_rieszTruncation_memLp hd j hp hε hf x
    obtain ⟨hi2, -⟩ := integrableOn_rieszTruncation_memLp hd j hp hε hg x
    rw [← mul_add, ← integral_add hi1 hi2]
    congr 2 with z
    simp only [Pi.add_apply]; ring
  have h := hsum.congr' hev
  simp only [Pi.add_apply]
  unfold rieszTransform
  rw [h.limUnder_eq, hLf.limUnder_eq, hLg.limUnder_eq]

/-! ### T3. Stein's lemma: the multiplier `2π|ξ|(1 + 4π²|ξ|²)^{-1/2}` -/

/-- **Subgoal** (Theorem 2.6, T3.1: `A_m ≥ 0`). -/
theorem steinCoeff_nonneg (m : ℕ) : 0 ≤ steinCoeff m := by
  unfold steinCoeff
  split_ifs with h
  · exact le_rfl
  · have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    exact div_nonneg (by positivity) (mul_nonneg (mul_nonneg (by linarith) (by positivity))
      (by positivity))

/-- **Subgoal** (Theorem 2.6, T3.3a: `(m+1) binom(r, m+1) = binom(r, m) (r - m)`). -/
theorem ring_choose_mul_succ (r : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * Ring.choose r (m + 1) = Ring.choose r m * (r - m) := by
  have := Ring.choose_smul_choose r (Nat.le_succ m)
  rw [Nat.choose_succ_self_right, show m.succ - m = 1 by omega, Ring.choose_one_right,
    nsmul_eq_mul] at this
  push_cast at this
  exact this

/-- **Subgoal** (Theorem 2.6, T3.3b: `binom(1/2, m) (-1)^m = δ_{m0} - A_m`). -/
theorem choose_half_mul_neg_one_pow (m : ℕ) :
    Ring.choose (1 / 2 : ℝ) m * (-1) ^ m = (if m = 0 then 1 else 0) - steinCoeff m := by
  induction m with
  | zero => simp [steinCoeff]
  | succ m ih =>
    have hq := ring_choose_mul_succ (1 / 2 : ℝ) m
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hc : Ring.choose (1 / 2 : ℝ) (m + 1) =
        Ring.choose (1 / 2 : ℝ) m * (1 / 2 - m) / (m + 1) := by
      rw [← hq]; field_simp
    rw [hc]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [steinCoeff]; norm_num
    · simp only [Nat.pos_iff_ne_zero.1 hm, ↓reduceIte] at ih
      simp only [Nat.succ_ne_zero m, ↓reduceIte]
      have h1 : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
      have ih' : Ring.choose (1 / 2 : ℝ) m = -steinCoeff m * (-1) ^ m := by
        calc Ring.choose (1 / 2 : ℝ) m = Ring.choose (1 / 2 : ℝ) m * (-1) ^ m * (-1) ^ m := by
              rw [mul_assoc, h1, mul_one]
          _ = _ := by rw [ih]; ring
      rw [ih']
      have e : -steinCoeff m * (-1) ^ m * (1 / 2 - m) / (m + 1) * (-1) ^ (m + 1) =
          steinCoeff m * ((-1) ^ m * (-1) ^ m) * ((1 / 2 - m) / (m + 1)) := by ring
      rw [e, h1, mul_one]
      have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.1 hm
      simp only [steinCoeff, hm0, Nat.succ_ne_zero m, ↓reduceIte]
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ m]
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h2 : (2 * (m : ℝ) - 1) ≠ 0 := by linarith
      have h3 : (2 * (m : ℝ) + 1) ≠ 0 := by linarith
      have h4 : (1 + (m : ℝ) * 2) ≠ 0 := by linarith
      push_cast
      field_simp
      ring_nf
      field_simp
      ring

/-- **Subgoal** (Theorem 2.6, T3.3c: for `0 ≤ t < 1`, `∑_m A_m t^m = 1 - √(1 - t)`, from the
complex binomial series (T3.3b)). -/
theorem hasSum_steinCoeff_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun m => steinCoeff m * t ^ m) (1 - Real.sqrt (1 - t)) := by
  set y : ℂ := ((-t : ℝ) : ℂ)
  have hy : y ∈ Metric.eball (0 : ℂ) 1 := by
    have : ‖y‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0]; exact ht1
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact ENNReal.ofReal_lt_one.2 this
  have hb := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℂ))).hasSum hy
  have key : ∀ n, (binomialSeries ℂ (1 / 2 : ℂ) n fun _ => y) =
      ((((if n = 0 then 1 else 0) - steinCoeff n) * t ^ n : ℝ) : ℂ) := fun n => by
    rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, ← choose_half_mul_neg_one_pow]
    have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, ← Complex.ofReal_choose, smul_eq_mul]
    simp only [y]
    push_cast
    rw [neg_pow (t : ℂ) n]; ring
  have hv : (1 + (0 + y)) ^ (1 / 2 : ℂ) = ((Real.sqrt (1 - t) : ℝ) : ℂ) := by
    simp only [zero_add, y]
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by linarith)]
    push_cast; ring_nf
  simp_rw [key] at hb
  rw [hv, Complex.hasSum_ofReal] at hb
  have h1 : HasSum (fun m : ℕ => (if m = 0 then (1 : ℝ) else 0) * t ^ m) 1 := by
    have := hasSum_ite_eq (0 : ℕ) (1 : ℝ)
    convert this using 1
    funext m; split_ifs with h <;> simp [h]
  convert h1.sub hb using 1
  funext m; ring

/-- **Subgoal** (Theorem 2.6, T3.3: binomial series `√(1 - t) = 1 - ∑ A_m t^m` on `[0, 1]`). -/
theorem sqrt_one_sub_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (1 - t) = 1 - ∑' m, steinCoeff m * t ^ m := by
  rcases lt_or_eq_of_le ht.2 with ht1 | rfl
  · rw [(hasSum_steinCoeff_mul_pow ht.1 ht1).tsum_eq]; ring
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  -- partial sums at `1` are at most `1`
  have hbd : ∀ N, ∑ m ∈ Finset.range N, steinCoeff m ≤ 1 := fun N => by
    have hc : Tendsto (fun x : ℝ => ∑ m ∈ Finset.range N, steinCoeff m * x ^ m) (𝓝[<] 1)
        (𝓝 (∑ m ∈ Finset.range N, steinCoeff m * 1 ^ m)) :=
      ((by fun_prop : Continuous fun x : ℝ => ∑ m ∈ Finset.range N, steinCoeff m * x ^ m).tendsto
        1).mono_left nhdsWithin_le_nhds
    simp only [one_pow, mul_one] at hc
    refine le_of_tendsto hc (hev.mono fun x hx => ?_)
    refine (sum_le_hasSum _ (fun m _ => mul_nonneg (steinCoeff_nonneg m)
      (pow_nonneg hx.1.le m)) (hasSum_steinCoeff_mul_pow hx.1.le hx.2)).trans ?_
    linarith [Real.sqrt_nonneg (1 - x)]
  have hsum : Summable steinCoeff := summable_of_sum_range_le steinCoeff_nonneg hbd
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hsum.hasSum.tendsto_sum_nat
  have hlim : Tendsto (fun x : ℝ => ∑' m, steinCoeff m * x ^ m) (𝓝[<] 1) (𝓝 1) := by
    have hc : Tendsto (fun x : ℝ => 1 - Real.sqrt (1 - x)) (𝓝[<] 1) (𝓝 (1 - Real.sqrt (1 - 1))) :=
      ((continuous_const.sub (Real.continuous_sqrt.comp
        (continuous_const.sub continuous_id))).tendsto 1).mono_left nhdsWithin_le_nhds
    simp only [sub_self, Real.sqrt_zero, sub_zero] at hc
    refine hc.congr' (hev.mono fun x hx => ?_)
    exact (hasSum_steinCoeff_mul_pow hx.1.le hx.2).tsum_eq.symm
  have h1 : ∑' m, steinCoeff m = 1 := tendsto_nhds_unique habel hlim
  simp only [one_pow, mul_one, h1, sub_self, Real.sqrt_zero]

/-- **Subgoal** (Theorem 2.6, T3.2: `∑_m A_m = 1`). -/
theorem hasSum_steinCoeff : HasSum steinCoeff 1 := by
  have h := sqrt_one_sub_eq (t := 1) ⟨zero_le_one, le_rfl⟩
  simp only [sub_self, Real.sqrt_zero, one_pow, mul_one] at h
  have hs : Summable steinCoeff := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at h
    norm_num at h
  have h1 : ∑' m, steinCoeff m = 1 := by linarith
  exact h1 ▸ hs.hasSum

/-- **Subgoal** (Theorem 2.6, T3.4a: `g_{2m} ⋆ f ∈ L^p` with `‖g_{2m} ⋆ f‖_p ≤ ‖f‖_p` (Young, T1.2;
`g_0 ⋆ f = f`)). -/
theorem memLp_potential_two_mul {d : ℕ} (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Rd d → ℝ}
    (hf : MemLp f p) :
    MemLp (BesselSpace.potential d (2 * m) f) p ∧
      eLpNorm (BesselSpace.potential d (2 * m) f) p volume ≤ eLpNorm f p volume := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : BesselSpace.potential d (2 * ((0 : ℕ) : ℝ)) f = f := by
      simp [BesselSpace.potential]
    rw [h0]; exact ⟨hf, le_rfl⟩
  · have hα : 0 < 2 * (m : ℝ) := by positivity
    have hle := BesselSpace.eLpNorm_potential_le hα hp hf
    rw [eLpNorm_besselKernel hα, one_mul] at hle
    exact ⟨memLp_iff.2 (hle.trans_lt hf.eLpNorm_lt_top), hle⟩

/-- **Subgoal** (Theorem 2.6, T3.4b: `∑ A_m g_{2m} ⋆ f` converges a.e. and in `L^p` norm is
`≤ ∑ A_m ‖f‖_p = ‖f‖_p` (T3.1, T3.2, T3.4a, Fatou for `eLpNorm`)). -/
theorem memLp_tsum_stein {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Rd d → ℝ} (hf : MemLp f p) :
    MemLp (fun x => ∑' m : ℕ, steinCoeff m * BesselSpace.potential d (2 * m) f x) p ∧
      eLpNorm (fun x => ∑' m : ℕ, steinCoeff m * BesselSpace.potential d (2 * m) f x) p volume ≤
        eLpNorm f p volume := by
  set h : ℕ → Rd d → ℝ := fun m x => steinCoeff m * BesselSpace.potential d (2 * m) f x
    with hh
  have hA : HasSum steinCoeff 1 := hasSum_steinCoeff
  have hmem : ∀ m, MemLp (h m) p := fun m => (memLp_potential_two_mul m hp hf).1.const_mul _
  have hnorm : ∀ m, eLpNorm (h m) p volume ≤
      ENNReal.ofReal (steinCoeff m) * eLpNorm f p volume := by
    intro m
    have : h m = steinCoeff m • BesselSpace.potential d (2 * m) f := by
      funext x; simp [h, smul_eq_mul]
    rw [this, eLpNorm_const_smul, Real.enorm_eq_ofReal (steinCoeff_nonneg m)]
    exact mul_le_mul_of_nonneg_left (memLp_potential_two_mul m hp hf).2 zero_le
  have hsumA : ∑' m, ENNReal.ofReal (steinCoeff m) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg steinCoeff_nonneg hA.summable, hA.tsum_eq,
      ENNReal.ofReal_one]
  have htsum : ∑' m, eLpNorm (h m) p volume ≤ eLpNorm f p volume := by
    calc ∑' m, eLpNorm (h m) p volume
        ≤ ∑' m, ENNReal.ofReal (steinCoeff m) * eLpNorm f p volume := ENNReal.tsum_le_tsum hnorm
      _ = eLpNorm f p volume := by rw [ENNReal.tsum_mul_right, hsumA, one_mul]
  have hsum_ae : ∀ᵐ x, Summable fun m => h m x := by
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top hp
      (htsum.trans_lt hf.eLpNorm_lt_top).ne] with x hx
    exact hx.of_norm
  set S : ℕ → Rd d → ℝ := fun N x => ∑ m ∈ Finset.range N, h m x with hS
  have hSm : ∀ N, AEStronglyMeasurable (S N) := fun N => by
    have : S N = ∑ m ∈ Finset.range N, h m := by funext x; simp [S]
    rw [this]; exact Finset.aestronglyMeasurable_sum _ fun m _ => (hmem m).aestronglyMeasurable
  have hlim : ∀ᵐ x, Tendsto (fun N => S N x) atTop (𝓝 (∑' m, h m x)) := by
    filter_upwards [hsum_ae] with x hx
    exact hx.hasSum.tendsto_sum_nat
  have hmeas : AEStronglyMeasurable (fun x => ∑' m, h m x) :=
    aestronglyMeasurable_of_tendsto_ae atTop hSm hlim
  have hSle : ∀ N, eLpNorm (S N) p volume ≤ eLpNorm f p volume := by
    intro N
    have : S N = ∑ m ∈ Finset.range N, h m := by funext x; simp [S]
    rw [this]
    refine (eLpNorm_sum_le hp).trans ?_
    exact (ENNReal.sum_le_tsum _).trans htsum
  have hle : eLpNorm (fun x => ∑' m, h m x) p volume ≤ eLpNorm f p volume := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hSm _ hmeas hlim).trans ?_
    exact liminf_le_of_frequently_le' (Frequently.of_forall hSle)
  exact ⟨memLp_iff.2 (hle.trans_lt hf.eLpNorm_lt_top), hle⟩

/-- **Subgoal** (Theorem 2.6, T3.4: `T` is bounded on `L^p`, `‖T f‖_p ≤ 2 ‖f‖_p` (Young, T1.2,
T3.1, T3.2)). -/
theorem eLpNorm_steinOperator_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Rd d → ℝ}
    (hf : MemLp f p) :
    MemLp (steinOperator d f) p ∧
      eLpNorm (steinOperator d f) p volume ≤ 2 * eLpNorm f p volume := by
  obtain ⟨hm, hle⟩ := memLp_tsum_stein hp hf
  have e : steinOperator d f =
      f - fun x => ∑' m : ℕ, steinCoeff m * BesselSpace.potential d (2 * m) f x := by
    funext x; rfl
  rw [e]
  refine ⟨hf.sub hm, ?_⟩
  refine (eLpNorm_sub_le hp).trans ?_
  rw [two_mul]; gcongr

/-- **Subgoal** (Theorem 2.6, T3.5a: `√(1 - (1 + 4π²|ξ|²)^{-1}) = 2π|ξ| (1 + 4π²|ξ|²)^{-1/2}`). -/
theorem sqrt_one_sub_inv_eq (ξ : ℝ) :
    Real.sqrt (1 - (1 + 4 * Real.pi ^ 2 * ξ ^ 2)⁻¹) =
      2 * Real.pi * |ξ| * (1 + 4 * Real.pi ^ 2 * ξ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have hpos : 0 < 1 + 4 * Real.pi ^ 2 * ξ ^ 2 := by positivity
  have e : 1 - (1 + 4 * Real.pi ^ 2 * ξ ^ 2)⁻¹ =
      (2 * Real.pi * |ξ|) ^ 2 * (1 + 4 * Real.pi ^ 2 * ξ ^ 2)⁻¹ := by
    rw [mul_pow, sq_abs]; field_simp; ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_inv,
    Real.sqrt_eq_rpow, Real.rpow_neg hpos.le]

/-- **Subgoal** (Theorem 2.6, T3.5: the Fourier multiplier of `T` on `L¹` (T1.5, T3.3 with
`t = (1 + 4π²|ξ|²)^{-1}`)). -/
theorem fourier_steinOperator {d : ℕ} {f : Rd d → ℝ} (hf : Integrable f) (ξ : Rd d) :
    ∫ x, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * (steinOperator d f x : ℂ) =
      ((2 * Real.pi * ‖ξ‖ * (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ x, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * (f x : ℂ) := by
  set e := fun x : Rd d => Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) with he_def
  have he : ∀ x, ‖e x‖ = 1 := fun x => by simp [e, Complex.norm_exp]
  have hec : Continuous e := by fun_prop
  have hf1 : MemLp f 1 := memLp_one_iff_integrable.2 hf
  set h : ℕ → Rd d → ℝ := fun m x => steinCoeff m * BesselSpace.potential d (2 * m) f x
    with hh
  set fh := ∫ x, e x * (f x : ℂ)
  set a := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2
  have ha : 0 ≤ a := by positivity
  set t := (1 + a)⁻¹
  have hint : ∀ {g : Rd d → ℝ}, Integrable g → Integrable fun x => e x * (g x : ℂ) :=
    fun hg => hg.ofReal.bdd_mul (c := 1) hec.aestronglyMeasurable
      (Eventually.of_forall fun x => (he x).le)
  have hpot : ∀ m : ℕ, Integrable (BesselSpace.potential d (2 * m) f) := fun m =>
    memLp_one_iff_integrable.1 (memLp_potential_two_mul m le_rfl hf1).1
  have hpotn : ∀ m : ℕ, ∫ x, ‖BesselSpace.potential d (2 * m) f x‖ ≤ ∫ x, ‖f x‖ := by
    intro m
    have h1 := integral_norm_eq_lintegral_enorm (hpot m).aestronglyMeasurable
    have h2 := integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable
    rw [h1, h2, ← eLpNorm_one_eq_lintegral_enorm, ← eLpNorm_one_eq_lintegral_enorm]
    exact ENNReal.toReal_mono hf1.eLpNorm_lt_top.ne (memLp_potential_two_mul m le_rfl hf1).2
    all_goals first | exact hf.aestronglyMeasurable | exact (hpot m).aestronglyMeasurable
  set F : ℕ → Rd d → ℂ := fun m x => e x * (h m x : ℂ) with hF
  have hFi : ∀ m, Integrable (F m) := fun m => hint ((hpot m).const_mul _)
  have hFs : Summable fun m => ∫ x, ‖F m x‖ := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun x => norm_nonneg _)
      (fun m => ?_) (hasSum_steinCoeff.summable.mul_right (∫ x, ‖f x‖))
    simp only [F, h, norm_mul, he, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (steinCoeff_nonneg m)]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hpotn m)
      (steinCoeff_nonneg m)
  have hterm : ∀ m, ∫ x, F m x = ((steinCoeff m * t ^ m : ℝ) : ℂ) * fh := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [F, h, steinCoeff]
    have hα : 0 < 2 * (m : ℝ) := by positivity
    have hfp := fourier_potential hα hf ξ
    simp only [F, h, Complex.ofReal_mul]
    simp_rw [← mul_assoc, mul_comm (e _) (steinCoeff m : ℂ), mul_assoc]
    rw [integral_const_mul, hfp]
    have : (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-(2 * (m : ℝ) / 2)) = t ^ m := by
      rw [show 2 * (m : ℝ) / 2 = m by ring, Real.rpow_neg (by positivity), Real.rpow_natCast,
        inv_pow]
    rw [this]
  have hTm := (memLp_tsum_stein le_rfl hf1).1
  have hsplit : ∀ x, e x * (steinOperator d f x : ℂ) =
      e x * (f x : ℂ) - ∑' m, F m x := by
    intro x
    rw [show steinOperator d f x = f x - ∑' m, h m x from rfl, Complex.ofReal_sub,
      Complex.ofReal_tsum, mul_sub, ← tsum_mul_left]
  rw [show (∫ x, e x * (steinOperator d f x : ℂ)) = ∫ x, (e x * (f x : ℂ) - ∑' m, F m x) from
    integral_congr_ae (Eventually.of_forall hsplit)]
  rw [integral_sub (hint hf) (by
      have := hint (memLp_one_iff_integrable.1 hTm)
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [F, h, Complex.ofReal_tsum, tsum_mul_left]),
    ← integral_tsum_of_summable_integral_norm hFi hFs]
  simp_rw [hterm]
  rw [tsum_mul_right, ← Complex.ofReal_tsum]
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  have hs := sqrt_one_sub_eq ht
  have hq := sqrt_one_sub_inv_eq ‖ξ‖
  rw [abs_norm] at hq
  rw [← hq, hs]; push_cast; ring

/-! ### T4. `𝓛^p_1 ⊂ W^{1,p}` -/

/-- **Subgoal** (Theorem 2.6, T4.1a, our own argument; the paper cites [Ste70]): T2.2d for a
continuous integrable `M`-Lipschitz `f` (not only Schwartz): the odd part
`K_j(y) (f(x - y) - f(x + y)) / 2` is integrable on `ℝ^d`. -/
theorem integrable_rieszOdd_of_lipschitz {d : ℕ} (hd : 0 < d) (j : Fin d) 
    {f : Rd d → ℝ} (hfc : Continuous f) (hfi : Integrable f) {M : ℝ} (hM0 : 0 ≤ M)
    (hfL : ∀ a b, ‖f a - f b‖ ≤ M * ‖a - b‖) (x : Rd d) :
    Integrable fun y : Rd d =>
      Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * ((f (x - y) - f (x + y)) / 2) := by
  obtain ⟨C, hC⟩ := rieszKernel_bounds hd j
  set K := fun y : Rd d => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1)
  have hK0 : K 0 = 0 := by simp [K, Rd.coord]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hC0 : 0 ≤ C := by
    obtain ⟨y, hy⟩ : ∃ y : Rd d, y ≠ 0 := exists_ne 0
    have h := (hC y hy).1
    have : 0 < ‖y‖ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (norm_pos_iff.2 hy) _
    nlinarith [abs_nonneg (K y)]
  have hmeas : AEStronglyMeasurable (fun y : Rd d => K y * ((f (x - y) - f (x + y)) / 2)) volume :=
    ((measurable_rieszKernel j).mul (((hfc.comp (continuous_const.sub continuous_id)).sub
      (hfc.comp (continuous_const.add continuous_id))).div_const 2).measurable)
      |>.aestronglyMeasurable
  have hfin : (Module.finrank ℝ (Rd d) : ℝ) = d := by simp
  have hball : IntegrableOn (fun y : Rd d => K y * ((f (x - y) - f (x + y)) / 2))
      (Metric.ball 0 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := C * M) (α := (d : ℝ) - 1) (by simp; omega)
      (by rw [hfin]; linarith) (Eventually.of_forall fun y => ?_) hmeas
    by_cases hy : y = 0
    · subst hy; simp only [hK0, zero_mul, norm_zero]; positivity
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hL : ‖f (x - y) - f (x + y)‖ ≤ M * (2 * ‖y‖) := by
      refine (hfL _ _).trans (le_of_eq ?_)
      rw [show x - y - (x + y) = (-2 : ℝ) • y by module, norm_smul]; norm_num
    rw [Real.norm_eq_abs] at hL
    rw [norm_mul, Real.norm_eq_abs (K y), Real.norm_eq_abs,
      abs_div (f (x - y) - f (x + y)) 2, abs_two]
    calc |K y| * (|f (x - y) - f (x + y)| / 2) ≤ (C * ‖y‖ ^ (-(d : ℝ))) * (M * ‖y‖) := by
          gcongr
          · exact (hC y hy).1
          · linarith
      _ = C * M * ‖y‖ ^ (-((d : ℝ) - 1)) := by
          rw [show -((d : ℝ) - 1) = -(d : ℝ) + 1 by ring, Real.rpow_add_one hy0.ne']; ring
  have hfar : IntegrableOn (fun y : Rd d => K y * ((f (x - y) - f (x + y)) / 2))
      (Metric.ball 0 1)ᶜ volume := by
    have hg : Integrable (fun y : Rd d => (f (x - y) - f (x + y)) / 2) volume :=
      ((hfi.comp_sub_left x).sub
        (hfi.comp_add_left x)).div_const 2
    refine (hg.restrict).bdd_mul (c := C)
      (measurable_rieszKernel j).aestronglyMeasurable.restrict ?_
    refine (ae_restrict_mem measurableSet_ball.compl).mono fun y hy => ?_
    have hy1 : 1 ≤ ‖y‖ := by simpa using hy
    have hy : y ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le one_pos hy1)
    rw [Real.norm_eq_abs]
    refine (hC y hy).1.trans ?_
    have : ‖y‖ ^ (-(d : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1 (by simp)
    nlinarith
  have := hball.union hfar
  rwa [union_compl_self, integrableOn_univ] at this


/-- **Subgoal** (Theorem 2.6, T4.1b, our own argument; the paper cites [Ste70]): T2.2e for
integrable `f`: the truncated integral equals the truncated integral of the odd part. -/
theorem setIntegral_rieszTruncation_eq_half_of_integrable {d : ℕ} (hd : 0 < d) (j : Fin d)
    {f : Rd d → ℝ} (hfi : Integrable f)
    (x : Rd d) {ε : ℝ} (hε : 0 < ε) :
    ∫ y in {y : Rd d | ε ≤ ‖y‖}, Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * f (x - y) =
      ∫ y in {y : Rd d | ε ≤ ‖y‖},
        Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * ((f (x - y) - f (x + y)) / 2) := by
  obtain ⟨C, hC⟩ := rieszKernel_bounds hd j
  set K := fun y : Rd d => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) with hK
  set S := {y : Rd d | ε ≤ ‖y‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hKb : ∀ᵐ y ∂(volume.restrict S), ‖K y‖ ≤ C * ε ^ (-(d : ℝ)) := by
    refine (ae_restrict_mem hS).mono fun y hy => ?_
    have hy' : ε ≤ ‖y‖ := hy
    have hy0 : y ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hε hy')
    rw [Real.norm_eq_abs]
    refine (hC y hy0).1.trans ?_
    have hC0 : 0 ≤ C := by
      have := (hC y hy0).1
      have : 0 < ‖y‖ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (norm_pos_iff.2 hy0) _
      nlinarith [abs_nonneg (K y)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hε hy' (neg_nonpos.2 (Nat.cast_nonneg d))) hC0
  have I1 : IntegrableOn (fun y => K y * f (x - y)) S :=
    (hfi.comp_sub_left x).restrict.bdd_mul
      (measurable_rieszKernel j).aestronglyMeasurable.restrict hKb
  have I2 : IntegrableOn (fun y => K y * f (x + y)) S :=
    (hfi.comp_add_left x).restrict.bdd_mul
      (measurable_rieszKernel j).aestronglyMeasurable.restrict hKb
  have hsym : ∫ y in S, K y * f (x + y) = -∫ y in S, K y * f (x - y) := by
    rw [← integral_indicator hS, ← integral_indicator hS, ← integral_neg,
      ← integral_neg_eq_self (fun y => S.indicator (fun y => K y * f (x + y)) y) volume]
    congr 1 with y
    have hmem : (-y ∈ S) ↔ (y ∈ S) := by simp only [S, mem_ofPred_eq, norm_neg]
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, indicator_of_mem (hmem.2 hy)]
      simp only [hK, rieszKernel_neg, ← sub_eq_add_neg]; ring
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (hmem.1 h)), neg_zero]
  have e : (fun y => K y * ((f (x - y) - f (x + y)) / 2)) =
      fun y => (K y * f (x - y) - K y * f (x + y)) / 2 := by funext y; ring
  rw [e, integral_div, integral_sub I1 I2, hsym]; ring


/-- **Subgoal** (Theorem 2.6, T4.1c, our own argument; the paper cites [Ste70]): T2.3a for a
continuous integrable `M`-Lipschitz `f`: `R_j f(x) = c_d ∫ K_j(y) (f(x - y) - f(x + y)) / 2 dy`
(T4.1a, T4.1b, dominated convergence). -/
theorem rieszTransform_eq_odd_of_lipschitz {d : ℕ} (hd : 0 < d) (j : Fin d)
    {f : Rd d → ℝ} (hfc : Continuous f) (hfi : Integrable f) {M : ℝ} (hM0 : 0 ≤ M)
    (hfL : ∀ a b, ‖f a - f b‖ ≤ M * ‖a - b‖)
    (x : Rd d) :
    rieszTransform d j f x = Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
      ∫ y, Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * ((f (x - y) - f (x + y)) / 2) := by
  set g := fun y : Rd d => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * ((f (x - y) - f (x + y)) / 2)
  have hg := integrable_rieszOdd_of_lipschitz hd j hfc hfi hM0 hfL x
  refine Tendsto.limUnder_eq (Tendsto.const_mul _ ?_)
  have hS : ∀ ε : ℝ, MeasurableSet {y : Rd d | ε ≤ ‖y‖} := fun ε =>
    measurableSet_le measurable_const measurable_norm
  have hlim : Tendsto (fun ε : ℝ => ∫ y, {y : Rd d | ε ≤ ‖y‖}.indicator g y) (𝓝[>] 0)
      (𝓝 (∫ y, g y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖g y‖)
      (Eventually.of_forall fun ε => hg.aestronglyMeasurable.indicator (hS ε))
      (Eventually.of_forall fun ε => Eventually.of_forall fun y => norm_indicator_le_norm_self _ _)
      hg.norm (Eventually.of_forall fun y => ?_)
    by_cases hy : y = 0
    · subst hy
      have h0 : g 0 = 0 := by simp [g, Rd.coord]
      have : ∀ ε : ℝ, {y : Rd d | ε ≤ ‖y‖}.indicator g 0 = 0 := fun ε => by
        by_cases h : (0 : Rd d) ∈ {y : Rd d | ε ≤ ‖y‖}
        · rw [indicator_of_mem h, h0]
        · rw [indicator_of_notMem h]
      simp only [this, h0]; exact tendsto_const_nhds
    · have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hy0] with ε hε
      rw [indicator_of_mem (show ε ≤ ‖y‖ from hε.2.le)]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [integral_indicator (hS ε), setIntegral_rieszTruncation_eq_half_of_integrable hd j hfi x hε]


/-- **Subgoal** (Theorem 2.6, T4.1d, our own argument; the paper cites [Ste70]): T2.5b for a
continuous integrable `f` with integrable `f̂`: `(f(x - y) - f(x + y)) / 2 =
∫ e^{2πi⟨ξ,x⟩} (-i sin(2π⟨y,ξ⟩)) f̂(ξ) dξ` (Fourier inversion). -/
theorem ofReal_odd_eq_integral_fourier_of_integrable {d : ℕ} {f : Rd d → ℝ}
    (hfc : Continuous f) (hfi : Integrable f)
    (hFi : Integrable (𝓕 (fun z => (f z : ℂ)))) (x y : Rd d) :
    ((((f (x - y) - f (x + y)) / 2 : ℝ)) : ℂ) =
      ∫ ξ, Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) *
        (-(Complex.I * (Real.sin (2 * Real.pi * ⟪y, ξ⟫) : ℂ))) * 𝓕 (fun z => (f z : ℂ)) ξ := by
  have hcc : Continuous fun z => (f z : ℂ) := by fun_prop
  have hinv := hcc.fourierInv_fourier_eq hfi.ofReal hFi
  have hpt : ∀ w : Rd d, (f w : ℂ) = ∫ ξ, Complex.exp ((2 * Real.pi * ⟪ξ, w⟫ : ℝ) * Complex.I) *
      𝓕 (fun z => (f z : ℂ)) ξ := by
    intro w
    have := congrFun hinv w
    rw [Real.fourierInv_eq'] at this
    rw [← this]
    simp only [smul_eq_mul]
  have hint : ∀ w : Rd d, Integrable fun ξ =>
      Complex.exp ((2 * Real.pi * ⟪ξ, w⟫ : ℝ) * Complex.I) * 𝓕 (fun z => (f z : ℂ)) ξ := by
    intro w
    refine hFi.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun ξ => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_ofNat]
  rw [hpt (x - y), hpt (x + y), ← integral_sub (hint _) (hint _), ← integral_div]
  congr 1 with ξ
  have e1 : ((2 * Real.pi * ⟪ξ, x - y⟫ : ℝ) : ℂ) =
      (2 * Real.pi * ⟪ξ, x⟫ : ℝ) - (2 * Real.pi * ⟪y, ξ⟫ : ℝ) := by
    rw [inner_sub_right, real_inner_comm y ξ]; push_cast; ring
  have e2 : ((2 * Real.pi * ⟪ξ, x + y⟫ : ℝ) : ℂ) =
      (2 * Real.pi * ⟪ξ, x⟫ : ℝ) + (2 * Real.pi * ⟪y, ξ⟫ : ℝ) := by
    rw [inner_add_right, real_inner_comm y ξ]; push_cast; ring
  rw [e1, e2, Complex.ofReal_sin, Complex.sin]
  generalize ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) = a
  generalize ((2 * Real.pi * ⟪y, ξ⟫ : ℝ) : ℂ) = b
  generalize 𝓕 (fun z => (f z : ℂ)) ξ = F
  rw [sub_mul, add_mul, Complex.exp_sub, Complex.exp_add, neg_mul, Complex.exp_neg]
  generalize Complex.exp (a * Complex.I) = A
  have hb : Complex.exp (b * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  generalize Complex.exp (b * Complex.I) = E at hb ⊢
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  field_simp
  linear_combination (A * F * (1 - E ^ 2)) * hI


/-- **Subgoal** (Theorem 2.6, T4.1e, our own argument; the paper cites [Ste70]): T2.5c for a
continuous integrable `f` with `f̂`, `|ξ| f̂` integrable and `f̂` continuous (T4.1d and
Fubini on the ball). -/
theorem integral_ball_rieszOdd_eq_fourier_of_integrable {d : ℕ} (hd : 0 < d) (j : Fin d)
    {f : Rd d → ℝ} (hfc : Continuous f) (hfi : Integrable f)
    (hF0 : Integrable (𝓕 (fun z => (f z : ℂ))))
    (hFc : Continuous (𝓕 (fun z => (f z : ℂ))))
    (hFi : Integrable fun ξ : Rd d => ‖ξ‖ ^ 1 * ‖𝓕 (fun z => (f z : ℂ)) ξ‖)
    (x : Rd d) (M : ℝ) :
    ((∫ y in Metric.ball (0 : Rd d) M,
        Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * ((f (x - y) - f (x + y)) / 2) : ℝ) : ℂ) =
      ∫ ξ, Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) *
        (-(Complex.I * ((∫ y in Metric.ball (0 : Rd d) M,
          Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * Real.sin (2 * Real.pi * ⟪y, ξ⟫) : ℝ) : ℂ))) *
        𝓕 (fun z => (f z : ℂ)) ξ := by
  set K : Rd d → ℝ := fun y => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) with hKdef
  set Fh : Rd d → ℂ := 𝓕 (fun z => (f z : ℂ)) with hFh
  obtain ⟨C, hC⟩ := rieszKernel_bounds hd j
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hC0 : 0 ≤ C := by
    obtain ⟨y, hy⟩ : ∃ y : Rd d, y ≠ 0 := exists_ne 0
    have h := (hC y hy).1
    have : 0 < ‖y‖ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (norm_pos_iff.2 hy) _
    nlinarith [abs_nonneg (Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1))]
  have hfin : (Module.finrank ℝ (Rd d) : ℝ) = d := by simp
  set k : Rd d → ℝ := fun y => C * (2 * Real.pi) * ‖y‖ ^ (-((d : ℝ) - 1)) with hkdef
  have hk : IntegrableOn k (Metric.ball (0 : Rd d) M) := by
    refine integrableOn_ball_of_norm_le_rpow (C := C * (2 * Real.pi)) (α := (d : ℝ) - 1)
      (by simp; omega) (by rw [hfin]; linarith) (Eventually.of_forall fun y => ?_)
      (by fun_prop)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hKs : ∀ y ξ : Rd d, |K y * Real.sin (2 * Real.pi * ⟪y, ξ⟫)| ≤ k y * ‖ξ‖ := by
    intro y ξ
    by_cases hy : y = 0
    · subst hy; simp [hKdef, Rd.coord, hkdef]
      positivity
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    rw [abs_mul]
    have hs : |Real.sin (2 * Real.pi * ⟪y, ξ⟫)| ≤ 2 * Real.pi * ‖ξ‖ * ‖y‖ := by
      refine Real.abs_sin_le_abs.trans ?_
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
      have := abs_real_inner_le_norm y ξ
      nlinarith [Real.two_pi_pos]
    calc |K y| * |Real.sin (2 * Real.pi * ⟪y, ξ⟫)|
        ≤ (C * ‖y‖ ^ (-(d : ℝ))) * (2 * Real.pi * ‖ξ‖ * ‖y‖) :=
          mul_le_mul (hC y hy).1 hs (abs_nonneg _) (by positivity)
      _ = k y * ‖ξ‖ := by
          simp only [hkdef]
          rw [show -((d : ℝ) - 1) = -(d : ℝ) + 1 by ring, Real.rpow_add hy0, Real.rpow_one]; ring
  set G : Rd d → Rd d → ℂ := fun y ξ => Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) *
    (-Complex.I) * Fh ξ * ((K y * Real.sin (2 * Real.pi * ⟪y, ξ⟫) : ℝ) : ℂ) with hGdef
  have hGi : Integrable (Function.uncurry G)
      ((volume.restrict (Metric.ball (0 : Rd d) M)).prod volume) := by
    refine Integrable.mono' (hk.mul_prod hFi) ?_ (Eventually.of_forall fun p => ?_)
    · refine (Measurable.aestronglyMeasurable ?_)
      have hKm : Measurable K := measurable_rieszKernel j
      simp only [hGdef]
      refine Measurable.mul (by fun_prop) (Complex.measurable_ofReal.comp ?_)
      exact (hKm.comp measurable_fst).mul (by fun_prop)
    · obtain ⟨y, ξ⟩ := p
      simp only [Function.uncurry, hGdef, norm_mul, norm_neg, Complex.norm_I,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, pow_one]
      calc 1 * 1 * ‖Fh ξ‖ * (|K y| * |Real.sin (2 * Real.pi * ⟪y, ξ⟫)|)
          ≤ 1 * 1 * ‖Fh ξ‖ * (k y * ‖ξ‖) := 
            mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact hKs y ξ) (by positivity)
        _ = k y * (‖ξ‖ * ‖Fh ξ‖) := by ring
  have hpt : ∀ y : Rd d, ((K y * ((f (x - y) - f (x + y)) / 2) : ℝ) : ℂ) = ∫ ξ, G y ξ := by
    intro y
    rw [Complex.ofReal_mul, ofReal_odd_eq_integral_fourier_of_integrable hfc hfi hF0,
      ← integral_const_mul]
    congr 1 with ξ
    simp only [hGdef, hFh]; push_cast; ring
  have hrhs : ∀ ξ : Rd d, Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) *
      (-(Complex.I * ((∫ y in Metric.ball (0 : Rd d) M,
        K y * Real.sin (2 * Real.pi * ⟪y, ξ⟫) : ℝ) : ℂ))) * Fh ξ =
      ∫ y in Metric.ball (0 : Rd d) M, G y ξ := by
    intro ξ
    simp only [G]
    rw [integral_const_mul, integral_complex_ofReal]
    ring
  simp only [hKdef] at hpt hrhs
  rw [← integral_complex_ofReal]
  simp_rw [hpt, hrhs]
  exact integral_integral_swap hGi


/-- **Subgoal** (Theorem 2.6, T4.1f, our own argument; the paper cites [Ste70]): T2.5d for a
continuous integrable Lipschitz `f` with `f̂` continuous and `f̂`, `|ξ| f̂` integrable:
`R_j f(x) = ∫ e^{2πi⟨ξ,x⟩} (-i ξ_j / |ξ|) f̂(ξ) dξ` (T4.1c, T4.1e, then `M → ∞` as in
T2.5d). -/
theorem ofReal_rieszTransform_eq_integral_fourier_of_lipschitz {d : ℕ} (hd : 0 < d) (j : Fin d)
    {f : Rd d → ℝ} (hfc : Continuous f) (hfi : Integrable f) {M₀ : ℝ} (hM0 : 0 ≤ M₀)
    (hfL : ∀ a b, ‖f a - f b‖ ≤ M₀ * ‖a - b‖)
    (hFi : Integrable (𝓕 (fun z => (f z : ℂ))))
    (hFc : Continuous (𝓕 (fun z => (f z : ℂ))))
    (hFi1 : Integrable fun ξ : Rd d => ‖ξ‖ ^ 1 * ‖𝓕 (fun z => (f z : ℂ)) ξ‖) (x : Rd d) :
    (rieszTransform d j f x : ℂ) =
      ∫ ξ, Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) *
        (-(Complex.I * ((Rd.coord j ξ / ‖ξ‖ : ℝ) : ℂ))) * 𝓕 (fun z => (f z : ℂ)) ξ := by
  set c : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) with hcdef
  have hc0 : 0 ≤ c := div_nonneg (Real.Gamma_nonneg_of_nonneg (by positivity)) (by positivity)
  set g : Rd d → ℝ := fun y => Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * ((f (x - y) - f (x + y)) / 2)
    with hgdef
  have hg : Integrable g := integrable_rieszOdd_of_lipschitz hd j hfc hfi hM0 hfL x
  set Fh : Rd d → ℂ := 𝓕 (fun z => (f z : ℂ)) with hFh
  -- the ball integrals converge to the full integral
  have h1 : Tendsto (fun M : ℝ => ∫ y in Metric.ball (0 : Rd d) M, g y) atTop (𝓝 (∫ y, g y)) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
      (F := fun M => (Metric.ball (0 : Rd d) M).indicator g) (f := g) (fun y => ‖g y‖)
      (Eventually.of_forall fun M => (hg.aestronglyMeasurable.indicator measurableSet_ball))
      (Eventually.of_forall fun M => ae_of_all _ fun y => by
        rw [norm_indicator_eq_indicator_norm]
        exact indicator_le_self' (fun _ _ => norm_nonneg _) y)
      hg.norm
      (ae_of_all _ fun y => tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop ‖y‖] with M hM
        rw [indicator_of_mem (by simpa using hM)]))
    simpa only [integral_indicator measurableSet_ball] using this
  have hL : Tendsto (fun M : ℝ => ((c * ∫ y in Metric.ball (0 : Rd d) M, g y : ℝ) : ℂ)) atTop
      (𝓝 (rieszTransform d j f x : ℂ)) := by
    rw [rieszTransform_eq_odd_of_lipschitz hd j hfc hfi hM0 hfL x]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (h1.const_mul c)
  -- the Fourier side converges by dominated convergence
  obtain ⟨B, hB⟩ := exists_bound_integral_ball_rieszKernel_sin hd j
  have hR : Tendsto (fun M : ℝ => ∫ ξ, Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) *
        (-(Complex.I * ((c * ∫ y in Metric.ball (0 : Rd d) M,
          Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * Real.sin (2 * Real.pi * ⟪y, ξ⟫) : ℝ) : ℂ))) *
        Fh ξ) atTop
      (𝓝 (∫ ξ, Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) *
        (-(Complex.I * ((Rd.coord j ξ / ‖ξ‖ : ℝ) : ℂ))) * Fh ξ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => c * B * ‖Fh ξ‖)
      (Eventually.of_forall fun M => ?_) (Eventually.of_forall fun M =>
        ae_of_all _ fun ξ => ?_) (hFi.norm.const_mul _) ?_
    · refine ((by fun_prop : Continuous fun ξ : Rd d =>
        Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I)).aestronglyMeasurable.mul
          ?_).mul hFc.aestronglyMeasurable
      refine (Complex.continuous_ofReal.comp_aestronglyMeasurable ?_).const_mul _ |>.neg
      refine (AEStronglyMeasurable.const_mul ?_ c)
      refine StronglyMeasurable.aestronglyMeasurable ?_
      refine StronglyMeasurable.integral_prod_right (f := fun ξ y : Rd d =>
        Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * Real.sin (2 * Real.pi * ⟪y, ξ⟫)) ?_
      refine Measurable.stronglyMeasurable ?_
      exact ((measurable_rieszKernel j).comp measurable_snd).mul (by fun_prop)
    · rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0]
      have := hB M ξ
      calc 1 * (1 * (c * |∫ y in Metric.ball (0 : Rd d) M,
            Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * Real.sin (2 * Real.pi * ⟪y, ξ⟫)|)) * ‖Fh ξ‖
          ≤ 1 * (1 * (c * B)) * ‖Fh ξ‖ := by gcongr
        _ = c * B * ‖Fh ξ‖ := by ring
    · have hne : ∀ᵐ ξ : Rd d, ξ ≠ 0 := by
        have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
        have : volume ({0} : Set (Rd d)) = 0 := measure_singleton 0
        exact measure_eq_zero_iff_ae_notMem.1 this
      filter_upwards [hne] with ξ hξ
      have h := tendsto_rieszKernel_sin hd j ξ hξ
      refine (tendsto_const_nhds.mul ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        h).const_mul Complex.I).neg).mul tendsto_const_nhds
  refine tendsto_nhds_unique hL (hR.congr fun M => ?_)
  rw [Complex.ofReal_mul,
    integral_ball_rieszOdd_eq_fourier_of_integrable hd j hfc hfi hFi hFc hFi1 x M,
    ← integral_const_mul]
  congr 1 with ξ
  push_cast; ring


/-- **Subgoal** (Theorem 2.6, T4.1g, our own argument; the paper cites [Ste70]): for `α > 0`
the potential `g_α ⋆ f` of a continuous `M`-Lipschitz `f` bounded by `S` is `M`-Lipschitz and
bounded by `S` (`g_α ≥ 0`, `∫ g_α = 1`, T1.1). -/
theorem norm_potential_sub_le {d : ℕ} {α : ℝ} (hα : 0 < α)
    {f : Rd d → ℝ} (hfc : Continuous f)
    {M S : ℝ} (hfL : ∀ a b, ‖f a - f b‖ ≤ M * ‖a - b‖) (hfS : ∀ x, ‖f x‖ ≤ S) (a b : Rd d) :
    ‖BesselSpace.potential d α f a - BesselSpace.potential d α f b‖ ≤ M * ‖a - b‖ ∧
      ‖BesselSpace.potential d α f a‖ ≤ S := by
  set g := besselKernel d α with hgdef
  have hg : Integrable g := besselKernel.integrable hα
  have hg0 : ∀ y, 0 ≤ g y := besselKernel.nonneg hα
  have hg1 : ∫ y, g y = 1 := integral_besselKernel hα
  have e : ∀ z, BesselSpace.potential d α f z = ∫ y, g y * f (z - y) := by
    intro z
    simp only [BesselSpace.potential, hα.ne', ite_false]
    rw [← integral_sub_left_eq_self (fun y => g y * f (z - y)) volume z]
    simp only [sub_sub_cancel, hgdef]
  have hi : ∀ z, Integrable (fun y => g y * f (z - y)) := by
    intro z
    have := hg.bdd_mul (c := S)
      (hfc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y => hfS (z - y))
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only [Function.comp_apply, Pi.sub_apply, id]; ring
  constructor
  · rw [e, e, ← integral_sub (hi a) (hi b)]
    calc ‖∫ y, (g y * f (a - y) - g y * f (b - y))‖
        ≤ ∫ y, g y * (M * ‖a - b‖) := by
          refine norm_integral_le_of_norm_le (hg.mul_const _) (ae_of_all _ fun y => ?_)
          rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hg0 y)]
          refine mul_le_mul_of_nonneg_left ((hfL _ _).trans (le_of_eq ?_)) (hg0 y)
          congr 2; abel
      _ = M * ‖a - b‖ := by rw [integral_mul_const, hg1, one_mul]
  · rw [e]
    calc ‖∫ y, g y * f (a - y)‖ ≤ ∫ y, g y * S := by
          refine norm_integral_le_of_norm_le (hg.mul_const _) (ae_of_all _ fun y => ?_)
          rw [norm_mul, Real.norm_of_nonneg (hg0 y)]
          exact mul_le_mul_of_nonneg_left (hfS _) (hg0 y)
      _ = S := by rw [integral_mul_const, hg1, one_mul]


/-- **Subgoal** (Theorem 2.6, T4.1h, our own argument; the paper cites [Ste70]): for a
continuous `M`-Lipschitz `f` bounded by `S`, `T f` is `2M`-Lipschitz (T4.1g termwise,
`A_m ≥ 0`, `∑ A_m = 1`, T3.1–T3.2). -/
theorem norm_steinOperator_sub_le {d : ℕ} {f : Rd d → ℝ} (hfc : Continuous f)
    {M S : ℝ} (hfL : ∀ a b, ‖f a - f b‖ ≤ M * ‖a - b‖) (hfS : ∀ x, ‖f x‖ ≤ S) (a b : Rd d) :
    ‖steinOperator d f a - steinOperator d f b‖ ≤ (2 * M) * ‖a - b‖ := by
  have hA := hasSum_steinCoeff
  have hA0 : steinCoeff 0 = 0 := by simp [steinCoeff]
  have hP : ∀ (m : ℕ) (z w : Rd d),
      ‖steinCoeff m * BesselSpace.potential d (2 * m) f z -
          steinCoeff m * BesselSpace.potential d (2 * m) f w‖ ≤ steinCoeff m * (M * ‖z - w‖) ∧
        ‖steinCoeff m * BesselSpace.potential d (2 * m) f z‖ ≤ steinCoeff m * S := by
    intro m z w
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hA0]
    have hα : (0 : ℝ) < 2 * m := by positivity
    obtain ⟨h1, h2⟩ := norm_potential_sub_le hα hfc hfL hfS z w
    rw [← mul_sub, norm_mul, norm_mul, Real.norm_of_nonneg (steinCoeff_nonneg m)]
    exact ⟨mul_le_mul_of_nonneg_left h1 (steinCoeff_nonneg m),
      mul_le_mul_of_nonneg_left h2 (steinCoeff_nonneg m)⟩
  have hs : ∀ z, Summable fun m => steinCoeff m * BesselSpace.potential d (2 * m) f z :=
    fun z => Summable.of_norm_bounded (hA.summable.mul_right S) fun m => (hP m z z).2
  have hsum : ‖∑' m, (steinCoeff m * BesselSpace.potential d (2 * m) f a -
      steinCoeff m * BesselSpace.potential d (2 * m) f b)‖ ≤ M * ‖a - b‖ := by
    have := tsum_of_norm_bounded (hA.mul_right (M * ‖a - b‖)) fun m => (hP m a b).1
    rwa [one_mul] at this
  simp only [steinOperator]
  rw [show f a - ∑' m, steinCoeff m * BesselSpace.potential d (2 * m) f a -
      (f b - ∑' m, steinCoeff m * BesselSpace.potential d (2 * m) f b) =
      (f a - f b) - ∑' m, (steinCoeff m * BesselSpace.potential d (2 * m) f a -
        steinCoeff m * BesselSpace.potential d (2 * m) f b) by
    rw [(hs a).tsum_sub (hs b)]; ring]
  calc _ ≤ ‖f a - f b‖ + ‖∑' m, (steinCoeff m * BesselSpace.potential d (2 * m) f a -
        steinCoeff m * BesselSpace.potential d (2 * m) f b)‖ := norm_sub_le _ _
    _ ≤ M * ‖a - b‖ + M * ‖a - b‖ := add_le_add (hfL a b) hsum
    _ = _ := by ring


/-- **Subgoal** (Theorem 2.6, T4.1i, our own argument; the paper cites [Ste70]): for Schwartz
`f`, `R_j (T f)(x) = ∫ e^{2πi⟨ξ,x⟩} (-i ξ_j / |ξ|) 2π|ξ| (1 + 4π²|ξ|²)^{-1/2} f̂(ξ) dξ`
(T4.1f applied to `T f`: `T f` is Lipschitz by T4.1h, integrable by T3.4, and
`(T f)^ = 2π|ξ| (1 + 4π²|ξ|²)^{-1/2} f̂` by T3.5, a multiplier in `[0, 1]`). -/
theorem ofReal_rieszTransform_steinOperator_eq {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f : SchwartzMap (Rd d) ℝ) (x : Rd d) :
    (rieszTransform d j (steinOperator d f) x : ℂ) =
      ∫ ξ, Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) *
        (-(Complex.I * ((Rd.coord j ξ / ‖ξ‖ : ℝ) : ℂ))) *
        ((2 * Real.pi * ‖ξ‖ * (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        𝓕 (fun z => (f z : ℂ)) ξ := by
  set T := steinOperator d f with hTdef
  set M := SchwartzMap.seminorm ℝ 0 1 f
  have hM0 : 0 ≤ M := apply_nonneg _ _
  have hTL := norm_steinOperator_sub_le f.continuous (schwartz_norm_sub_le f)
    (SchwartzMap.norm_le_seminorm ℝ f)
  have hTc : Continuous T := by
    refine continuous_iff_continuousAt.2 fun x => tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun y => hTL y x) ?_
    have := (((continuous_id.sub (continuous_const (y := x))).norm.tendsto x).const_mul (2 * M))
    simpa using this
  have hTi : Integrable T :=
    memLp_one_iff_integrable.1 (eLpNorm_steinOperator_le le_rfl (f.memLp 1)).1
  set c : Rd d → ℝ := fun ξ => 2 * Real.pi * ‖ξ‖ * (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-(1 / 2 : ℝ))
    with hcdef
  have hF : ∀ ξ, 𝓕 (fun z => (T z : ℂ)) ξ = (c ξ : ℂ) * 𝓕 (fun z => (f z : ℂ)) ξ := by
    intro ξ
    rw [fourier_eq_integral_exp, fourier_eq_integral_exp, fourier_steinOperator f.integrable ξ]
  have hc : ∀ ξ, 0 ≤ c ξ ∧ c ξ ≤ 1 := by
    intro ξ
    have h := sqrt_one_sub_inv_eq ‖ξ‖
    rw [abs_norm] at h
    simp only [hcdef, ← h]
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 ?_⟩
    have : 0 ≤ (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)⁻¹ := by positivity
    linarith
  have hcc : Continuous c := by
    refine Continuous.mul (by fun_prop) (Continuous.rpow_const (by fun_prop) fun ξ => Or.inl ?_)
    positivity
  set fc : SchwartzMap (Rd d) ℂ := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f
  have hfc : (fc : Rd d → ℂ) = fun z => (f z : ℂ) := rfl
  set Ff : Rd d → ℂ := 𝓕 (fun z => (f z : ℂ)) with hFf
  have hFS : Ff = ⇑(𝓕 fc : SchwartzMap (Rd d) ℂ) := by rw [hFf, ← hfc, SchwartzMap.fourier_coe]
  have hFfc : Continuous Ff := by rw [hFS]; exact (𝓕 fc : SchwartzMap (Rd d) ℂ).continuous
  have hFfi : Integrable Ff := by rw [hFS]; exact (𝓕 fc : SchwartzMap (Rd d) ℂ).integrable
  have hFfi1 : Integrable fun ξ : Rd d => ‖ξ‖ ^ 1 * ‖Ff ξ‖ := by
    rw [hFS]; exact (𝓕 fc : SchwartzMap (Rd d) ℂ).integrable_pow_mul volume 1
  have hFT : 𝓕 (fun z => (T z : ℂ)) = fun ξ => (c ξ : ℂ) * Ff ξ := funext hF
  have hnorm : ∀ ξ, ‖(c ξ : ℂ) * Ff ξ‖ ≤ ‖Ff ξ‖ := by
    intro ξ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc ξ).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc ξ).2
  have hFTc : Continuous (𝓕 (fun z => (T z : ℂ))) := by
    rw [hFT]; exact (Complex.continuous_ofReal.comp hcc).mul hFfc
  have hFTi : Integrable (𝓕 (fun z => (T z : ℂ))) := by
    refine Integrable.mono' hFfi.norm hFTc.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [hFT]; exact hnorm ξ
  have hFTi1 : Integrable fun ξ : Rd d => ‖ξ‖ ^ 1 * ‖𝓕 (fun z => (T z : ℂ)) ξ‖ := by
    refine Integrable.mono' hFfi1 (by fun_prop) (ae_of_all _ fun ξ => ?_)
    rw [hFT, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hnorm ξ) (by positivity)
  rw [ofReal_rieszTransform_eq_integral_fourier_of_lipschitz hd j hTc hTi (by positivity) hTL
    hFTi hFTc hFTi1 x, hFT]
  congr 1 with ξ
  ring


/-- **Subgoal** (Theorem 2.6, T4.1j, our own argument; the paper cites [Ste70]): for Schwartz
`f`, `(∂_j f)^(ξ) = 2πi ξ_j f̂(ξ)` (Mathlib's `SchwartzMap.fourier_lineDerivOp_eq`). -/
theorem fourier_fderiv_basisVec {d : ℕ} (j : Fin d) (f : SchwartzMap (Rd d) ℝ) (ξ : Rd d) :
    𝓕 (fun z => ((fderiv ℝ f z (Rd.basisVec j) : ℝ) : ℂ)) ξ =
      2 * Real.pi * Complex.I * (Rd.coord j ξ : ℂ) * 𝓕 (fun z => (f z : ℂ)) ξ := by
  set fc : SchwartzMap (Rd d) ℂ := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f
  have hfc : (fc : Rd d → ℂ) = fun z => (f z : ℂ) := rfl
  have hD : (fun z => ((fderiv ℝ f z (Rd.basisVec j) : ℝ) : ℂ)) =
      ⇑(LineDeriv.lineDerivOp (Rd.basisVec j) fc) := by
    funext z
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have : HasFDerivAt (fc : Rd d → ℂ) (Complex.ofRealCLM.comp (fderiv ℝ f z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z f.differentiableAt.hasFDerivAt
    rw [this.fderiv]; rfl
  have ht : (fun x : Rd d => inner ℝ x (Rd.basisVec j)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (Rd.basisVec j)).hasTemperateGrowth
  rw [hD, ← SchwartzMap.fourier_coe, SchwartzMap.fourier_lineDerivOp_eq, ← hfc,
    ← SchwartzMap.fourier_coe, smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht]
  simp only [Rd.coord, smul_eq_mul, Complex.real_smul]
  ring


/-- **Subgoal** (Theorem 2.6, T4.1k, our own argument; the paper cites [Ste70]): for `α > 0` and
Schwartz `f`, `∂_j (g_α ⋆ f) = g_α ⋆ ∂_j f` pointwise (differentiation under the integral,
dominated by `g_α ‖Df‖_∞`). -/
theorem fderiv_potential_schwartz {d : ℕ} {α : ℝ} (hα : 0 < α) (j : Fin d)
    (f : SchwartzMap (Rd d) ℝ) (x : Rd d) :
    fderiv ℝ (BesselSpace.potential d α f) x (Rd.basisVec j) =
      BesselSpace.potential d α (fun z => fderiv ℝ f z (Rd.basisVec j)) x := by
  set g := besselKernel d α with hgdef
  have hg : Integrable g := besselKernel.integrable hα
  have hg0 : ∀ y, 0 ≤ g y := besselKernel.nonneg hα
  have e : ∀ (φ : Rd d → ℝ) z, BesselSpace.potential d α φ z = ∫ y, g y * φ (z - y) := by
    intro φ z
    simp only [BesselSpace.potential, hα.ne', ite_false]
    rw [← integral_sub_left_eq_self (fun y => g y * φ (z - y)) volume z]
    simp only [sub_sub_cancel, hgdef]
  set C := SchwartzMap.seminorm ℝ 0 1 f
  have hC : ∀ w, ‖fderiv ℝ f w‖ ≤ C := by
    intro w
    have := SchwartzMap.le_seminorm ℝ 0 1 f w
    rwa [pow_zero, one_mul, norm_iteratedFDeriv_one] at this
  have hfdc : Continuous fun w => fderiv ℝ f w :=
    (SchwartzMap.fderivCLM ℝ (Rd d) ℝ f).continuous
  set F' : Rd d → Rd d → Rd d →L[ℝ] ℝ := fun z y => g y • fderiv ℝ f (z - y) with hF'def
  have hF'm : AEStronglyMeasurable (F' x) volume :=
    hg.aestronglyMeasurable.smul
      (hfdc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hb : ∀ z y, ‖F' z y‖ ≤ g y * C := by
    intro z y
    rw [hF'def, norm_smul, Real.norm_of_nonneg (hg0 y)]
    exact mul_le_mul_of_nonneg_left (hC _) (hg0 y)
  have hF'i : Integrable (F' x) volume :=
    Integrable.mono' (hg.mul_const C) hF'm (ae_of_all _ fun y => hb x y)
  have hS : ∀ z, Integrable (fun y => g y * f (z - y)) := by
    intro z
    have := hg.bdd_mul (c := SchwartzMap.seminorm ℝ 0 0 f)
      (f.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y => SchwartzMap.norm_le_seminorm ℝ f (z - y))
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only [Function.comp_apply, Pi.sub_apply, id]; ring
  have hD := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun z y => g y * f (z - y)) (F' := F') (x₀ := x) (bound := fun y => g y * C)
    Filter.univ_mem (Eventually.of_forall fun z => (hS z).aestronglyMeasurable) (hS x) hF'm
    (ae_of_all _ fun y z _ => hb z y) (hg.mul_const C)
    (ae_of_all _ fun y z _ => by
      have h1 : HasFDerivAt (fun z => f (z - y)) (fderiv ℝ f (z - y)) z := by
        have := f.differentiableAt.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)
        simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using this
      exact h1.const_mul (g y))
  have hpot : BesselSpace.potential d α f = fun z => ∫ y, g y * f (z - y) := funext (e f)
  rw [hpot, hD.fderiv, ContinuousLinearMap.integral_apply hF'i, e]
  rfl


/-- **Subgoal** (Theorem 2.6, T4.1l, our own argument; the paper cites [Ste70]): for `α > 0` and
Schwartz `h`, `g_α ⋆ h (x) = ∫ e^{2πi⟨ξ,x⟩} (1 + 4π²|ξ|²)^{-α/2} ĥ(ξ) dξ` pointwise (Fourier
inversion: `g_α ⋆ h` is continuous by T4.1g, integrable, with transform T1.5). -/
theorem ofReal_potential_eq_integral_fourier {d : ℕ} {α : ℝ} (hα : 0 < α)
    (h : SchwartzMap (Rd d) ℝ) (x : Rd d) :
    (BesselSpace.potential d α h x : ℂ) =
      ∫ ξ, Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) *
        (((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-(α / 2)) : ℝ) : ℂ) *
        𝓕 (fun z => (h z : ℂ)) ξ := by
  set P := BesselSpace.potential d α h with hPdef
  set M := SchwartzMap.seminorm ℝ 0 1 h
  have hPL := fun a b => (norm_potential_sub_le hα h.continuous (schwartz_norm_sub_le h)
    (SchwartzMap.norm_le_seminorm ℝ h) a b).1
  have hPc : Continuous P := by
    refine continuous_iff_continuousAt.2 fun x => tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun y => hPL y x) ?_
    have := (((continuous_id.sub (continuous_const (y := x))).norm.tendsto x).const_mul M)
    simpa using this
  have hPi : Integrable P := by
    rw [hPdef, potential_eq_convolution hα.ne']
    exact (besselKernel.integrable hα).integrable_convolution _ (h.integrable (μ := volume))
  set m : Rd d → ℝ := fun ξ => (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-(α / 2)) with hmdef
  have hm : ∀ ξ, 0 ≤ m ξ ∧ m ξ ≤ 1 := by
    intro ξ
    refine ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos ?_ ?_⟩
    · have : 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
      linarith
    · linarith
  have hmc : Continuous m := by
    refine Continuous.rpow_const (by fun_prop) fun ξ => Or.inl ?_
    positivity
  set hc : SchwartzMap (Rd d) ℂ := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM h
  have hhc : (hc : Rd d → ℂ) = fun z => (h z : ℂ) := rfl
  set Fh : Rd d → ℂ := 𝓕 (fun z => (h z : ℂ)) with hFh
  have hFS : Fh = ⇑(𝓕 hc : SchwartzMap (Rd d) ℂ) := by rw [hFh, ← hhc, SchwartzMap.fourier_coe]
  have hFc : Continuous Fh := by rw [hFS]; exact (𝓕 hc : SchwartzMap (Rd d) ℂ).continuous
  have hFi : Integrable Fh := by rw [hFS]; exact (𝓕 hc : SchwartzMap (Rd d) ℂ).integrable
  have hFP : 𝓕 (fun z => (P z : ℂ)) = fun ξ => (m ξ : ℂ) * Fh ξ := by
    funext ξ
    rw [fourier_eq_integral_exp, hFh, fourier_eq_integral_exp, hPdef,
      fourier_potential hα (h.integrable (μ := volume)) ξ]
  have hFPi : Integrable (𝓕 (fun z => (P z : ℂ))) := by
    rw [hFP]
    refine Integrable.mono' hFi.norm
      ((Complex.continuous_ofReal.comp hmc).mul hFc).aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm ξ).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hm ξ).2
  have hcc : Continuous fun z => (P z : ℂ) := by fun_prop
  have hinv := hcc.fourierInv_fourier_eq hPi.ofReal hFPi
  have := congrFun hinv x
  rw [Real.fourierInv_eq'] at this
  rw [← this, hFP]
  congr 1 with ξ
  simp only [smul_eq_mul]
  ring


/-- **Subgoal** (Theorem 2.6, T4.1: for Schwartz `f`, `∂_j (g_1 ⋆ f) = -R_j (T f)` pointwise
(Fourier: `2πiξ_j (1 + 4π²|ξ|²)^{-1/2} = -(-iξ_j/|ξ|) · 2π|ξ| (1 + 4π²|ξ|²)^{-1/2}`)). -/
theorem fderiv_potential_one_schwartz {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f : SchwartzMap (Rd d) ℝ) (x : Rd d) :
    fderiv ℝ (BesselSpace.potential d 1 f) x (Rd.basisVec j) =
      -rieszTransform d j (steinOperator d f) x := by
  set h : SchwartzMap (Rd d) ℝ := LineDeriv.lineDerivOp (Rd.basisVec j) f with hhdef
  have hh : (fun z => fderiv ℝ f z (Rd.basisVec j)) = ⇑h := by
    funext z; rw [hhdef, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [fderiv_potential_schwartz one_pos j f x, hh]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg, ofReal_potential_eq_integral_fourier one_pos h x,
    ofReal_rieszTransform_steinOperator_eq hd j f x, ← integral_neg]
  congr 1 with ξ
  rw [← hh, fourier_fderiv_basisVec j f ξ]
  have hk : (Rd.coord j ξ / ‖ξ‖) * ‖ξ‖ = Rd.coord j ξ := by
    by_cases hξ : ξ = 0
    · simp [hξ, Rd.coord]
    · exact div_mul_cancel₀ _ (norm_ne_zero_iff.2 hξ)
  have hk' : ((Rd.coord j ξ / ‖ξ‖ : ℝ) : ℂ) * (‖ξ‖ : ℂ) = (Rd.coord j ξ : ℂ) := by
    exact_mod_cast hk
  generalize ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) = r
  generalize Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) = E
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination (-E * Complex.I * 2 * Real.pi * (r : ℂ) * 𝓕 (fun z => (f z : ℂ)) ξ) * hk'

/-- **Subgoal** (Theorem 2.6, T4.3a: if `w n → h` in `L^q`, `q ≥ 1`, then
`∫ w n * ψ → ∫ h * ψ` for continuous compactly supported `ψ`). -/
theorem tendsto_integral_mul_of_eLpNorm {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ∞)
    {w : ℕ → Rd d → ℝ} {h : Rd d → ℝ}
    (hw : ∀ n, LocallyIntegrable (w n)) (hh : LocallyIntegrable h)
    (hlim : Tendsto (fun n => eLpNorm (w n - h) q volume) atTop (𝓝 0))
    {ψ : Rd d → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Tendsto (fun n => ∫ x, w n x * ψ x) atTop (𝓝 (∫ x, h x * ψ x)) := by
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hψc
  set K := tsupport ψ
  have hK : IsCompact K := hψc
  set μK := (volume K) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) with hμK
  have hμKt : μK ≠ ∞ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ hK.measure_lt_top.ne
    have h1 : 1 ≤ q.toReal := by
      have := ENNReal.toReal_mono hqt hq; rwa [ENNReal.toReal_one] at this
    have : 1 / q.toReal ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
    simp only [ENNReal.toReal_one, div_one]; linarith
  have hbound : ∀ n, ∫⁻ x, ‖w n x * ψ x - h x * ψ x‖ₑ ≤
      ENNReal.ofReal C * (eLpNorm (w n - h) q volume * μK) := fun n => by
    have hae : AEStronglyMeasurable (w n - h) (volume.restrict K) :=
      ((hw n).aestronglyMeasurable.sub hh.aestronglyMeasurable).restrict
    calc ∫⁻ x, ‖w n x * ψ x - h x * ψ x‖ₑ
        ≤ ∫⁻ x, ENNReal.ofReal C * K.indicator (fun x => ‖(w n - h) x‖ₑ) x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ K
          · rw [indicator_of_mem hx, ← sub_mul, enorm_mul, mul_comm]
            gcongr
            · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC x)
            · exact le_rfl
          · have : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
            simp [this]
      _ = ENNReal.ofReal C * eLpNorm (w n - h) 1 (volume.restrict K) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eLpNorm_one_eq_lintegral_enorm hae,
            lintegral_indicator (hK.isClosed.measurableSet)]
      _ ≤ ENNReal.ofReal C * (eLpNorm (w n - h) q (volume.restrict K) * μK) := by
          gcongr
          have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hae
          simpa [hμK, Measure.restrict_apply_univ] using this
      _ ≤ ENNReal.ofReal C * (eLpNorm (w n - h) q volume * μK) := by
          gcongr
          exact Measure.restrict_le_self
  have hfi : Integrable fun x => h x * ψ x := hh.integrable_smul_right_of_hasCompactSupport hψ hψc
  refine tendsto_integral_of_L1 _ hfi.aestronglyMeasurable
    (Eventually.of_forall fun n => (hw n).integrable_smul_right_of_hasCompactSupport hψ hψc) ?_
  have hB : Tendsto (fun n => ENNReal.ofReal C * (eLpNorm (w n - h) q volume * μK)) atTop
      (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const hlim (Or.inr hμKt))
      (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal C)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ => bot_le)
    hbound

/-- **Subgoal** (Theorem 2.6, T4.3: weak derivatives pass to `L^p` limits). -/
theorem isWeakDerivative_of_tendsto {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {α : Fin d → ℕ}
    {u v : ℕ → Rd d → ℝ} {f g : Rd d → ℝ} (huv : ∀ n, IsWeakDerivative α (u n) (v n))
    (hf : MemLp f (ENNReal.ofReal p)) (hg : MemLp g (ENNReal.ofReal p))
    (hu : Tendsto (fun n => eLpNorm (u n - f) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    (hv : Tendsto (fun n => eLpNorm (v n - g) (ENNReal.ofReal p) volume) atTop (𝓝 0)) :
    IsWeakDerivative α f g := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hfl := hf.locallyIntegrable hp1
  have hgl := hg.locallyIntegrable hp1
  refine ⟨hfl, hgl, fun φ hφ hφc => ?_⟩
  have hcont : Continuous (IsWeakDerivative.testDeriv α φ) := by
    unfold IsWeakDerivative.testDeriv
    exact (ContinuousMultilinearMap.apply ℝ (fun _ => Rd d) ℝ
      (fun k => (IsWeakDerivative.directions α).get k)).continuous.comp
      (ContDiff.continuous_iteratedFDeriv (by simp) hφ)
  have hcs : HasCompactSupport (IsWeakDerivative.testDeriv α φ) := by
    unfold IsWeakDerivative.testDeriv
    exact (hφc.iteratedFDeriv (𝕜 := ℝ) (IsWeakDerivative.directions α).length).comp_left
      (g := fun L : ContinuousMultilinearMap ℝ (fun _ : Fin _ => Rd d) ℝ =>
        L (fun k => (IsWeakDerivative.directions α).get k)) rfl
  have h1 := tendsto_integral_mul_of_eLpNorm hp1 ENNReal.ofReal_ne_top (fun n => (huv n).1) hfl hu
    hcont hcs
  have h2 := tendsto_integral_mul_of_eLpNorm hp1 ENNReal.ofReal_ne_top (fun n => (huv n).2.1)
    hgl hv hφ.continuous hφc
  exact tendsto_nhds_unique h1
    ((h2.const_mul _).congr fun n => ((huv n).2.2 φ hφ hφc).symm)

/-- **Subgoal** (Theorem 2.6, T5.1e.5: the classical partial `∂_i u` of a `C¹` function is its weak
derivative (integration by parts)). -/
theorem isWeakDerivative_single_of_contDiff {d : ℕ} {u : Rd d → ℝ} (hu : ContDiff ℝ 1 u)
    (i : Fin d) :
    IsWeakDerivative (Pi.single i 1) u (fun x => fderiv ℝ u x (Rd.basisVec i)) := by
  have hdc : Continuous fun x => fderiv ℝ u x (Rd.basisVec i) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine ⟨hu.continuous.locallyIntegrable, hdc.locallyIntegrable, fun φ hφ hφc => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hφd : Continuous fun x => fderiv ℝ φ x (Rd.basisVec i) :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφdc : HasCompactSupport fun x => fderiv ℝ φ x (Rd.basisVec i) :=
    (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Rd d →L[ℝ] ℝ => L (Rd.basisVec i)) (by simp)
  have hord : IsWeakDerivative.order (Pi.single i 1 : Fin d → ℕ) = 1 := by
    simp [IsWeakDerivative.order]
  simp only [theorem_2_1_first.testDeriv_single, hord, pow_one, neg_one_mul]
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun x _ => (hu.differentiable one_ne_zero) x) (fun x _ => (hφ1.differentiable one_ne_zero) x)
  · exact (hdc.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  · exact (hu.continuous.mul hφd).integrable_of_hasCompactSupport hφdc.mul_left
  · exact (hu.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left

/-- **Subgoal** (Theorem 2.6, T4.4a, our own argument; the paper cites [Ste70]): for `α > 0` and
Schwartz `f`, `g_α ⋆ f` is `C¹` (dominated differentiation and continuity, as in T4.1k). -/
theorem contDiff_potential_schwartz {d : ℕ} {α : ℝ} (hα : 0 < α) (f : SchwartzMap (Rd d) ℝ) :
    ContDiff ℝ 1 (BesselSpace.potential d α f) := by
  set g := besselKernel d α with hgdef
  have hg : Integrable g := besselKernel.integrable hα
  have hg0 : ∀ y, 0 ≤ g y := besselKernel.nonneg hα
  have e : ∀ (φ : Rd d → ℝ) z, BesselSpace.potential d α φ z = ∫ y, g y * φ (z - y) := by
    intro φ z
    simp only [BesselSpace.potential, hα.ne', ite_false]
    rw [← integral_sub_left_eq_self (fun y => g y * φ (z - y)) volume z]
    simp only [sub_sub_cancel, hgdef]
  set C := SchwartzMap.seminorm ℝ 0 1 f
  have hC : ∀ w, ‖fderiv ℝ f w‖ ≤ C := by
    intro w
    have := SchwartzMap.le_seminorm ℝ 0 1 f w
    rwa [pow_zero, one_mul, norm_iteratedFDeriv_one] at this
  have hfdc : Continuous fun w => fderiv ℝ f w :=
    (SchwartzMap.fderivCLM ℝ (Rd d) ℝ f).continuous
  set F' : Rd d → Rd d → Rd d →L[ℝ] ℝ := fun z y => g y • fderiv ℝ f (z - y) with hF'def
  have hF'm : ∀ z, AEStronglyMeasurable (F' z) volume := fun z =>
    hg.aestronglyMeasurable.smul
      (hfdc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hb : ∀ z y, ‖F' z y‖ ≤ g y * C := by
    intro z y
    rw [hF'def, norm_smul, Real.norm_of_nonneg (hg0 y)]
    exact mul_le_mul_of_nonneg_left (hC _) (hg0 y)
  have hS : ∀ z, Integrable (fun y => g y * f (z - y)) := by
    intro z
    have := hg.bdd_mul (c := SchwartzMap.seminorm ℝ 0 0 f)
      (f.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y => SchwartzMap.norm_le_seminorm ℝ f (z - y))
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only [Function.comp_apply, Pi.sub_apply, id]; ring
  have hD : ∀ x, HasFDerivAt (fun z => ∫ y, g y * f (z - y)) (∫ y, F' x y) x := fun x =>
    (hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun z y => g y * f (z - y)) (F' := F') (x₀ := x) (bound := fun y => g y * C)
    Filter.univ_mem (Eventually.of_forall fun z => (hS z).aestronglyMeasurable) (hS x) (hF'm x)
    (ae_of_all _ fun y z _ => hb z y) (hg.mul_const C)
    (ae_of_all _ fun y z _ => by
      have h1 : HasFDerivAt (fun z => f (z - y)) (fderiv ℝ f (z - y)) z := by
        have := f.differentiableAt.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)
        simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using this
      exact h1.const_mul (g y)))
  have hpot : BesselSpace.potential d α f = fun z => ∫ y, g y * f (z - y) := funext (e f)
  rw [hpot, contDiff_one_iff_fderiv]
  refine ⟨fun x => (hD x).differentiableAt, ?_⟩
  have hfd : fderiv ℝ (fun z => ∫ y, g y * f (z - y)) = fun x => ∫ y, F' x y :=
    funext fun x => (hD x).fderiv
  rw [hfd]
  refine continuous_of_dominated hF'm (fun z => ae_of_all _ fun y => hb z y) (hg.mul_const C)
    (ae_of_all _ fun y => ?_)
  show Continuous fun z => g y • fderiv ℝ f (z - y)
  exact (hfdc.comp (continuous_id.sub continuous_const)).const_smul (g y)


/-- **Subgoal** (Theorem 2.6, T4.4b, our own argument; the paper cites [Ste70]): for Schwartz
`φ`, `∂_j (g_1 ⋆ φ) = -R_j (T φ)` weakly (T4.4a, T5.1e.5, T4.1). -/
theorem isWeakDerivative_potential_one_schwartz {d : ℕ} (hd : 0 < d) (j : Fin d)
    (φ : SchwartzMap (Rd d) ℝ) :
    IsWeakDerivative (Pi.single j 1) (BesselSpace.potential d 1 φ)
      (fun x => -rieszTransform d j (steinOperator d φ) x) := by
  have h := isWeakDerivative_single_of_contDiff (contDiff_potential_schwartz one_pos φ) j
  have e : (fun x => fderiv ℝ (BesselSpace.potential d 1 φ) x (Rd.basisVec j)) =
      fun x => -rieszTransform d j (steinOperator d φ) x :=
    funext fun x => fderiv_potential_one_schwartz hd j φ x
  rwa [e] at h


/-- **Subgoal** (Theorem 2.6, T4.4c, our own argument; the paper cites [Ste70]):
`R_j f - R_j g = R_j (f - g)` a.e. for `f, g ∈ L^p`, `1 < p` (T2.9p, T2.9k; as T2.10). -/
theorem rieszTransform_sub_ae {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp : 1 < p)
    {f g : Rd d → ℝ} (hf : MemLp f (ENNReal.ofReal p)) (hg : MemLp g (ENNReal.ofReal p)) :
    (fun x => rieszTransform d j f x - rieszTransform d j g x) =ᵐ[volume]
      rieszTransform d j (fun x => f x - g x) := by
  filter_upwards [ae_exists_tendsto_rieszTruncation hd j hp hf,
    ae_exists_tendsto_rieszTruncation hd j hp hg] with x ⟨Lf, hLf⟩ ⟨Lg, hLg⟩
  have hsub := hLf.sub hLg
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
        ∫ z in {z : Rd d | ε ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * f (x - z)) -
      (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
        ∫ z in {z : Rd d | ε ≤ ‖z‖}, Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * g (x - z)) =
      Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
        ∫ z in {z : Rd d | ε ≤ ‖z‖},
          Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1) * (fun y => f y - g y) (x - z) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    obtain ⟨hi1, -⟩ := integrableOn_rieszTruncation_memLp hd j hp hε hf x
    obtain ⟨hi2, -⟩ := integrableOn_rieszTruncation_memLp hd j hp hε hg x
    rw [← mul_sub, ← integral_sub hi1 hi2]
    congr 2 with z
    ring
  have h := hsub.congr' hev
  unfold rieszTransform
  rw [h.limUnder_eq, hLf.limUnder_eq, hLg.limUnder_eq]


/-- **Subgoal** (Theorem 2.6, T4.4d1: for `f ∈ L^p`, `p ≥ 1`, the Stein series
`∑ A_m (g_{2m} ⋆ f)(x)` converges for a.e. `x` (T3.4a, T3.2; as in T3.4b)). -/
theorem ae_summable_stein {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Rd d → ℝ} (hf : MemLp f p) :
    ∀ᵐ x ∂volume, Summable fun m : ℕ =>
      steinCoeff m * BesselSpace.potential d (2 * m) f x := by
  set h : ℕ → Rd d → ℝ := fun m x => steinCoeff m * BesselSpace.potential d (2 * m) f x
    with hh
  have hA : HasSum steinCoeff 1 := hasSum_steinCoeff
  have hnorm : ∀ m, eLpNorm (h m) p volume ≤
      ENNReal.ofReal (steinCoeff m) * eLpNorm f p volume := by
    intro m
    have : h m = steinCoeff m • BesselSpace.potential d (2 * m) f := by
      funext x; simp [h, smul_eq_mul]
    rw [this, eLpNorm_const_smul, Real.enorm_eq_ofReal (steinCoeff_nonneg m)]
    exact mul_le_mul_of_nonneg_left (memLp_potential_two_mul m hp hf).2 zero_le
  have hsumA : ∑' m, ENNReal.ofReal (steinCoeff m) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg steinCoeff_nonneg hA.summable, hA.tsum_eq,
      ENNReal.ofReal_one]
  have htsum : ∑' m, eLpNorm (h m) p volume ≤ eLpNorm f p volume := by
    calc ∑' m, eLpNorm (h m) p volume
        ≤ ∑' m, ENNReal.ofReal (steinCoeff m) * eLpNorm f p volume := ENNReal.tsum_le_tsum hnorm
      _ = eLpNorm f p volume := by rw [ENNReal.tsum_mul_right, hsumA, one_mul]
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top hp
    (htsum.trans_lt hf.eLpNorm_lt_top).ne] with x hx
  exact hx.of_norm


/-- **Subgoal** (Theorem 2.6, T4.4d: `T` is linear a.e. on `L^p`, `p ≥ 1`:
`T f - T g = T (f - g)` a.e. (T1.6a, T4.4d1)). -/
theorem steinOperator_sub_ae {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Rd d → ℝ}
    (hf : MemLp f p) (hg : MemLp g p) :
    (fun x => steinOperator d f x - steinOperator d g x) =ᵐ[volume]
      steinOperator d (fun x => f x - g x) := by
  have hm : ∀ m : ℕ, ∀ᵐ x ∂volume, BesselSpace.potential d (2 * m) f x -
      BesselSpace.potential d (2 * m) g x =
        BesselSpace.potential d (2 * m) (fun y => f y - g y) x := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact Eventually.of_forall fun x => by simp [BesselSpace.potential]
    · exact potential_sub_ae (by positivity) hp hf hg
  filter_upwards [ae_summable_stein hp hf, ae_summable_stein hp hg, ae_all_iff.2 hm]
    with x hsf hsg hx
  simp only [steinOperator]
  rw [show ∀ a b c e : ℝ, a - b - (c - e) = (a - c) - (b - e) from fun _ _ _ _ => by ring,
    ← hsf.tsum_sub hsg]
  congr 1
  refine tsum_congr fun m => ?_
  rw [← mul_sub, hx m]


/-- **Subgoal** (Theorem 2.6, T4.4: for `f ∈ L^p`, `∂_j (g_1 ⋆ f) = -R_j (T f)` weakly (T4.1–
T4.3, T2.9, T3.4)). -/
theorem isWeakDerivative_potential_one {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp : 1 < p)
    {f : Rd d → ℝ} (hf : MemLp f (ENNReal.ofReal p)) :
    IsWeakDerivative (Pi.single j 1) (BesselSpace.potential d 1 f)
      (fun x => -rieszTransform d j (steinOperator d f) x) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  obtain ⟨φ, hφ⟩ := exists_schwartz_tendsto hp.le hf
  obtain ⟨C, hC⟩ := memLp_rieszTransform hd j hp
  have hφm : ∀ n, MemLp (fun x => φ n x) (ENNReal.ofReal p) := fun n => (φ n).memLp _
  have hTf := (eLpNorm_steinOperator_le hp1 hf).1
  have hTφ : ∀ n, MemLp (steinOperator d fun x => φ n x) (ENNReal.ofReal p) :=
    fun n => (eLpNorm_steinOperator_le hp1 (hφm n)).1
  have hpot : MemLp (BesselSpace.potential d 1 f) (ENNReal.ofReal p) := by
    have hle := BesselSpace.eLpNorm_potential_le one_pos hp1 hf
    rw [eLpNorm_besselKernel one_pos, one_mul] at hle
    exact memLp_iff.2 (hle.trans_lt hf.eLpNorm_lt_top)
  refine isWeakDerivative_of_tendsto hp.le
    (u := fun n => BesselSpace.potential d 1 fun x => φ n x)
    (v := fun n x => -rieszTransform d j (steinOperator d fun x => φ n x) x)
    (fun n => isWeakDerivative_potential_one_schwartz hd j (φ n)) hpot
    (hC _ hTf).1.neg ?_ ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφ
      (fun n => zero_le) fun n => ?_
    have e := potential_sub_ae one_pos hp1 (hφm n) hf
    have hle := BesselSpace.eLpNorm_potential_le one_pos hp1 ((hφm n).sub hf)
    rw [eLpNorm_besselKernel one_pos, one_mul] at hle
    exact (eLpNorm_congr_ae e).trans_le hle
  · have h2 : Tendsto (fun n => (2 * (C : ℝ≥0∞)) *
        eLpNorm (fun x => φ n x - f x) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hφ (Or.inr (by finiteness))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun n => zero_le) fun n => ?_
    have e1 : (fun x => -rieszTransform d j (steinOperator d fun x => φ n x) x) -
        (fun x => -rieszTransform d j (steinOperator d f) x) =ᵐ[volume]
        rieszTransform d j (fun x => steinOperator d f x -
          steinOperator d (fun x => φ n x) x) := by
      filter_upwards [rieszTransform_sub_ae hd j hp hTf (hTφ n)] with x hx
      rw [← hx]; simp only [Pi.sub_apply]; ring
    have e2 := steinOperator_sub_ae hp1 hf (hφm n)
    calc eLpNorm ((fun x => -rieszTransform d j (steinOperator d fun x => φ n x) x) -
          (fun x => -rieszTransform d j (steinOperator d f) x)) (ENNReal.ofReal p) volume
        = eLpNorm (rieszTransform d j (fun x => steinOperator d f x -
          steinOperator d (fun x => φ n x) x)) (ENNReal.ofReal p) volume := eLpNorm_congr_ae e1
      _ ≤ C * eLpNorm (fun x => steinOperator d f x -
          steinOperator d (fun x => φ n x) x) (ENNReal.ofReal p) volume :=
          (hC _ (hTf.sub (hTφ n))).2
      _ = C * eLpNorm (steinOperator d fun x => f x - φ n x) (ENNReal.ofReal p) volume := by
          rw [eLpNorm_congr_ae e2]
      _ ≤ C * (2 * eLpNorm (fun x => f x - φ n x) (ENNReal.ofReal p) volume) := by
          gcongr; exact (eLpNorm_steinOperator_le hp1 (hf.sub (hφm n))).2
      _ = 2 * C * eLpNorm (fun x => φ n x - f x) (ENNReal.ofReal p) volume := by
          rw [show (fun x => f x - φ n x) = f - fun x => φ n x from rfl, eLpNorm_sub_comm]
          rw [← mul_assoc, mul_comm (C : ℝ≥0∞) 2]; rfl

/-- **Subgoal** (Theorem 2.6, T4.5a: weak derivatives only see `f` up to a.e. equality: if
`D^α f = g` weakly and `f₁ = f` a.e., then `D^α f₁ = g` weakly). -/
theorem isWeakDerivative_congr_ae_left {d : ℕ} {α : Fin d → ℕ} {f f' g : Rd d → ℝ}
    (h : IsWeakDerivative α f g) (hff' : f' =ᵐ[volume] f) : IsWeakDerivative α f' g := by
  obtain ⟨hf, hg, hi⟩ := h
  refine ⟨hf.congr hff'.symm, hg, fun φ hφ hφc => ?_⟩
  rw [← hi φ hφ hφc]
  refine integral_congr_ae ?_
  filter_upwards [hff'] with x hx
  rw [hx]


/-- **Subgoal** (Theorem 2.6, T4.5: `𝓛^p_1 ⊂ W^{1,p}` with `‖F‖_{W^{1,p}} ≤ C ‖F‖_{𝓛^p_1}`). -/
theorem memW_one_of_bessel {d : ℕ} {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ F : Rd d → ℝ, F ∈ BesselSpace d 1 (ENNReal.ofReal p) →
      MemW 1 (ENNReal.ofReal p) F ∧
        MemW.norm 1 (ENNReal.ofReal p) F ≤ C * BesselSpace.norm 1 (ENNReal.ofReal p) F := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hR : ∀ j : Fin d, ∃ C : ℝ≥0, ∀ f : Rd d → ℝ, MemLp f (ENNReal.ofReal p) →
      MemLp (rieszTransform d j f) (ENNReal.ofReal p) ∧
        eLpNorm (rieszTransform d j f) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume :=
    fun j => memLp_rieszTransform (Fin.pos j) j hp
  choose CR hCR using hR
  set K : ℝ≥0 := 1 + ∑ j, 2 * CR j with hKdef
  have hK1 : (1 : ℝ≥0∞) ≤ K := by rw [hKdef]; push_cast; exact le_self_add
  refine ⟨2 ^ d * K, fun F hF => ?_⟩
  have hpotle : ∀ f : Rd d → ℝ, MemLp f (ENNReal.ofReal p) →
      eLpNorm (BesselSpace.potential d 1 f) (ENNReal.ofReal p) volume ≤
        eLpNorm f (ENNReal.ofReal p) volume := fun f hf => by
    have hle := BesselSpace.eLpNorm_potential_le one_pos hp1 hf
    rwa [eLpNorm_besselKernel one_pos, one_mul] at hle
  -- for each representation `F = g_1 ⋆ f`, the derivatives and their norms
  have key : ∀ f : Rd d → ℝ, MemLp f (ENNReal.ofReal p) →
      F =ᵐ[volume] BesselSpace.potential d 1 f →
      MemLp F (ENNReal.ofReal p) ∧
      (∀ α : Fin d → ℕ, IsWeakDerivative.order α ≤ 1 →
        ∃ g : Rd d → ℝ, IsWeakDerivative α F g ∧ MemLp g (ENNReal.ofReal p) ∧
          eLpNorm g (ENNReal.ofReal p) volume ≤ K * eLpNorm f (ENNReal.ofReal p) volume) := by
    intro f hf hFf
    have hpot : MemLp (BesselSpace.potential d 1 f) (ENNReal.ofReal p) :=
      memLp_iff.2 ((hpotle f hf).trans_lt hf.eLpNorm_lt_top)
    have hFm : MemLp F (ENNReal.ofReal p) := hpot.ae_eq hFf.symm
    have hFl : LocallyIntegrable F := hFm.locallyIntegrable hp1
    refine ⟨hFm, fun α hα => ?_⟩
    rcases IsWeakDerivative.multiIndex_cases α hα with rfl | ⟨j, rfl⟩
    · refine ⟨F, ⟨hFl, hFl, fun φ _ _ => ?_⟩, hFm, ?_⟩
      · simp [IsWeakDerivative.testDeriv_zero, IsWeakDerivative.order]
      · rw [eLpNorm_congr_ae hFf]
        exact (hpotle f hf).trans (le_mul_of_one_le_left zero_le hK1)
    · have hd : 0 < d := Fin.pos j
      obtain ⟨hTm, hTle⟩ := eLpNorm_steinOperator_le hp1 hf
      obtain ⟨hRm, hRle⟩ := hCR j _ hTm
      refine ⟨fun x => -rieszTransform d j (steinOperator d f) x,
        isWeakDerivative_congr_ae_left (isWeakDerivative_potential_one hd j hp hf) hFf,
        hRm.neg, ?_⟩
      have e : (fun x => -rieszTransform d j (steinOperator d f) x) =
          -rieszTransform d j (steinOperator d f) := rfl
      rw [e, eLpNorm_neg]
      calc eLpNorm (rieszTransform d j (steinOperator d f)) (ENNReal.ofReal p) volume
          ≤ CR j * (2 * eLpNorm f (ENNReal.ofReal p) volume) :=
            hRle.trans (mul_le_mul_right hTle _)
        _ = ((2 * CR j : ℝ≥0) : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by
            push_cast; ring
        _ ≤ K * eLpNorm f (ENNReal.ofReal p) volume := by
            gcongr
            rw [hKdef]
            exact le_add_left (Finset.single_le_sum (f := fun j => 2 * CR j)
              (fun _ _ => zero_le) (Finset.mem_univ j))
  obtain ⟨f, hf, hFf⟩ := hF
  have hcard : (MemW.multiIndices d 1).card ≤ 2 ^ d := by
    unfold MemW.multiIndices
    refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    simp
  refine ⟨⟨(key f hf hFf).1, fun α hα => ?_⟩, ?_⟩
  · obtain ⟨g, hg, hgm, -⟩ := (key f hf hFf).2 α hα
    exact ⟨g, hg, hgm⟩
  · have h0 : ((2 ^ d * K : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
      rw [ENNReal.coe_ne_zero]
      exact mul_ne_zero (pow_ne_zero _ two_ne_zero)
        (by rw [hKdef]; exact (add_pos_of_pos_of_nonneg one_pos zero_le).ne')
    rw [BesselSpace.norm, ENNReal.mul_iInf_of_ne h0 ENNReal.coe_ne_top]
    refine le_iInf fun f' => ?_
    rw [ENNReal.mul_iInf_of_ne h0 ENNReal.coe_ne_top]
    refine le_iInf fun hf' => ?_
    rw [ENNReal.mul_iInf_of_ne h0 ENNReal.coe_ne_top]
    refine le_iInf fun hFf' => ?_
    have hterm : ∀ α ∈ MemW.multiIndices d 1,
        (⨅ (g : Rd d → ℝ) (_ : IsWeakDerivative α F g), eLpNorm g (ENNReal.ofReal p) volume) ≤
          K * eLpNorm f' (ENNReal.ofReal p) volume := by
      intro α hα
      have hord : IsWeakDerivative.order α ≤ 1 := (Finset.mem_filter.1 hα).2
      obtain ⟨g, hg, -, hgle⟩ := (key f' hf' hFf').2 α hord
      exact (iInf₂_le g hg).trans hgle
    unfold MemW.norm
    calc ∑ α ∈ MemW.multiIndices d 1,
          ⨅ (g : Rd d → ℝ) (_ : IsWeakDerivative α F g), eLpNorm g (ENNReal.ofReal p) volume
        ≤ (MemW.multiIndices d 1).card • (K * eLpNorm f' (ENNReal.ofReal p) volume) :=
          Finset.sum_le_card_nsmul _ _ _ hterm
      _ ≤ (2 ^ d : ℕ) • (K * eLpNorm f' (ENNReal.ofReal p) volume) := nsmul_le_nsmul_left
          zero_le hcard
      _ = ((2 ^ d * K : ℝ≥0) : ℝ≥0∞) * eLpNorm f' (ENNReal.ofReal p) volume := by
          rw [nsmul_eq_mul]; push_cast; ring

/-! ### T5. `W^{1,p} ⊂ 𝓛^p_1` -/

/-- **Subgoal** (Theorem 2.6, T5.1a: a locally integrable function times the derivative
`∂^α φ` of a smooth compactly supported test function is integrable). -/
theorem integrable_mul_testDeriv {d : ℕ} {f : Rd d → ℝ} (hf : LocallyIntegrable f)
    (α : Fin d → ℕ)
    {φ : Rd d → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    Integrable fun x => f x * IsWeakDerivative.testDeriv α φ x := by
  have hc : Continuous (IsWeakDerivative.testDeriv α φ) := by
    unfold IsWeakDerivative.testDeriv
    exact (ContinuousMultilinearMap.apply ℝ (fun _ => Rd d) ℝ
      (fun k => (IsWeakDerivative.directions α).get k)).continuous.comp
      (hφ.continuous_iteratedFDeriv (by simp))
  have hcs : HasCompactSupport (IsWeakDerivative.testDeriv α φ) := by
    unfold IsWeakDerivative.testDeriv
    exact (hφc.iteratedFDeriv (𝕜 := ℝ) (IsWeakDerivative.directions α).length).comp_left
      (g := fun L : ContinuousMultilinearMap ℝ (fun _ : Fin _ => Rd d) ℝ =>
        L fun k => (IsWeakDerivative.directions α).get k) rfl
  exact hf.integrable_smul_right_of_hasCompactSupport hc hcs


/-- **Subgoal** (Theorem 2.6, T5.1b: weak derivatives are additive: if `∂^α f = g` and
`∂^α f' = g'` weakly then `∂^α (f + f') = g + g'`). -/
theorem isWeakDerivative_add {d : ℕ} {α : Fin d → ℕ} {f f' g g' : Rd d → ℝ}
    (h : IsWeakDerivative α f g) (h' : IsWeakDerivative α f' g') :
    IsWeakDerivative α (f + f') (g + g') := by
  refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, fun φ hφ hφc => ?_⟩
  have hg := (h.2.1.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc)
  have hg' := (h'.2.1.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc)
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (integrable_mul_testDeriv h.1 α hφ hφc) (integrable_mul_testDeriv h'.1 α hφ hφc),
    integral_add (by simpa [smul_eq_mul, mul_comm] using hg)
      (by simpa [smul_eq_mul, mul_comm] using hg'),
    h.2.2 φ hφ hφc, h'.2.2 φ hφ hφc, mul_add]


/-- **Subgoal** (Theorem 2.6, T5.1c: triangle inequality for the `W^{k,p}` (semi)norm, `1 ≤ p`). -/
theorem memW_norm_sub_le {d : ℕ} (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (f g h : Rd d → ℝ) :
    MemW.norm k p (f - h) ≤ MemW.norm k p (f - g) + MemW.norm k p (g - h) := by
  unfold MemW.norm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  simp_rw [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun a ha => le_iInf₂ fun b hb => ?_
  have hab : IsWeakDerivative α (f - h) (a + b) := by
    have := isWeakDerivative_add ha hb
    simpa [sub_add_sub_cancel] using this
  calc (⨅ (c : Rd d → ℝ) (_ : IsWeakDerivative α (f - h) c), eLpNorm c p volume)
      ≤ eLpNorm (a + b) p volume := iInf₂_le (a + b) hab
    _ ≤ eLpNorm a p volume + eLpNorm b p volume := by
        exact eLpNorm_add_le hp


/-- **Subgoal** (Theorem 2.6, T5.1b2: weak derivatives are odd: `D^α(-f) = -D^α f`). -/
theorem isWeakDerivative_neg {d : ℕ} {α : Fin d → ℕ} {f g : Rd d → ℝ}
    (h : IsWeakDerivative α f g) : IsWeakDerivative α (-f) (-g) := by
  refine ⟨h.1.neg, h.2.1.neg, fun φ hφ hφc => ?_⟩
  simp only [Pi.neg_apply, neg_mul, integral_neg, h.2.2 φ hφ hφc, mul_neg]

/-- **Subgoal** (Theorem 2.6, T5.1e.1: `x ↦ ∫ f(y) ψ(x - y) dy` is Mathlib's convolution `f ⋆ ψ`).
-/
theorem mollify_eq_convolution {d : ℕ} (f ψ : Rd d → ℝ) :
    (fun x => ∫ y, f y * ψ (x - y)) =
      convolution f ψ (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  funext x; simp [convolution_def, smul_eq_mul]

/-- **Subgoal** (Theorem 2.6, T5.1e.2: `f ⋆ ψ` is smooth for locally integrable `f` and smooth
compactly supported `ψ`). -/
theorem contDiff_mollify {d : ℕ} {f : Rd d → ℝ} (hf : LocallyIntegrable f) {ψ : Rd d → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ∫ y, f y * ψ (x - y)) := by
  rw [mollify_eq_convolution]
  exact hψc.contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ) hf hψ

/-- **Subgoal** (Theorem 2.6, T5.1e.3: `f ⋆ ψ` has compact support when `f` and `ψ` do). -/
theorem hasCompactSupport_mollify {d : ℕ} {f : Rd d → ℝ} (hfc : HasCompactSupport f)
    {ψ : Rd d → ℝ} (hψc : HasCompactSupport ψ) :
    HasCompactSupport (fun x => ∫ y, f y * ψ (x - y)) := by
  rw [mollify_eq_convolution]
  exact hfc.convolution _ hψc

/-- **Subgoal** (Theorem 2.6, T5.1e.4: `D^0 f = f` weakly for locally integrable `f`). -/
theorem isWeakDerivative_zero_self {d : ℕ} {f : Rd d → ℝ} (hf : LocallyIntegrable f) :
    IsWeakDerivative 0 f f := by
  refine ⟨hf, hf, fun φ _ _ => ?_⟩
  simp [IsWeakDerivative.testDeriv_zero, IsWeakDerivative.order]

/-- **Subgoal** (Theorem 2.6, T5.1e.6: convolution commutes with weak derivatives: `∂_i (f ⋆ ψ) =
(∂_i f) ⋆ ψ` pointwise). -/
theorem fderiv_mollify_single {d : ℕ} {i : Fin d} {f g : Rd d → ℝ}
    (h : IsWeakDerivative (Pi.single i 1) f g) {ψ : Rd d → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) (x : Rd d) :
    fderiv ℝ (fun x => ∫ y, f y * ψ (x - y)) x (Rd.basisVec i) = ∫ y, g y * ψ (x - y) := by
  have hfl : LocallyIntegrable f := h.1
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hD := hψc.hasFDerivAt_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ) hfl hψ1 x
  rw [← mollify_eq_convolution] at hD
  rw [hD.fderiv, convolution_precompR_apply (𝕜 := ℝ) (L := ContinuousLinearMap.lsmul ℝ ℝ) hfl
    (hψc.fderiv (𝕜 := ℝ)) (hψ1.continuous_fderiv one_ne_zero)]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  set φ : Rd d → ℝ := fun y => ψ (x - y) with hφdef
  have hφs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := hψ.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := hψc.comp_homeomorph (Homeomorph.subLeft x)
  have hφd : ∀ y, fderiv ℝ φ y (Rd.basisVec i) = -fderiv ℝ ψ (x - y) (Rd.basisVec i) := by
    intro y
    have h1 : HasFDerivAt (fun y : Rd d => x - y) (-ContinuousLinearMap.id ℝ (Rd d)) y :=
      (hasFDerivAt_id y).const_sub x
    have h2 : HasFDerivAt φ ((fderiv ℝ ψ (x - y)).comp (-ContinuousLinearMap.id ℝ (Rd d))) y :=
      ((hψ1.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp y h1
    rw [h2.fderiv]
    simp
  have hw := h.2.2 φ hφs hφc
  simp only [theorem_2_1_first.testDeriv_single, hφd, IsWeakDerivative.order] at hw
  have hord : ∑ k, (Pi.single i 1 : Fin d → ℕ) k = 1 := by simp
  rw [hord, pow_one] at hw
  have : ∫ y, f y * -fderiv ℝ ψ (x - y) (Rd.basisVec i) =
      -∫ y, f y * fderiv ℝ ψ (x - y) (Rd.basisVec i) := by
    rw [← integral_neg]; simp [mul_neg]
  rw [this] at hw
  linarith

/-- **Subgoal** (Theorem 2.6, T5.1e.7: for `|α| ≤ 1`, `D^α (f ⋆ ψ) = (D^α f) ⋆ ψ` weakly). -/
theorem isWeakDerivative_mollify {d : ℕ} {α : Fin d → ℕ}
    (hα : IsWeakDerivative.order α ≤ 1) {f g : Rd d → ℝ} (h : IsWeakDerivative α f g)
    {ψ : Rd d → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    IsWeakDerivative α (fun x => ∫ y, f y * ψ (x - y)) (fun x => ∫ y, g y * ψ (x - y)) := by
  rcases IsWeakDerivative.multiIndex_cases α hα with rfl | ⟨i, rfl⟩
  · have hfg : g =ᵐ[volume] f :=
      IsWeakDerivative.ae_unique h (isWeakDerivative_zero_self h.1)
    have heq : (fun x => ∫ y, g y * ψ (x - y)) = fun x => ∫ y, f y * ψ (x - y) := by
      funext x
      exact integral_congr_ae (hfg.mono fun y hy => by simp [hy])
    rw [heq]
    exact isWeakDerivative_zero_self (contDiff_mollify h.1 hψ hψc).continuous.locallyIntegrable
  · have heq : (fun x => ∫ y, g y * ψ (x - y)) =
        fun x => fderiv ℝ (fun x => ∫ y, f y * ψ (x - y)) x (Rd.basisVec i) := by
      funext x; rw [fderiv_mollify_single h hψ hψc x]
    rw [heq]
    exact isWeakDerivative_single_of_contDiff
      ((contDiff_mollify h.1 hψ hψc).of_le (by exact_mod_cast le_top)) i

/-- **Subgoal** (Theorem 2.6, T5.1e.8: `f ⋆ ψ = ψ ⋆ f` (change of variables `y ↦ x - y`)). -/
theorem mollify_eq_swap {d : ℕ} (h ψ : Rd d → ℝ) (x : Rd d) :
    ∫ y, h y * ψ (x - y) = (convolution ψ h (ContinuousLinearMap.lsmul ℝ ℝ) volume) x := by
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self (fun y => h y * ψ (x - y)) (μ := volume) x]
  simp [mul_comm]

/-- **Subgoal** (Theorem 2.6, T5.1e.9: mollifiers converge in `L^p` on continuous compactly
supported functions (uniform continuity on a fixed compact set)). -/
theorem tendsto_eLpNorm_mollify_of_continuous {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {h : Rd d → ℝ}
    (hh : Continuous h) (hhc : HasCompactSupport h) {ψ : ℕ → Rd d → ℝ}
    (hψ0 : ∀ n x, 0 ≤ ψ n x) (hψ1 : ∀ n, ∫ x, ψ n x = 1)
    (hψs : ∀ n, Function.support (ψ n) ⊆ Metric.ball 0 (1 / ((n : ℝ) + 1))) :
    Tendsto (fun n => eLpNorm ((fun x => ∫ y, h y * ψ n (x - y)) - h) (ENNReal.ofReal p) volume)
      atTop (𝓝 0) := by
  set K' := Metric.cthickening 1 (tsupport h) with hK'
  have hK'c : IsCompact K' := hhc.isCompact.cthickening
  have hK'm : MeasurableSet K' := Metric.isClosed_cthickening.measurableSet
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp; linarith
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  set V := volume K' ^ (1 / (ENNReal.ofReal p).toReal) with hV
  have hVt : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hK'c.measure_lt_top.ne
  -- pointwise bound for small mesh
  have hpt_bd : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x,
      ‖((fun x => ∫ y, h y * ψ n (x - y)) - h) x‖ ≤ K'.indicator (fun _ => ε) x := by
    intro ε hε
    obtain ⟨δ, hδ, hδh⟩ := Metric.uniformContinuous_iff.1
      (hhc.uniformContinuous_of_continuous hh) ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn x => ?_⟩
    have hR : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hRpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hR1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    by_cases hx : x ∈ K'
    · rw [indicator_of_mem hx]
      have hd := dist_convolution_le (μ := volume) (x₀ := x) (z₀ := h x) hε.le (hψs n)
        (hψ0 n) (hψ1 n) hh.aestronglyMeasurable fun y hy => by
          exact (hδh (lt_of_lt_of_le (Metric.mem_ball.1 hy) (hR.trans hN.le))).le
      rw [← mollify_eq_swap] at hd
      simpa [Real.dist_eq] using hd
    · rw [indicator_of_notMem hx]
      have hx0 : h x = 0 := image_eq_zero_of_notMem_tsupport fun hx' =>
        hx (Metric.self_subset_cthickening _ hx')
      have hI : ∫ y, h y * ψ n (x - y) = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : ψ n (x - y) = 0
        · simp [hy]
        · have hxy : dist x y < 1 := by
            have := hψs n hy
            rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm] at this
            exact this.trans_le hR1
          have : y ∉ tsupport h := fun hy' => hx
            (Metric.mem_cthickening_of_dist_le x y 1 _ hy' hxy.le)
          simp [image_eq_zero_of_notMem_tsupport this]
      simp [hI, hx0]
  -- the bound `ε V` tends to `0`
  have hB : Tendsto (fun ε : ℝ => ENNReal.ofReal ε * V) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id (x := 𝓝 (0 : ℝ)))))
    simpa using ENNReal.Tendsto.mul_const this (Or.inr hVt)
  have hmeas : ∀ n, AEStronglyMeasurable ((fun x => ∫ y, h y * ψ n (x - y)) - h) volume := by
    intro n
    refine (Continuous.sub ?_ hh).aestronglyMeasurable
    rw [mollify_eq_convolution]
    exact hhc.continuous_convolution_left _ hh
      (integrable_of_integral_eq_one (hψ1 n)).locallyIntegrable
  rw [ENNReal.tendsto_atTop_zero]
  intro η hη
  obtain ⟨ε, hεη, hε⟩ := ((hB.eventually (gt_mem_nhds hη)).and self_mem_nhdsWithin).exists
  obtain ⟨N, hN⟩ := hpt_bd ε hε
  refine ⟨N, fun n hn => ?_⟩
  calc eLpNorm ((fun x => ∫ y, h y * ψ n (x - y)) - h) (ENNReal.ofReal p) volume
      ≤ eLpNorm (K'.indicator fun _ => ε) (ENNReal.ofReal p) volume :=
        eLpNorm_mono (hmeas n) fun x =>
          (hN n hn x).trans (le_abs_self _) |>.trans_eq (Real.norm_eq_abs _).symm
    _ = ENNReal.ofReal ε * V := by
        rw [eLpNorm_indicator_const hK'm.nullMeasurableSet hp0 hpt, hV,
          Real.enorm_of_nonneg hε.le]
    _ ≤ η := hεη.le

/-- **Subgoal** (Theorem 2.6, T5.1e.10: `y ↦ f(y) ψ(x - y)` is integrable for locally integrable `f`
and continuous compactly supported `ψ`). -/
theorem integrable_mul_shift {d : ℕ} {h : Rd d → ℝ} (hh : LocallyIntegrable h) {ψ : Rd d → ℝ}
    (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ) (x : Rd d) :
    Integrable fun y => h y * ψ (x - y) := by
  have := hh.integrable_smul_right_of_hasCompactSupport
    (hψc.comp (continuous_const.sub continuous_id)) (hψcs.comp_homeomorph (Homeomorph.subLeft x))
  simpa [smul_eq_mul] using this

/-- **Subgoal** (Theorem 2.6, T5.1e.11: Jensen: `|(f ⋆ ψ)(x)|^p ≤ (|f|^p ⋆ ψ)(x)` for a continuous
probability density `ψ`, `p ≥ 1`). -/
theorem enorm_mollify_rpow_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {h : Rd d → ℝ}
    (hh : AEStronglyMeasurable h volume) {ψ : Rd d → ℝ} (hψ0 : ∀ x, 0 ≤ ψ x)
    (hψc : Continuous ψ) (hψi : Integrable ψ) (hψ1 : ∫ x, ψ x = 1) (x : Rd d) :
    ‖∫ y, h y * ψ (x - y)‖ₑ ^ p ≤ ∫⁻ y, ‖h y‖ₑ ^ p * ENNReal.ofReal (ψ (x - y)) := by
  set w : Rd d → ℝ≥0∞ := fun y => ENNReal.ofReal (ψ (x - y)) with hw
  have hwm : Measurable w :=
    ENNReal.measurable_ofReal.comp (hψc.comp (continuous_const.sub continuous_id)).measurable
  have hw1 : ∫⁻ y, w y = 1 := by
    have hi : Integrable fun y => ψ (x - y) := hψi.comp_sub_left x
    rw [hw, ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun y => hψ0 _),
      integral_sub_left_eq_self (fun y => ψ y) (μ := volume) x, hψ1, ENNReal.ofReal_one]
  set ν := volume.withDensity w with hνdef
  have : IsProbabilityMeasure ν := ⟨by simp [ν, withDensity_apply _ MeasurableSet.univ, hw1]⟩
  have hν : ∀ g : Rd d → ℝ≥0∞, ∫⁻ y, g y ∂ν = ∫⁻ y, w y * g y := fun g => by
    rw [hνdef, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hwm
      (Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
    rfl
  have hJ := eLpNorm'_le_eLpNorm'_of_exponent_le one_pos hp ν
    (hh.mono_ac (withDensity_absolutelyContinuous _ _))
  simp only [eLpNorm', ENNReal.rpow_one, one_div, inv_one] at hJ
  have h1 : ‖∫ y, h y * ψ (x - y)‖ₑ ≤ ∫⁻ y, ‖h y‖ₑ ∂ν := by
    rw [hν]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun y => ?_))
    rw [enorm_mul, Real.enorm_of_nonneg (hψ0 _), mul_comm]
  calc ‖∫ y, h y * ψ (x - y)‖ₑ ^ p ≤ (∫⁻ y, ‖h y‖ₑ ∂ν) ^ p :=
        ENNReal.rpow_le_rpow h1 (by linarith)
    _ ≤ ((∫⁻ y, ‖h y‖ₑ ^ p ∂ν) ^ p⁻¹) ^ p := ENNReal.rpow_le_rpow hJ (by linarith)
    _ = ∫⁻ y, ‖h y‖ₑ ^ p ∂ν := by
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by linarith), ENNReal.rpow_one]
    _ = _ := by rw [hν]; exact lintegral_congr fun y => mul_comm _ _

/-- **Subgoal** (Theorem 2.6, T5.1e.12: Tonelli: `∫∫ F(y) ψ(x - y) dy dx = ∫ F` when `∫ ψ = 1`). -/
theorem lintegral_lintegral_mul_shift {d : ℕ} {F : Rd d → ℝ≥0∞} (hF : AEMeasurable F volume)
    {ψ : Rd d → ℝ} (hψ0 : ∀ x, 0 ≤ ψ x) (hψc : Continuous ψ) (hψi : Integrable ψ)
    (hψ1 : ∫ x, ψ x = 1) :
    ∫⁻ x, ∫⁻ y, F y * ENNReal.ofReal (ψ (x - y)) = ∫⁻ y, F y := by
  have hψm : Measurable fun z : Rd d => ENNReal.ofReal (ψ z) :=
    ENNReal.measurable_ofReal.comp hψc.measurable
  have hm : AEMeasurable (Function.uncurry fun x y : Rd d => F y * ENNReal.ofReal (ψ (x - y)))
      (volume.prod volume) := by
    have h1 : AEMeasurable (fun q : Rd d × Rd d => F q.2) (volume.prod volume) :=
      hF.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have h2 : Measurable fun q : Rd d × Rd d => ENNReal.ofReal (ψ (q.1 - q.2)) :=
      hψm.comp (measurable_fst.sub measurable_snd)
    exact h1.mul h2.aemeasurable
  rw [lintegral_lintegral_swap hm]
  have hone : ∫⁻ z, ENNReal.ofReal (ψ z) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hψi (Eventually.of_forall hψ0), hψ1,
      ENNReal.ofReal_one]
  refine lintegral_congr fun y => ?_
  rw [lintegral_const_mul (F y) (f := fun x => ENNReal.ofReal (ψ (x - y)))
      (hψm.comp (measurable_id.sub_const y)),
    lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (ψ z)) y, hone, mul_one]

/-- **Subgoal** (Theorem 2.6, T5.1e.13: Young's inequality for a probability density: `‖f ⋆ ψ‖_p ≤
‖f‖_p`). -/
theorem eLpNorm_mollify_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {h : Rd d → ℝ}
    (hh : MemLp h (ENNReal.ofReal p)) {ψ : Rd d → ℝ} (hψ0 : ∀ x, 0 ≤ ψ x)
    (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ) (hψ1 : ∫ x, ψ x = 1) :
    eLpNorm (fun x => ∫ y, h y * ψ (x - y)) (ENNReal.ofReal p) volume ≤
      eLpNorm h (ENNReal.ofReal p) volume := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp; linarith
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hψi : Integrable ψ := hψc.integrable_of_hasCompactSupport hψcs
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hcm : AEStronglyMeasurable (fun x => ∫ y, h y * ψ (x - y)) volume := by
    rw [mollify_eq_convolution]
    exact (hψcs.continuous_convolution_right _ (hh.locallyIntegrable hp') hψc).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top hcm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top hh.aestronglyMeasurable, hpr]
  refine ENNReal.rpow_le_rpow ?_ (by have : 0 < p := by linarith
                                     positivity)
  calc ∫⁻ x, ‖∫ y, h y * ψ (x - y)‖ₑ ^ p
      ≤ ∫⁻ x, ∫⁻ y, ‖h y‖ₑ ^ p * ENNReal.ofReal (ψ (x - y)) :=
        lintegral_mono fun x => enorm_mollify_rpow_le hp hh.aestronglyMeasurable hψ0 hψc hψi hψ1 x
    _ = ∫⁻ y, ‖h y‖ₑ ^ p :=
        lintegral_lintegral_mul_shift (hh.aestronglyMeasurable.aemeasurable.enorm.pow_const p)
          hψ0 hψc hψi hψ1

/-- **Subgoal** (Theorem 2.6, T5.1e.14: `L^p` convergence of mollifiers: `‖f ⋆ ψ_n - f‖_p → 0`, `1 ≤
p < ∞` (T5.1e.9, T5.1e.13 and density of `C_c` in `L^p`)). -/
theorem tendsto_eLpNorm_mollify {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {h : Rd d → ℝ}
    (hh : MemLp h (ENNReal.ofReal p)) {ψ : ℕ → Rd d → ℝ} (hψ0 : ∀ n x, 0 ≤ ψ n x)
    (hψc : ∀ n, Continuous (ψ n)) (hψcs : ∀ n, HasCompactSupport (ψ n))
    (hψ1 : ∀ n, ∫ x, ψ n x = 1)
    (hψs : ∀ n, Function.support (ψ n) ⊆ Metric.ball 0 (1 / ((n : ℝ) + 1))) :
    Tendsto (fun n => eLpNorm ((fun x => ∫ y, h y * ψ n (x - y)) - h) (ENNReal.ofReal p) volume)
      atTop (𝓝 0) := by
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hε3 : ε / 3 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hε.ne', by norm_num⟩
  obtain ⟨c, hcc, hhc, hcont, hcm⟩ :=
    hh.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofReal_ne_top hε3
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1
    (tendsto_eLpNorm_mollify_of_continuous hp hcont hcc hψ0 hψ1 hψs) (ε / 3)
    (pos_iff_ne_zero.2 hε3)
  refine ⟨N, fun n hn => ?_⟩
  have hhl := hh.locallyIntegrable hp'
  have hcl := hcm.locallyIntegrable hp'
  have hdec : (fun x => ∫ y, h y * ψ n (x - y)) - h =
      (fun x => ∫ y, (h - c) y * ψ n (x - y)) +
        ((fun x => ∫ y, c y * ψ n (x - y)) - c) + (c - h) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, sub_mul]
    rw [integral_sub (integrable_mul_shift hhl (hψc n) (hψcs n) x)
      (integrable_mul_shift hcl (hψc n) (hψcs n) x)]
    ring
  rw [hdec]
  calc _ ≤ eLpNorm (fun x => ∫ y, (h - c) y * ψ n (x - y)) (ENNReal.ofReal p) volume +
          eLpNorm ((fun x => ∫ y, c y * ψ n (x - y)) - c) (ENNReal.ofReal p) volume +
          eLpNorm (c - h) (ENNReal.ofReal p) volume :=
        (eLpNorm_add_le hp').trans (add_le_add (eLpNorm_add_le hp') le_rfl)
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        refine add_le_add (add_le_add ?_ (hN n hn)) ?_
        · exact (eLpNorm_mollify_le hp (hh.sub hcm) (hψ0 n) (hψc n) (hψcs n) (hψ1 n)).trans hhc
        · rw [eLpNorm_sub_comm]; exact hhc
    _ = ε := ENNReal.add_thirds ε

/-- **Subgoal** (Theorem 2.6, T5.1d.1: a locally integrable function times a continuous compactly
supported one is integrable). -/
theorem integrable_mul_of_hasCompactSupport {d : ℕ} {f k : Rd d → ℝ} (hf : LocallyIntegrable f)
    (hk : Continuous k) (hkc : HasCompactSupport k) : Integrable fun x => f x * k x :=
  hf.integrable_smul_right_of_hasCompactSupport hk hkc

/-- **Subgoal** (Theorem 2.6, T5.1d.2: Leibniz rule for weak derivatives times a smooth function:
`∂_i (η f) = η ∂_i f + (∂_i η) f`). -/
theorem isWeakDerivative_smooth_mul_single {d : ℕ} {i : Fin d} {f g : Rd d → ℝ}
    (h : IsWeakDerivative (Pi.single i 1) f g) {η : Rd d → ℝ}
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) :
    IsWeakDerivative (Pi.single i 1) (fun x => η x * f x)
      (fun x => η x * g x + fderiv ℝ η x (Rd.basisVec i) * f x) := by
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
  have hηd : Continuous fun x => fderiv ℝ η x (Rd.basisVec i) :=
    (hη1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine ⟨h.1.continuous_mul hη.continuous,
    (h.2.1.continuous_mul hη.continuous).add (h.1.continuous_mul hηd), fun φ hφ hφc => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hφd : Continuous fun x => fderiv ℝ φ x (Rd.basisVec i) :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφdc : HasCompactSupport fun x => fderiv ℝ φ x (Rd.basisVec i) :=
    (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Rd d →L[ℝ] ℝ => L (Rd.basisVec i)) (by simp)
  have hord : IsWeakDerivative.order (Pi.single i 1 : Fin d → ℕ) = 1 := by
    simp [IsWeakDerivative.order]
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => η x * φ x) := hη.mul hφ
  have hψc : HasCompactSupport (fun x => η x * φ x) := hφc.mul_left
  have hw := h.2.2 _ hψ hψc
  have hder : ∀ x, fderiv ℝ (fun x => η x * φ x) x (Rd.basisVec i) =
      fderiv ℝ η x (Rd.basisVec i) * φ x + η x * fderiv ℝ φ x (Rd.basisVec i) := by
    intro x
    rw [fderiv_fun_mul (hη1.differentiable one_ne_zero x) (hφ1.differentiable one_ne_zero x)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hord, pow_one, neg_one_mul] at hw ⊢
  simp only [theorem_2_1_first.testDeriv_single, hder] at hw ⊢
  have i1 : Integrable fun x => f x * (fderiv ℝ η x (Rd.basisVec i) * φ x) :=
    integrable_mul_of_hasCompactSupport h.1 (hηd.mul hφ.continuous) hφc.mul_left
  have i2 : Integrable fun x => f x * (η x * fderiv ℝ φ x (Rd.basisVec i)) :=
    integrable_mul_of_hasCompactSupport h.1 (hη.continuous.mul hφd) hφdc.mul_left
  have i3 : Integrable fun x => g x * (η x * φ x) :=
    integrable_mul_of_hasCompactSupport h.2.1 (hη.continuous.mul hφ.continuous) hφc.mul_left
  simp only [mul_add] at hw
  rw [integral_add i1 i2] at hw
  have e1 : ∫ x, η x * f x * fderiv ℝ φ x (Rd.basisVec i) =
      ∫ x, f x * (η x * fderiv ℝ φ x (Rd.basisVec i)) :=
    integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have e2 : ∫ x, (η x * g x + fderiv ℝ η x (Rd.basisVec i) * f x) * φ x =
      (∫ x, g x * (η x * φ x)) + ∫ x, f x * (fderiv ℝ η x (Rd.basisVec i) * φ x) := by
    calc ∫ x, (η x * g x + fderiv ℝ η x (Rd.basisVec i) * f x) * φ x
        = ∫ x, (g x * (η x * φ x) + f x * (fderiv ℝ η x (Rd.basisVec i) * φ x)) :=
          integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
      _ = _ := integral_add i3 i1
  rw [e1, e2]
  linarith

/-- **Subgoal** (Theorem 2.6, T5.1d.3: smooth cutoffs `η_n = χ(·/(n+1))`, `0 ≤ η_n ≤ 1`, `η_n = 1`
on `B(0, n+1)`, `|∇η_n| ≤ C/(n+1)`). -/
theorem exists_cutoff_seq {d : ℕ} : ∃ η : ℕ → Rd d → ℝ,
    (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (η n)) ∧ (∀ n, HasCompactSupport (η n)) ∧
      (∀ n x, 0 ≤ η n x ∧ η n x ≤ 1) ∧ (∀ x, ∀ᶠ n in atTop, η n x = 1) ∧
        ∃ C : ℝ, ∀ n x (v : Rd d), ‖v‖ ≤ 1 → |fderiv ℝ (η n) x v| ≤ C / ((n : ℝ) + 1) := by
  let χ : ContDiffBump (0 : Rd d) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := χ.contDiff
  have hχ1 : ContDiff ℝ 1 χ := χ.contDiff
  obtain ⟨C, hC⟩ := (hχ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨fun n x => χ (((n : ℝ) + 1)⁻¹ • x), fun n => hχ.comp (contDiff_const_smul _),
    fun n => ?_, fun n x => ⟨χ.nonneg, χ.le_one⟩, fun x => ?_, C, fun n x v hv => ?_⟩
  · have hpos : ((n : ℝ) + 1)⁻¹ ≠ 0 := by positivity
    exact χ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero _ hpos)
  · obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
    show ‖x‖ ≤ ((n : ℝ) + 1) * 1
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    show |fderiv ℝ (fun x => χ (((n : ℝ) + 1)⁻¹ • x)) x v| ≤ _
    rw [fderiv_comp_smul]
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hpos, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ hpos.le
    calc |fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x) v| = ‖fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x) v‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * 1 := mul_le_mul (hC _) hv (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
      _ = C := mul_one C

/-- **Subgoal** (Theorem 2.6, T5.1d.4: convergence of the cutoff: `‖η_n f - f‖_p → 0` (dominated
convergence)). -/
theorem tendsto_eLpNorm_mul_sub_self {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {f : Rd d → ℝ}
    (hf : MemLp f (ENNReal.ofReal p)) {η : ℕ → Rd d → ℝ} (hη : ∀ n, Continuous (η n))
    (hη01 : ∀ n x, 0 ≤ η n x ∧ η n x ≤ 1) (hη1 : ∀ x, ∀ᶠ n in atTop, η n x = 1) :
    Tendsto (fun n => eLpNorm ((fun x => η n x * f x) - f) (ENNReal.ofReal p) volume)
      atTop (𝓝 0) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp; linarith
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hm : ∀ n, AEStronglyMeasurable ((fun x => η n x * f x) - f) volume := fun n =>
    ((hη n).aestronglyMeasurable.mul hf.aestronglyMeasurable).sub hf.aestronglyMeasurable
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top (hm _), hpr]
  have hlim : Tendsto (fun n => ∫⁻ x, ‖((fun x => η n x * f x) - f) x‖ₑ ^ p) atTop (𝓝 0) := by
    have hfin : ∫⁻ x, ‖f x‖ₑ ^ p ≠ ⊤ := by
      have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 ENNReal.ofReal_ne_top
        hf.eLpNorm_lt_top
      rw [hpr] at this
      exact this.ne
    have := tendsto_lintegral_of_dominated_convergence' (fun x => ‖f x‖ₑ ^ p)
      (F := fun n x => ‖((fun x => η n x * f x) - f) x‖ₑ ^ p) (f := fun _ => 0)
      (fun n => (hm n).aemeasurable.enorm.pow_const p)
      (fun n => Eventually.of_forall fun x => by
        refine ENNReal.rpow_le_rpow ?_ (by linarith)
        rw [enorm_le_iff_norm_le]
        have h1 : ((fun x => η n x * f x) - f) x = (η n x - 1) * f x := by simp; ring
        rw [h1, norm_mul]
        have : ‖η n x - 1‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hη01 n x]
        calc ‖η n x - 1‖ * ‖f x‖ ≤ 1 * ‖f x‖ :=
              mul_le_mul_of_nonneg_right this (norm_nonneg _)
          _ = ‖f x‖ := one_mul _)
      hfin
      (Eventually.of_forall fun x => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hη1 x] with n hn
        simp [hn, ENNReal.zero_rpow_of_pos (show 0 < p by linarith)])
    simpa using this
  have hp1 : 0 < 1 / p := div_pos one_pos (by linarith)
  have := ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0).comp hlim
  rwa [ENNReal.zero_rpow_of_pos hp1] at this

/-- **Subgoal** (Theorem 2.6, T5.1d.5: `‖k_n f‖_p → 0` when `sup |k_n| → 0` (gradient-of-cutoff
term)). -/
theorem tendsto_eLpNorm_mul_of_le {d : ℕ} {p : ℝ} {f : Rd d → ℝ}
    (hf : MemLp f (ENNReal.ofReal p)) {k : ℕ → Rd d → ℝ} (hk : ∀ n, Continuous (k n))
    {c : ℕ → ℝ} (hkc : ∀ n x, |k n x| ≤ c n) (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => k n x * f x) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  have hb : ∀ n, eLpNorm (fun x => k n x * f x) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (c n) * eLpNorm f (ENNReal.ofReal p) volume := fun n =>
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hk n).aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        show ‖k n x * f x‖ ≤ _
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hkc n x) (norm_nonneg _)) _
  have hlim : Tendsto (fun n => ENNReal.ofReal (c n) * eLpNorm f (ENNReal.ofReal p) volume)
      atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hc) (Or.inr hf.eLpNorm_lt_top.ne)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le) hb

/-- **Subgoal** (Theorem 2.6, T5.1d: cutoff step: compactly supported `W^{1,p}` functions are
dense in `W^{1,p}`, `1 ≤ p < ∞` (multiply by `χ(·/R)`, `R → ∞`)). -/
theorem exists_compactSupport_tendsto_memW {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {F : Rd d → ℝ}
    (hF : MemW 1 (ENNReal.ofReal p) F) :
    ∃ G : ℕ → Rd d → ℝ, (∀ n, MemW 1 (ENNReal.ofReal p) (G n) ∧ HasCompactSupport (G n)) ∧
      Tendsto (fun n => MemW.norm 1 (ENNReal.ofReal p) (G n - F)) atTop (𝓝 0) := by
  obtain ⟨η, hηs, hηc, hη01, hη1, C, hC⟩ := exists_cutoff_seq (d := d)
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hFl : LocallyIntegrable F := hF.1.locallyIntegrable hp'
  have hbv : ∀ i : Fin d, ‖Rd.basisVec (d := d) i‖ ≤ 1 := fun i => by simp [Rd.basisVec]
  have hdb : ∀ n x (i : Fin d), |fderiv ℝ (η n) x (Rd.basisVec i)| ≤ C / ((n : ℝ) + 1) :=
    fun n x i => hC n x _ (hbv i)
  have hc0 : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hmemη : ∀ {u : Rd d → ℝ}, MemLp u (ENNReal.ofReal p) → ∀ n,
      MemLp (fun x => η n x * u x) (ENNReal.ofReal p) := fun {u} hu n =>
    hu.of_le_mul (c := 1) ((hηs n).continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hη01 n x).1]
        nlinarith [(hη01 n x).2, norm_nonneg (u x)])
  have hηd : ∀ n (i : Fin d), Continuous fun x => fderiv ℝ (η n) x (Rd.basisVec i) :=
    fun n i => ((((hηs n).of_le (by exact_mod_cast le_top)) : ContDiff ℝ 1 (η n)).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  have hmemd : ∀ {u : Rd d → ℝ}, MemLp u (ENNReal.ofReal p) → ∀ n (i : Fin d),
      MemLp (fun x => fderiv ℝ (η n) x (Rd.basisVec i) * u x) (ENNReal.ofReal p) :=
    fun {u} hu n i => hu.of_le_mul (c := C / ((n : ℝ) + 1))
      ((hηd n i).aestronglyMeasurable.mul hu.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hdb n x i) (norm_nonneg _))
  choose! g hg hgp using fun α (hα : IsWeakDerivative.order α ≤ 1) => hF.2 α hα
  have hmi : ∀ α ∈ MemW.multiIndices d 1, IsWeakDerivative.order α ≤ 1 :=
    fun α hα => (Finset.mem_filter.1 hα).2
  refine ⟨fun n x => η n x * F x, fun n => ⟨⟨hmemη hF.1 n, fun α hα => ?_⟩, (hηc n).mul_right⟩,
    ?_⟩
  · rcases IsWeakDerivative.multiIndex_cases α hα with rfl | ⟨i, rfl⟩
    · exact ⟨_, isWeakDerivative_zero_self (hFl.continuous_mul (hηs n).continuous),
        hmemη hF.1 n⟩
    · exact ⟨_, isWeakDerivative_smooth_mul_single (hg _ hα) (hηs n),
        (hmemη (hgp _ hα) n).add (hmemd hF.1 n i)⟩
  · unfold MemW.norm
    rw [show (0 : ℝ≥0∞) = ∑ _α ∈ MemW.multiIndices d 1, (0 : ℝ≥0∞) by simp]
    refine tendsto_finsetSum _ fun α hα => ?_
    rcases IsWeakDerivative.multiIndex_cases α (hmi α hα) with rfl | ⟨i, rfl⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_eLpNorm_mul_sub_self hp hF.1 (fun n => (hηs n).continuous) hη01 hη1)
        (fun n => zero_le) fun n => ?_
      have hl : LocallyIntegrable ((fun x => η n x * F x) - F) :=
        (hFl.continuous_mul (hηs n).continuous).sub hFl
      exact iInf₂_le _ (isWeakDerivative_zero_self hl)
    · have hα1 : IsWeakDerivative.order (Pi.single i 1 : Fin d → ℕ) ≤ 1 := hmi _ hα
      have hlim := (tendsto_eLpNorm_mul_sub_self hp (hgp _ hα1) (fun n => (hηs n).continuous)
        hη01 hη1).add (tendsto_eLpNorm_mul_of_le hF.1 (hηd · i) (fun n x => hdb n x i) hc0)
      rw [add_zero] at hlim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun n => zero_le) fun n => ?_
      have hd := isWeakDerivative_add (isWeakDerivative_smooth_mul_single (hg _ hα1) (hηs n))
        (isWeakDerivative_neg (hg _ hα1))
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at hd
      refine (iInf₂_le _ hd).trans ?_
      have heq : ((fun x => η n x * g (Pi.single i 1) x +
            fderiv ℝ (η n) x (Rd.basisVec i) * F x) - g (Pi.single i 1)) =
          ((fun x => η n x * g (Pi.single i 1) x) - g (Pi.single i 1)) +
            fun x => fderiv ℝ (η n) x (Rd.basisVec i) * F x := by
        funext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
      rw [heq]
      exact eLpNorm_add_le hp'

/-- **Subgoal** (Theorem 2.6, T5.1e: mollification step: a compactly supported `W^{1,p}`
function is a `W^{1,p}`-limit of smooth compactly supported functions `ρ_ε ⋆ F`, `1 ≤ p < ∞`). -/
theorem exists_smooth_tendsto_memW_of_hasCompactSupport {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {F : Rd d → ℝ} (hF : MemW 1 (ENNReal.ofReal p) F) (hFc : HasCompactSupport F) :
    ∃ φ : ℕ → Rd d → ℝ, (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ n) ∧
        HasCompactSupport (φ n)) ∧
      Tendsto (fun n => MemW.norm 1 (ENNReal.ofReal p) (φ n - F)) atTop (𝓝 0) := by
  obtain ⟨ψ, hψs, hψc, hψ0, hψ1, hψb⟩ := theorem_2_1_first.exists_mollifier (d := d)
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hFl : LocallyIntegrable F := hF.1.locallyIntegrable hp'
  refine ⟨fun n x => ∫ y, F y * ψ n (x - y),
    fun n => ⟨contDiff_mollify hFl (hψs n) (hψc n), hasCompactSupport_mollify hFc (hψc n)⟩, ?_⟩
  have hmi : ∀ α ∈ MemW.multiIndices d 1, IsWeakDerivative.order α ≤ 1 :=
    fun α hα => (Finset.mem_filter.1 hα).2
  choose! g hg hgp using fun α (hα : IsWeakDerivative.order α ≤ 1) => hF.2 α hα
  have hbound : ∀ n, MemW.norm 1 (ENNReal.ofReal p) ((fun x => ∫ y, F y * ψ n (x - y)) - F) ≤
      ∑ α ∈ MemW.multiIndices d 1,
        eLpNorm ((fun x => ∫ y, g α y * ψ n (x - y)) - g α) (ENNReal.ofReal p) volume := by
    intro n
    unfold MemW.norm
    refine Finset.sum_le_sum fun α hα => ?_
    have hd := isWeakDerivative_add
      (isWeakDerivative_mollify (hmi α hα) (hg α (hmi α hα)) (hψs n) (hψc n))
      (isWeakDerivative_neg (hg α (hmi α hα)))
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at hd
    exact iInf₂_le _ hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => zero_le) hbound
  rw [show (0 : ℝ≥0∞) = ∑ _α ∈ MemW.multiIndices d 1, (0 : ℝ≥0∞) by simp]
  exact tendsto_finsetSum _ fun α hα => tendsto_eLpNorm_mollify hp (hgp α (hmi α hα)) hψ0
    (fun n => (hψs n).continuous) hψc hψ1 hψb

/-- **Subgoal** (Theorem 2.6, T5.1: smooth compactly supported functions are dense in
`W^{1,p}`, `1 ≤ p < ∞` (cutoff and mollification)). -/
theorem exists_smooth_tendsto_memW {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {F : Rd d → ℝ}
    (hF : MemW 1 (ENNReal.ofReal p) F) :
    ∃ φ : ℕ → Rd d → ℝ, (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ n) ∧
        HasCompactSupport (φ n)) ∧
      Tendsto (fun n => MemW.norm 1 (ENNReal.ofReal p) (φ n - F)) atTop (𝓝 0) := by
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  obtain ⟨G, hG, hGF⟩ := exists_compactSupport_tendsto_memW hp hF
  have hstep : ∀ n : ℕ, ∃ ψ : Rd d → ℝ, (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
      HasCompactSupport ψ) ∧ MemW.norm 1 (ENNReal.ofReal p) (ψ - G n) ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    obtain ⟨φ, hφ, hφG⟩ := exists_smooth_tendsto_memW_of_hasCompactSupport hp (hG n).1 (hG n).2
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1 hφG) ((n : ℝ≥0∞) + 1)⁻¹ (by simp)
    exact ⟨φ N, hφ N, hN N le_rfl⟩
  choose ψ hψ hψG using hstep
  refine ⟨ψ, hψ, ?_⟩
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹ + MemW.norm 1 (ENNReal.ofReal p) (G n - F))
      atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).add hGF
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le) ?_
  intro n
  calc MemW.norm 1 (ENNReal.ofReal p) (ψ n - F)
      ≤ MemW.norm 1 (ENNReal.ofReal p) (ψ n - G n) + MemW.norm 1 (ENNReal.ofReal p) (G n - F) :=
        memW_norm_sub_le 1 hp' _ _ _
    _ ≤ _ := add_le_add_left (hψG n) _

/-- **Subgoal** (Theorem 2.6, T5.2a, our own argument; the paper cites [Ste70]): for Schwartz
`φ`, `R_j T (∂_j φ) = -g_1 ⋆ ∂_j² φ` pointwise (T4.1 and T4.1k applied to `∂_j φ`). -/
theorem rieszTransform_steinOperator_fderiv_eq {d : ℕ} (hd : 0 < d) (j : Fin d)
    (φ : SchwartzMap (Rd d) ℝ) (x : Rd d) :
    rieszTransform d j (steinOperator d fun y => fderiv ℝ φ y (Rd.basisVec j)) x =
      -BesselSpace.potential d 1 (fun z =>
        fderiv ℝ (fun y => fderiv ℝ φ y (Rd.basisVec j)) z (Rd.basisVec j)) x := by
  set h : SchwartzMap (Rd d) ℝ := LineDeriv.lineDerivOp (Rd.basisVec j) φ with hhdef
  have hh : (fun z => fderiv ℝ φ z (Rd.basisVec j)) = ⇑h := by
    funext z; rw [hhdef, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [hh]
  have h1 := fderiv_potential_one_schwartz hd j h x
  rw [fderiv_potential_schwartz one_pos j h x] at h1
  linarith


/-- **Subgoal** (Theorem 2.6, T5.2b: for `α > 0` and Schwartz `ψ, φ_j`,
`g_α ⋆ ψ - ∑_j g_α ⋆ φ_j = g_α ⋆ (ψ - ∑_j φ_j)` pointwise (linearity of the integral)). -/
theorem potential_sub_sum_schwartz {d : ℕ} {α : ℝ} (hα : 0 < α) (ψ : SchwartzMap (Rd d) ℝ)
    (φ : Fin d → SchwartzMap (Rd d) ℝ) (x : Rd d) :
    BesselSpace.potential d α ψ x - ∑ j, BesselSpace.potential d α (φ j) x =
      BesselSpace.potential d α (fun y => ψ y - ∑ j, φ j y) x := by
  have hK : Integrable fun y => besselKernel d α (x - y) :=
    (besselKernel.integrable hα).comp_sub_left x
  have hI : ∀ g : SchwartzMap (Rd d) ℝ, Integrable fun y => besselKernel d α (x - y) * g y :=
    fun g => by
      obtain ⟨C, hC⟩ := g.toBoundedContinuousFunction.isBounded_range.exists_norm_le
      exact hK.mul_bdd (c := C) g.continuous.aestronglyMeasurable
        (Eventually.of_forall fun y => hC _ ⟨y, rfl⟩)
  simp only [BesselSpace.potential, hα.ne', ite_false]
  rw [← integral_finsetSum _ fun j _ => hI (φ j), ← integral_sub (hI ψ)
    (integrable_finsetSum _ fun j _ => hI (φ j))]
  congr 1 with y
  rw [mul_sub, Finset.mul_sum]


/-- **Subgoal** (Theorem 2.6, T5.2c, our own argument; the paper cites [Ste70]): for Schwartz
`ψ`, `g_2 ⋆ (ψ - ∑_j ∂_j² ψ) = ψ` pointwise (Fourier: `(ψ - Δψ)^ = (1 + 4π²|ξ|²) ψ̂`, T1.5
with `α = 2` via T4.1l, and Fourier inversion). -/
theorem potential_two_sub_laplacian_schwartz {d : ℕ} (ψ : SchwartzMap (Rd d) ℝ) (x : Rd d) :
    BesselSpace.potential d 2 (fun y => ψ y - ∑ j : Fin d,
      fderiv ℝ (fun z => fderiv ℝ ψ z (Rd.basisVec j)) y (Rd.basisVec j)) x = ψ x := by
  set D : Fin d → SchwartzMap (Rd d) ℝ := fun j => LineDeriv.lineDerivOp (Rd.basisVec j) ψ
    with hDdef
  have hD : ∀ j, (fun z => fderiv ℝ ψ z (Rd.basisVec j)) = ⇑(D j) := fun j => by
    funext z; rw [hDdef, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  set L : SchwartzMap (Rd d) ℝ := ψ - ∑ j, LineDeriv.lineDerivOp (Rd.basisVec j) (D j)
    with hLdef
  have hL : (fun y => ψ y - ∑ j : Fin d,
      fderiv ℝ (fun z => fderiv ℝ ψ z (Rd.basisVec j)) y (Rd.basisVec j)) = ⇑L := by
    funext y
    simp only [hLdef, sub_apply, sum_apply,
      SchwartzMap.lineDerivOp_apply_eq_fderiv, hD]
  have hI : ∀ (g : SchwartzMap (Rd d) ℝ) (ξ : Rd d), Integrable fun z =>
      Complex.exp (-(2 * Real.pi * ⟪z, ξ⟫ : ℝ) * Complex.I) * (g z : ℂ) := fun g ξ =>
    g.integrable.ofReal.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun z => by
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I])
  have hnorm : ∀ ξ : Rd d, ‖ξ‖ ^ 2 = ∑ j : Fin d, Rd.coord j ξ ^ 2 := fun ξ => by
    rw [EuclideanSpace.norm_sq_eq]
    congr 1 with j
    simp [Rd.coord, Rd.basisVec, EuclideanSpace.inner_single_right]
  have hF : ∀ ξ, 𝓕 (fun z => (L z : ℂ)) ξ =
      ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 (fun z => (ψ z : ℂ)) ξ := by
    intro ξ
    have e : ∀ j, 𝓕 (fun z => ((LineDeriv.lineDerivOp (Rd.basisVec j) (D j) z : ℝ) : ℂ)) ξ =
        -(4 * Real.pi ^ 2 * Rd.coord j ξ ^ 2 : ℝ) * 𝓕 (fun z => (ψ z : ℂ)) ξ := by
      intro j
      have h1 := fourier_fderiv_basisVec j (D j) ξ
      have h2 := fourier_fderiv_basisVec j ψ ξ
      have h3 : (fun z => ((D j z : ℝ) : ℂ)) =
          fun z => ((fderiv ℝ ψ z (Rd.basisVec j) : ℝ) : ℂ) := by
        funext z; rw [← hD j]
      rw [h3, h2] at h1
      have e1 : (fun z => ((LineDeriv.lineDerivOp (Rd.basisVec j) (D j) z : ℝ) : ℂ)) =
          fun z => ((fderiv ℝ (D j) z (Rd.basisVec j) : ℝ) : ℂ) := by
        funext z; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      rw [e1, h1]
      push_cast
      linear_combination (4 * Real.pi ^ 2 * (Rd.coord j ξ : ℂ) ^ 2 *
        𝓕 (fun z => (ψ z : ℂ)) ξ) * Complex.I_sq
    have hsplit : 𝓕 (fun z => (L z : ℂ)) ξ = 𝓕 (fun z => (ψ z : ℂ)) ξ - ∑ j,
        𝓕 (fun z => ((LineDeriv.lineDerivOp (Rd.basisVec j) (D j) z : ℝ) : ℂ)) ξ := by
      simp only [fourier_eq_integral_exp]
      rw [← integral_finsetSum _ fun j _ => hI _ ξ,
        ← integral_sub (hI ψ ξ) (integrable_finsetSum _ fun j _ => hI _ ξ)]
      congr 1 with z
      simp only [hLdef, sub_apply, sum_apply]
      push_cast
      rw [mul_sub, Finset.mul_sum]
    rw [hsplit, Finset.sum_congr rfl fun j _ => e j, ← Finset.sum_mul, hnorm]
    push_cast
    rw [Finset.mul_sum]
    simp only [Finset.sum_neg_distrib]
    ring
  rw [hL]
  apply Complex.ofReal_injective
  rw [ofReal_potential_eq_integral_fourier two_pos L x]
  set ψc : SchwartzMap (Rd d) ℂ := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ
  have hψc : (ψc : Rd d → ℂ) = fun z => (ψ z : ℂ) := rfl
  have hFi : Integrable (𝓕 (fun z => (ψ z : ℂ))) := by
    rw [← hψc, ← SchwartzMap.fourier_coe]; exact (𝓕 ψc).integrable
  have hinv := ψc.continuous.fourierInv_fourier_eq ψc.integrable (by rw [hψc]; exact hFi)
  rw [hψc] at hinv
  have := congrFun hinv x
  rw [Real.fourierInv_eq'] at this
  rw [← this]
  simp only [smul_eq_mul]
  congr 1 with ξ
  rw [hF ξ]
  have hpos : 0 < 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
  have hr : (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-((2 : ℝ) / 2)) *
      (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) = 1 := by
    rw [show -((2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, inv_mul_cancel₀ hpos.ne']
  have hr' : (((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-((2 : ℝ) / 2)) : ℝ) : ℂ) *
      ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hr
  linear_combination (Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) *
    𝓕 (fun z => (ψ z : ℂ)) ξ) * hr'


/-- **Subgoal** (Theorem 2.6, T5.2: for smooth compactly supported `F`,
`F = g_1 ⋆ (g_1 ⋆ F + ∑_j R_j T (∂_j F))` (Fourier: `(1 + 4π²|ξ|²)^{1/2} = (1 + 4π²|ξ|²)^{-1/2}
+ ∑_j (-iξ_j/|ξ|) · 2π|ξ|(1 + 4π²|ξ|²)^{-1/2} · 2πiξ_j`)). -/
theorem eq_potential_of_smooth {d : ℕ} (hd : 0 < d) {F : Rd d → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hFc : HasCompactSupport F) :
    F =ᵐ[volume] BesselSpace.potential d 1 (fun x => BesselSpace.potential d 1 F x +
      ∑ j : Fin d, rieszTransform d j
        (steinOperator d (fun y => fderiv ℝ F y (Rd.basisVec j))) x) := by
  set φ : SchwartzMap (Rd d) ℝ := hFc.toSchwartzMap hF with hφdef
  change ⇑φ =ᵐ[volume] BesselSpace.potential d 1 (fun x => BesselSpace.potential d 1 φ x +
      ∑ j : Fin d, rieszTransform d j
        (steinOperator d (fun y => fderiv ℝ φ y (Rd.basisVec j))) x)
  set D : Fin d → SchwartzMap (Rd d) ℝ := fun j => LineDeriv.lineDerivOp (Rd.basisVec j) φ
    with hDdef
  have hD : ∀ j, (fun z => fderiv ℝ φ z (Rd.basisVec j)) = ⇑(D j) := fun j => by
    funext z; rw [hDdef, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  set DD : Fin d → SchwartzMap (Rd d) ℝ := fun j => LineDeriv.lineDerivOp (Rd.basisVec j) (D j)
    with hDDdef
  have hDD : ∀ j, (fun z => fderiv ℝ (fun y => fderiv ℝ φ y (Rd.basisVec j)) z
      (Rd.basisVec j)) = ⇑(DD j) := fun j => by
    funext z; rw [hDDdef, hD j]; simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  set L : SchwartzMap (Rd d) ℝ := φ - ∑ j, DD j with hLdef
  have hL : (fun y => φ y - ∑ j : Fin d,
      fderiv ℝ (fun z => fderiv ℝ φ z (Rd.basisVec j)) y (Rd.basisVec j)) = ⇑L := by
    funext y
    simp only [hLdef, sub_apply, sum_apply, ← hDD]
  have hLDD : ⇑L = fun y => φ y - ∑ j, DD j y := by
    funext y; simp only [hLdef, sub_apply, sum_apply]
  have hin : (fun x => BesselSpace.potential d 1 φ x + ∑ j : Fin d, rieszTransform d j
      (steinOperator d (fun y => fderiv ℝ φ y (Rd.basisVec j))) x) =
      BesselSpace.potential d 1 ⇑L := by
    funext x
    rw [hLDD, ← potential_sub_sum_schwartz one_pos φ DD x, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rieszTransform_steinOperator_fderiv_eq hd j φ x, hDD j]
  rw [hin]
  have hpp := potential_potential (d := d) one_pos one_pos (p := 1) le_rfl (L.memLp 1)
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at hpp
  filter_upwards [hpp] with x hx
  rw [hx, ← hL, potential_two_sub_laplacian_schwartz φ x]

/-- **Subgoal** (Theorem 2.6, T5.3a: any weak derivative of order `|α| ≤ k` is bounded in `L^p`
by the Sobolev norm: `‖g‖_p ≤ ‖F‖_{W^{k,p}}` when `D^α F = g` weakly). -/
theorem eLpNorm_le_memW_norm {d k : ℕ} {p : ℝ≥0∞} {α : Fin d → ℕ}
    (hα : IsWeakDerivative.order α ≤ k) {F g : Rd d → ℝ} (hg : IsWeakDerivative α F g) :
    eLpNorm g p volume ≤ MemW.norm k p F := by
  have hmem : α ∈ MemW.multiIndices d k := by
    unfold MemW.multiIndices
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_image.2 ⟨fun i => ⟨α i, ?_⟩, Finset.mem_univ _, rfl⟩, hα⟩
    have : α i ≤ IsWeakDerivative.order α :=
      Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  unfold MemW.norm
  refine le_trans ?_ (Finset.single_le_sum (f := fun α =>
    ⨅ (g : Rd d → ℝ) (_ : IsWeakDerivative α F g), eLpNorm g p volume)
    (fun _ _ => zero_le) hmem)
  exact le_iInf₂ fun g' hg' => (eLpNorm_congr_ae (IsWeakDerivative.ae_unique hg hg')).le


/-- **Subgoal** (Theorem 2.6, T5.3b, our own argument; the paper cites [Ste70]): if `R_j` is
bounded on `L^p` with constant `C`, then
`‖R_j T a - R_j T b‖_p ≤ 2 C ‖a - b‖_p` for `a, b ∈ L^p`, `p > 1` (T2.9, T3.4). -/
theorem eLpNorm_rieszTransform_steinOperator_sub_le {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ}
    (hp : 1 < p) {C : ℝ≥0}
    (hC : ∀ f : Rd d → ℝ, MemLp f (ENNReal.ofReal p) →
      MemLp (rieszTransform d j f) (ENNReal.ofReal p) ∧
        eLpNorm (rieszTransform d j f) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume)
    {a b : Rd d → ℝ} (ha : MemLp a (ENNReal.ofReal p)) (hb : MemLp b (ENNReal.ofReal p)) :
    eLpNorm (fun x => rieszTransform d j (steinOperator d a) x -
        rieszTransform d j (steinOperator d b) x) (ENNReal.ofReal p) volume ≤
      2 * C * eLpNorm (fun x => a x - b x) (ENNReal.ofReal p) volume := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hTa := (eLpNorm_steinOperator_le hp1 ha).1
  have hTb := (eLpNorm_steinOperator_le hp1 hb).1
  calc eLpNorm (fun x => rieszTransform d j (steinOperator d a) x -
        rieszTransform d j (steinOperator d b) x) (ENNReal.ofReal p) volume
      = eLpNorm (rieszTransform d j fun x => steinOperator d a x - steinOperator d b x)
          (ENNReal.ofReal p) volume := eLpNorm_congr_ae (rieszTransform_sub_ae hd j hp hTa hTb)
    _ ≤ C * eLpNorm (fun x => steinOperator d a x - steinOperator d b x)
          (ENNReal.ofReal p) volume := (hC _ (hTa.sub hTb)).2
    _ = C * eLpNorm (steinOperator d fun x => a x - b x) (ENNReal.ofReal p) volume := by
          rw [eLpNorm_congr_ae (steinOperator_sub_ae hp1 ha hb)]
    _ ≤ C * (2 * eLpNorm (fun x => a x - b x) (ENNReal.ofReal p) volume) := by
          gcongr; exact (eLpNorm_steinOperator_le hp1 (ha.sub hb)).2
    _ = 2 * C * eLpNorm (fun x => a x - b x) (ENNReal.ofReal p) volume := by ring


/-- **Subgoal** (Theorem 2.6, T5.3c: `g_1 ⋆` is a contraction on `L^p` for differences:
`‖g_1 ⋆ a - g_1 ⋆ b‖_p ≤ ‖a - b‖_p`, `p ≥ 1` (Young, `‖g_1‖_1 = 1`)). -/
theorem eLpNorm_potential_one_sub_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {a b : Rd d → ℝ}
    (ha : MemLp a p) (hb : MemLp b p) :
    eLpNorm (fun x => BesselSpace.potential d 1 a x - BesselSpace.potential d 1 b x) p volume ≤
      eLpNorm (fun x => a x - b x) p volume := by
  rw [eLpNorm_congr_ae (potential_sub_ae one_pos hp ha hb)]
  have hle := BesselSpace.eLpNorm_potential_le one_pos hp (ha.sub hb)
  rwa [eLpNorm_besselKernel one_pos, one_mul] at hle


/-- **Subgoal** (Theorem 2.6, T5.2 in every dimension: for smooth compactly supported `F`,
`F = g_1 ⋆ (g_1 ⋆ F + ∑_j R_j T(∂_j F))` a.e.; for `d = 0` the sum is empty and the identity
is `F = g_2 ⋆ F` (T5.2c), for `d > 0` it is T5.2). -/
theorem eq_potential_of_smooth_any_dim {d : ℕ} {F : Rd d → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hFc : HasCompactSupport F) :
    F =ᵐ[volume] BesselSpace.potential d 1 (fun x => BesselSpace.potential d 1 F x +
      ∑ j : Fin d, rieszTransform d j
        (steinOperator d (fun y => fderiv ℝ F y (Rd.basisVec j))) x) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · set φ : SchwartzMap (Rd 0) ℝ := hFc.toSchwartzMap hF with hφdef
    have hpp := potential_potential (d := 0) one_pos one_pos (p := 1) le_rfl (φ.memLp 1)
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at hpp
    have e : (fun x => BesselSpace.potential 0 1 F x + ∑ j : Fin 0, rieszTransform 0 j
        (steinOperator 0 (fun y => fderiv ℝ F y (Rd.basisVec j))) x) =
        BesselSpace.potential 0 1 F := by
      funext x; simp
    rw [e]
    filter_upwards [hpp] with x hx
    show φ x = BesselSpace.potential 0 1 (BesselSpace.potential 0 1 φ) x
    rw [hx]
    have := potential_two_sub_laplacian_schwartz φ x
    simpa using this.symm
  · exact eq_potential_of_smooth hd hF hFc


/-- **Subgoal** (Theorem 2.6, T5.3, our own argument; the paper cites [Ste70]:
`W^{1,p} ⊂ 𝓛^p_1` with `‖F‖_{𝓛^p_1} ≤ C ‖F‖_{W^{1,p}}`: `F = g_1 ⋆ u`,
`u = g_1 ⋆ F + ∑_j R_j T(∂_j F)`, by smooth approximation (T5.1, T5.2, T5.3a-d, T2.9, T3.4,
Young)). -/
theorem bessel_of_memW_one {d : ℕ} {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ F : Rd d → ℝ, MemW 1 (ENNReal.ofReal p) F →
      F ∈ BesselSpace d 1 (ENNReal.ofReal p) ∧
        BesselSpace.norm 1 (ENNReal.ofReal p) F ≤ C * MemW.norm 1 (ENNReal.ofReal p) F := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hP0 : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hR : ∀ j : Fin d, ∃ C : ℝ≥0, ∀ f : Rd d → ℝ, MemLp f (ENNReal.ofReal p) →
      MemLp (rieszTransform d j f) (ENNReal.ofReal p) ∧
        eLpNorm (rieszTransform d j f) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume :=
    fun j => memLp_rieszTransform (Fin.pos j) j hp
  choose CR hCR using hR
  set K : ℝ≥0 := 1 + ∑ j, 2 * CR j with hKdef
  refine ⟨K, fun F hF => ?_⟩
  have hFm : MemLp F (ENNReal.ofReal p) := hF.1
  have hord0 : IsWeakDerivative.order (0 : Fin d → ℕ) ≤ 1 := by
    simp [IsWeakDerivative.order]
  have hord1 : ∀ j : Fin d, IsWeakDerivative.order (Pi.single j 1 : Fin d → ℕ) ≤ 1 := by
    intro j; simp [IsWeakDerivative.order]
  choose D hD hDm using fun j : Fin d => hF.2 (Pi.single j 1) (hord1 j)
  have hpot : ∀ f : Rd d → ℝ, MemLp f (ENNReal.ofReal p) →
      MemLp (BesselSpace.potential d 1 f) (ENNReal.ofReal p) := fun f hf => by
    have hle := BesselSpace.eLpNorm_potential_le one_pos hp1 hf
    rw [eLpNorm_besselKernel one_pos, one_mul] at hle
    exact memLp_iff.2 (hle.trans_lt hf.eLpNorm_lt_top)
  have hRT : ∀ j f, MemLp f (ENNReal.ofReal p) →
      MemLp (rieszTransform d j (steinOperator d f)) (ENNReal.ofReal p) := fun j f hf =>
    (hCR j _ (eLpNorm_steinOperator_le hp1 hf).1).1
  have hsum : ∀ G : Fin d → Rd d → ℝ, eLpNorm (fun x => ∑ j, G j x) (ENNReal.ofReal p) volume ≤
      ∑ j, eLpNorm (G j) (ENNReal.ofReal p) volume := fun G => by
    have := eLpNorm_sum_le (s := Finset.univ) (f := G) (μ := volume) hp1
    convert this using 2; funext x; simp [Finset.sum_apply]
  -- the density attached to `(a, Da)`: `g_1 ⋆ a + ∑_j R_j T (Da_j)`
  set S : (Rd d → ℝ) → (Fin d → Rd d → ℝ) → Rd d → ℝ := fun a Da x =>
    BesselSpace.potential d 1 a x + ∑ j, rieszTransform d j (steinOperator d (Da j)) x
    with hSdef
  have hSm : ∀ a Da, MemLp a (ENNReal.ofReal p) → (∀ j, MemLp (Da j) (ENNReal.ofReal p)) →
      MemLp (S a Da) (ENNReal.ofReal p) := fun a Da ha hDa =>
    (hpot a ha).add (memLp_finsetSum Finset.univ fun j _ => hRT j _ (hDa j))
  have hdiff : ∀ a Da, MemLp a (ENNReal.ofReal p) → (∀ j, MemLp (Da j) (ENNReal.ofReal p)) →
      eLpNorm (fun x => S a Da x - S F D x) (ENNReal.ofReal p) volume ≤
        eLpNorm (fun x => a x - F x) (ENNReal.ofReal p) volume +
          ∑ j, 2 * (CR j : ℝ≥0∞) * eLpNorm (fun x => Da j x - D j x) (ENNReal.ofReal p) volume := by
    intro a Da ha hDa
    have e : (fun x => S a Da x - S F D x) =
        (fun x => BesselSpace.potential d 1 a x - BesselSpace.potential d 1 F x) +
          fun x => ∑ j, (rieszTransform d j (steinOperator d (Da j)) x -
            rieszTransform d j (steinOperator d (D j)) x) := by
      funext x; simp only [hSdef, Pi.add_apply, Finset.sum_sub_distrib]; ring
    rw [e]
    refine (eLpNorm_add_le hp1).trans (add_le_add (eLpNorm_potential_one_sub_le hp1 ha hFm) ?_)
    refine (hsum fun j x => rieszTransform d j (steinOperator d (Da j)) x -
      rieszTransform d j (steinOperator d (D j)) x).trans (Finset.sum_le_sum fun j _ => ?_)
    exact eLpNorm_rieszTransform_steinOperator_sub_le (Fin.pos j) j hp (hCR j) (hDa j) (hDm j)
  -- the norm of the density `u = S F D`
  have hW0 : ∀ G : Rd d → ℝ, MemLp G (ENNReal.ofReal p) →
      eLpNorm G (ENNReal.ofReal p) volume ≤ MemW.norm 1 (ENNReal.ofReal p) G := fun G hG =>
    eLpNorm_le_memW_norm hord0 (isWeakDerivative_zero_self (hG.locallyIntegrable hp1))
  have hu : eLpNorm (S F D) (ENNReal.ofReal p) volume ≤ K * MemW.norm 1 (ENNReal.ofReal p) F := by
    have e : S F D = BesselSpace.potential d 1 F +
        fun x => ∑ j, rieszTransform d j (steinOperator d (D j)) x := by
      funext x; simp only [hSdef, Pi.add_apply]
    rw [e]
    refine (eLpNorm_add_le hp1).trans ?_
    have h1 : eLpNorm (BesselSpace.potential d 1 F) (ENNReal.ofReal p) volume ≤
        MemW.norm 1 (ENNReal.ofReal p) F := by
      have hle := BesselSpace.eLpNorm_potential_le one_pos hp1 hFm
      rw [eLpNorm_besselKernel one_pos, one_mul] at hle
      exact hle.trans (hW0 F hFm)
    have h2 : ∀ j, eLpNorm (rieszTransform d j (steinOperator d (D j))) (ENNReal.ofReal p)
        volume ≤ 2 * (CR j : ℝ≥0∞) * MemW.norm 1 (ENNReal.ofReal p) F := fun j => by
      calc eLpNorm (rieszTransform d j (steinOperator d (D j))) (ENNReal.ofReal p) volume
          ≤ CR j * eLpNorm (steinOperator d (D j)) (ENNReal.ofReal p) volume :=
            (hCR j _ (eLpNorm_steinOperator_le hp1 (hDm j)).1).2
        _ ≤ CR j * (2 * MemW.norm 1 (ENNReal.ofReal p) F) := by
            gcongr
            exact (eLpNorm_steinOperator_le hp1 (hDm j)).2.trans
              (by gcongr; exact eLpNorm_le_memW_norm (hord1 j) (hD j))
        _ = 2 * (CR j : ℝ≥0∞) * MemW.norm 1 (ENNReal.ofReal p) F := by ring
    calc _ ≤ MemW.norm 1 (ENNReal.ofReal p) F +
          ∑ j, 2 * (CR j : ℝ≥0∞) * MemW.norm 1 (ENNReal.ofReal p) F :=
          add_le_add h1 ((hsum _).trans (Finset.sum_le_sum fun j _ => h2 j))
      _ = K * MemW.norm 1 (ENNReal.ofReal p) F := by
          rw [hKdef, ← Finset.sum_mul]; push_cast; ring
  -- smooth approximants and their densities (T5.2)
  obtain ⟨ψ, hψ, hlim⟩ := exists_smooth_tendsto_memW hp.le hF
  set dψ : ℕ → Fin d → Rd d → ℝ := fun n j x => fderiv ℝ (ψ n) x (Rd.basisVec j) with hdψ
  have hψm : ∀ n, MemLp (ψ n) (ENNReal.ofReal p) := fun n =>
    (hψ n).1.continuous.memLp_of_hasCompactSupport (hψ n).2
  have hdψm : ∀ n j, MemLp (dψ n j) (ENNReal.ofReal p) := fun n j =>
    (((hψ n).1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hψ n).2.fderiv_apply (𝕜 := ℝ) _)
  have hψu : ∀ n, ψ n =ᵐ[volume] BesselSpace.potential d 1 (S (ψ n) (dψ n)) := fun n =>
    eq_potential_of_smooth_any_dim (hψ n).1 (hψ n).2
  have hWd : ∀ n j, eLpNorm (fun x => dψ n j x - D j x) (ENNReal.ofReal p) volume ≤
      MemW.norm 1 (ENNReal.ofReal p) (ψ n - F) := fun n j => by
    have h := isWeakDerivative_add
      (isWeakDerivative_single_of_contDiff ((hψ n).1.of_le (by exact_mod_cast le_top)) j)
      (isWeakDerivative_neg (hD j))
    have e1 : ψ n - F = ψ n + -F := sub_eq_add_neg _ _
    have e2 : (fun x => dψ n j x - D j x) =
        (fun x => fderiv ℝ (ψ n) x (Rd.basisVec j)) + -D j := by
      funext x; simp [hdψ, sub_eq_add_neg]
    rw [e1, e2]
    exact eLpNorm_le_memW_norm (hord1 j) h
  have hun : ∀ n, eLpNorm (fun x => S (ψ n) (dψ n) x - S F D x) (ENNReal.ofReal p) volume ≤
      K * MemW.norm 1 (ENNReal.ofReal p) (ψ n - F) := fun n => by
    refine (hdiff _ _ (hψm n) (hdψm n)).trans ?_
    calc _ ≤ MemW.norm 1 (ENNReal.ofReal p) (ψ n - F) +
          ∑ j, 2 * (CR j : ℝ≥0∞) * MemW.norm 1 (ENNReal.ofReal p) (ψ n - F) :=
          add_le_add (hW0 _ ((hψm n).sub hFm)) (Finset.sum_le_sum fun j _ => by
            gcongr; exact hWd n j)
      _ = K * MemW.norm 1 (ENNReal.ofReal p) (ψ n - F) := by
          rw [hKdef, ← Finset.sum_mul]; push_cast; ring
  -- `F = g_1 ⋆ u` a.e., by letting `n → ∞`
  have huM := hSm F D hFm hDm
  have hle : ∀ n, eLpNorm (fun x => F x - BesselSpace.potential d 1 (S F D) x)
      (ENNReal.ofReal p) volume ≤ MemW.norm 1 (ENNReal.ofReal p) (ψ n - F) +
        K * MemW.norm 1 (ENNReal.ofReal p) (ψ n - F) := fun n => by
    have hae : (fun x => F x - BesselSpace.potential d 1 (S F D) x) =ᵐ[volume]
        (fun x => F x - ψ n x) + fun x => BesselSpace.potential d 1 (S (ψ n) (dψ n)) x -
          BesselSpace.potential d 1 (S F D) x := by
      filter_upwards [hψu n] with x hx
      simp only [Pi.add_apply]; rw [hx]; ring
    rw [eLpNorm_congr_ae hae]
    refine (eLpNorm_add_le hp1).trans (add_le_add ?_ ?_)
    · exact (le_of_eq (eLpNorm_sub_comm F (ψ n) _ _)).trans (hW0 _ ((hψm n).sub hFm))
    · exact (eLpNorm_potential_one_sub_le hp1 (hSm _ _ (hψm n) (hdψm n)) huM).trans (hun n)
  have htend : Tendsto (fun n => MemW.norm 1 (ENNReal.ofReal p) (ψ n - F) +
      K * MemW.norm 1 (ENNReal.ofReal p) (ψ n - F)) atTop (𝓝 0) := by
    simpa using hlim.add (ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.coe_ne_top))
  have h0 := le_antisymm (ge_of_tendsto' htend hle) zero_le
  have hz := (eLpNorm_eq_zero_iff hP0).1 h0
  have hFu : F =ᵐ[volume] BesselSpace.potential d 1 (S F D) := by
    filter_upwards [hz] with x hx
    exact sub_eq_zero.1 hx
  exact ⟨⟨S F D, huM, hFu⟩,
    (show BesselSpace.norm 1 (ENNReal.ofReal p) F ≤ eLpNorm (S F D) (ENNReal.ofReal p) volume
      from iInf_le_of_le (S F D) (iInf_le_of_le huM (iInf_le_of_le hFu le_rfl))).trans hu⟩

/-! ### T6. Induction on `k` -/

/-- **Subgoal** (Theorem 2.6, T6.1 helper, Fubini for Bessel potentials): for `f ∈ L^p`, `p ≥ 1`,
and a continuous compactly supported `χ`,
`∫ (g_α ⋆ f) χ = ∫ g_α(z) ∫ f(w) χ(w + z) dw dz`. -/
theorem integral_potential_mul {d : ℕ} {α : ℝ} (hα : 0 < α) {p : ℝ} (hp : 1 ≤ p)
    {f : Rd d → ℝ} (hf : MemLp f (ENNReal.ofReal p)) {χ : Rd d → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) :
    ∫ x, BesselSpace.potential d α f x * χ x =
      ∫ z, besselKernel d α z * ∫ w, f w * χ (w + z) := by
  set g := besselKernel d α with hgdef
  have hgi : Integrable g := besselKernel.integrable hα
  set G : Rd d → Rd d → ℝ := fun x z => g z * f (x - z) * χ x with hGdef
  have hrow : ∀ x, BesselSpace.potential d α f x * χ x = ∫ z, G x z := by
    intro x
    simp only [BesselSpace.potential, hα.ne', ite_false, hGdef]
    rw [← integral_mul_const]
    rw [← integral_sub_left_eq_self (fun z => g z * f (x - z) * χ x) (μ := volume) x]
    simp only [sub_sub_cancel]
    rfl
  -- integrability of `G` on the product
  have hp0 : 0 < p := by linarith
  obtain ⟨Cχ, hCχ⟩ := hχ.norm.bddAbove_range_of_hasCompactSupport hχc.norm
  set K := tsupport χ with hK
  have hKc : IsCompact K := hχc
  have hχK : ∀ x, ‖χ x‖ₑ ≤ K.indicator (fun _ => ENNReal.ofReal Cχ) x := by
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hCχ ⟨x, rfl⟩)
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, enorm_zero]
  have hfI : ∫⁻ y, ‖f y‖ₑ ^ p < ∞ := by
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hf.eLpNorm_lt_top
    rwa [ENNReal.toReal_ofReal hp0.le] at this
  have hone : ∀ a : ℝ≥0∞, a ≤ 1 + a ^ p := by
    intro a
    rcases le_total a 1 with ha | ha
    · exact ha.trans le_self_add
    · calc a = a ^ (1 : ℝ) := (ENNReal.rpow_one a).symm
        _ ≤ a ^ p := ENNReal.rpow_le_rpow_of_exponent_le ha hp
        _ ≤ 1 + a ^ p := le_add_self
  set C : ℝ≥0∞ := ENNReal.ofReal Cχ * (volume K + ∫⁻ y, ‖f y‖ₑ ^ p) with hCdef
  have hCt : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨hKc.measure_lt_top.ne, hfI.ne⟩)
  have hinner : ∀ z, ∫⁻ x, ‖f (x - z)‖ₑ * ‖χ x‖ₑ ≤ C := by
    intro z
    calc ∫⁻ x, ‖f (x - z)‖ₑ * ‖χ x‖ₑ
        ≤ ∫⁻ x, K.indicator (fun _ => ENNReal.ofReal Cχ) x * (1 + ‖f (x - z)‖ₑ ^ p) :=
          lintegral_mono fun x => by
            rw [mul_comm]; exact mul_le_mul' (hχK x) (hone _)
      _ = ENNReal.ofReal Cχ * ∫⁻ x in K, (1 + ‖f (x - z)‖ₑ ^ p) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_indicator hKc.isClosed.measurableSet]
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ K
          · simp [indicator_of_mem hx]
          · simp [indicator_of_notMem hx]
      _ ≤ C := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
          refine add_le_add_right ?_ _
          calc ∫⁻ x in K, ‖f (x - z)‖ₑ ^ p ≤ ∫⁻ x, ‖f (x - z)‖ₑ ^ p := setLIntegral_le_lintegral _ _
            _ = ∫⁻ x, ‖f x‖ₑ ^ p := by
                simp_rw [sub_eq_add_neg]
                exact lintegral_add_right_eq_self (fun x => ‖f x‖ₑ ^ p) (-z)
  have hGm : AEStronglyMeasurable (Function.uncurry G) (volume.prod volume) :=
    ((hgi.aestronglyMeasurable.comp_snd).mul (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant volume volume))).mul
      (hχ.aestronglyMeasurable.comp_fst)
  have hGi : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine ⟨hGm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hGm.enorm]
    calc ∫⁻ z, ∫⁻ x, ‖Function.uncurry G (x, z)‖ₑ ≤ ∫⁻ z, ‖g z‖ₑ * C := by
          refine lintegral_mono fun z => ?_
          simp only [Function.uncurry_apply_pair, hGdef, enorm_mul]
          rw [show (fun x => ‖g z‖ₑ * ‖f (x - z)‖ₑ * ‖χ x‖ₑ) =
            fun x => ‖g z‖ₑ * (‖f (x - z)‖ₑ * ‖χ x‖ₑ) from funext fun x => mul_assoc _ _ _,
            lintegral_const_mul' _ _ enorm_ne_top]
          exact mul_le_mul_of_nonneg_left (hinner z) zero_le
      _ < ∞ := by
          rw [lintegral_mul_const' _ _ hCt]
          exact ENNReal.mul_lt_top hgi.2 hCt.lt_top
  simp_rw [hrow]
  rw [integral_integral_swap hGi]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [hGdef]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  congr 1
  rw [← integral_add_right_eq_self (fun x => f (x - z) * χ x) z]
  simp only [add_sub_cancel_right]

/-- **Subgoal** (Theorem 2.6, T6.1: weak derivatives commute with Bessel potentials:
`∂_j (g_α ⋆ F) = g_α ⋆ ∂_j F`). -/
theorem isWeakDerivative_potential {d : ℕ} {α : ℝ} (hα : 0 < α) {p : ℝ} (hp : 1 < p)
    {β : Fin d → ℕ} {F D : Rd d → ℝ} (hF : MemLp F (ENNReal.ofReal p))
    (hD : MemLp D (ENNReal.ofReal p)) (h : IsWeakDerivative β F D) :
    IsWeakDerivative β (BesselSpace.potential d α F) (BesselSpace.potential d α D) := by
  have := @integral_potential_mul
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hmem : ∀ f : Rd d → ℝ, MemLp f (ENNReal.ofReal p) →
      MemLp (BesselSpace.potential d α f) (ENNReal.ofReal p) := by
    intro f hf
    refine (BesselSpace.eLpNorm_potential_le hα hp1 hf).trans_lt ?_
    rw [eLpNorm_besselKernel hα, one_mul]
    exact hf.eLpNorm_lt_top
  refine ⟨(hmem F hF).locallyIntegrable hp1, (hmem D hD).locallyIntegrable hp1,
    fun φ hφ hφc => ?_⟩
  set n := (IsWeakDerivative.directions β).length
  have hψ : Continuous (IsWeakDerivative.testDeriv β φ) := by
    unfold IsWeakDerivative.testDeriv
    exact (continuous_eval_const _).comp
      (hφ.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  have hψc : HasCompactSupport (IsWeakDerivative.testDeriv β φ) := by
    refine (hφc.iteratedFDeriv (𝕜 := ℝ) n).mono' fun x hx => subset_tsupport _ ?_
    intro h0
    apply hx
    simp only [IsWeakDerivative.testDeriv]
    rw [show iteratedFDeriv ℝ n φ x = 0 from h0]
    rfl
  rw [integral_potential_mul hα hp.le hF hψ hψc,
    integral_potential_mul hα hp.le hD hφ.continuous hφc, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hφz : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => φ (w + z)) :=
    hφ.comp (contDiff_id.add contDiff_const)
  have hφzc : HasCompactSupport (fun w => φ (w + z)) :=
    hφc.comp_homeomorph (Homeomorph.addRight z)
  have key := h.2.2 _ hφz hφzc
  have htd : ∀ w, IsWeakDerivative.testDeriv β (fun w => φ (w + z)) w =
      IsWeakDerivative.testDeriv β φ (w + z) := fun w => by
    simp only [IsWeakDerivative.testDeriv, iteratedFDeriv_comp_add_right]
  simp only [htd] at key
  simp only
  rw [key]
  ring

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Subgoal** (Theorem 2.6, T6.2 helper, test-derivative commutation): if two direction tuples
give the same `n`-th derivative everywhere, prepending a direction preserves equality of the
`(n+1)`-th derivative. -/
theorem iteratedFDeriv_cons_congr {f : E → F} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) {n : ℕ}
    (x a : E)
    (u u' : Fin n → E) (h : ∀ y, iteratedFDeriv ℝ n f y u' = iteratedFDeriv ℝ n f y u) :
    iteratedFDeriv ℝ (n + 1) f x (Fin.cons a u') = iteratedFDeriv ℝ (n + 1) f x (Fin.cons a u) := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
    (hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) x
  rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
  simp only [Fin.cons_zero, Fin.tail_cons]
  rw [← fderiv_continuousMultilinear_apply_const_apply hd,
    ← fderiv_continuousMultilinear_apply_const_apply hd]
  congr 2
  funext y
  exact h y

/-- **Subgoal** (Theorem 2.6, T6.2 helper, Schwarz symmetry): for a smooth `f` the first two
directions of `D^{n+2} f` can be swapped. -/
theorem iteratedFDeriv_cons_cons_swap {f : E → F} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    {n : ℕ} (x a b : E)
    (r : Fin n → E) :
    iteratedFDeriv ℝ (n + 2) f x (Fin.cons a (Fin.cons b r)) =
      iteratedFDeriv ℝ (n + 2) f x (Fin.cons b (Fin.cons a r)) := by
  set g := iteratedFDeriv ℝ n f with hg_def
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := hf.iteratedFDeriv_right (by simp)
  have hg1 : Differentiable ℝ g := hg.differentiable (by simp)
  have hg2 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
  have hd1 : Differentiable ℝ (iteratedFDeriv ℝ (n + 1) f) :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
  have hsymm : IsSymmSndFDerivAt ℝ g x :=
    hg.contDiffAt.isSymmSndFDerivAt (by simp)
  have key : ∀ a b, iteratedFDeriv ℝ (n + 2) f x (Fin.cons a (Fin.cons b r)) =
      fderiv ℝ (fderiv ℝ g) x a b r := by
    intro a b
    rw [iteratedFDeriv_succ_apply_left]
    simp only [Fin.cons_zero, Fin.tail_cons]
    rw [← fderiv_continuousMultilinear_apply_const_apply (hd1 x)]
    have h1 : (fun y => iteratedFDeriv ℝ (n + 1) f y (Fin.cons b r)) =
        fun y => fderiv ℝ g y b r := by
      funext y; rw [iteratedFDeriv_succ_apply_left]; simp [g]
    rw [h1]
    have h2 : DifferentiableAt ℝ (fun y => fderiv ℝ g y b) x := by
      exact ((hg2 x).clm_apply (differentiableAt_const b))
    rw [fderiv_continuousMultilinear_apply_const_apply h2]
    rw [fderiv_clm_apply (hg2 x) (differentiableAt_const b)]
    simp
  rw [key, key, hsymm]

/-- **Subgoal** (Theorem 2.6, T6.2 helper): transport of `iteratedFDeriv` along an equality of
orders. -/
theorem iteratedFDeriv_cast {f : E → F} {n n' : ℕ} (h : n = n') (x : E) (v : Fin n → E)
    (v' : Fin n' → E) (hv : ∀ k, v k = v' (Fin.cast h k)) :
    iteratedFDeriv ℝ n f x v = iteratedFDeriv ℝ n' f x v' := by
  subst h; congr 1; funext k; simpa using hv k

/-- **Subgoal** (Theorem 2.6, T6.2 helper): `(a :: l).get = Fin.cons a l.get`. -/
theorem list_get_cons {α : Type*} (a : α) (l : List α) :
    (fun k : Fin (l.length + 1) => (a :: l).get k) = Fin.cons a (fun k => l.get k) := by
  funext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp

/-- **Subgoal** (Theorem 2.6, T6.2 helper, symmetry of derivatives of smooth functions): `D^n f x`
evaluated along a list of directions only depends on the list up to permutation. -/
theorem iteratedFDeriv_list_perm {f : E → F} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    {l l' : List E} (h : l.Perm l') (x : E) :
    iteratedFDeriv ℝ l.length f x (fun k => l.get k) =
      iteratedFDeriv ℝ l'.length f x (fun k => l'.get k) := by
  have := @iteratedFDeriv_cons_congr.{0, 0}
  have := @iteratedFDeriv_cons_cons_swap.{0, 0}
  have := @iteratedFDeriv_cast.{0, 0}
  have := @list_get_cons.{0}
  induction h generalizing x with
  | nil => rfl
  | @cons a l l' h ih =>
    have hlen : l.length = l'.length := h.length_eq
    show iteratedFDeriv ℝ (l.length + 1) f x (fun k => (a :: l).get k) =
      iteratedFDeriv ℝ (l'.length + 1) f x (fun k => (a :: l').get k)
    rw [list_get_cons, list_get_cons]
    set w : Fin l.length → E := fun k => l'.get (Fin.cast hlen k)
    have hw : ∀ y, iteratedFDeriv ℝ l.length f y w =
        iteratedFDeriv ℝ l.length f y (fun k => l.get k) := by
      intro y; rw [ih y]; exact iteratedFDeriv_cast (f := f) hlen y _ _ (fun k => rfl)
    rw [← iteratedFDeriv_cons_congr hf x a _ _ hw]
    apply iteratedFDeriv_cast (by omega)
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp
    · simp [w]
  | swap a b l =>
    show iteratedFDeriv ℝ (l.length + 2) f x (fun k => (b :: a :: l).get k) =
      iteratedFDeriv ℝ (l.length + 2) f x (fun k => (a :: b :: l).get k)
    have e : ∀ c d : E, (fun k : Fin (l.length + 2) => (c :: d :: l).get k) =
        Fin.cons c (Fin.cons d (fun k => l.get k)) := by
      intro c d; funext k
      refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k <;> simp
    rw [e, e, iteratedFDeriv_cons_cons_swap hf]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]
end

variable {d : ℕ}

/-- **Subgoal** (Theorem 2.6, T6.2 helper): the direction list of `α + e_j` is a permutation of `e_j
:: directions α`. -/
theorem directions_add_single_perm (α : Fin d → ℕ) (j : Fin d) :
    (IsWeakDerivative.directions (α + Pi.single j 1)).Perm
      (Rd.basisVec j :: IsWeakDerivative.directions α) := by
  classical
  rw [List.perm_iff_count]
  intro c
  simp only [IsWeakDerivative.directions, List.count_cons, List.count_flatMap]
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map, List.sum_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, Pi.add_apply, List.replicate_add, List.count_append]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [List.count_singleton]
  · intro i _ hij; simp [hij]
  · simp

/-- **Subgoal** (Theorem 2.6, T6.2 helper): `|α + e_j| = |α| + 1`. -/
theorem order_add_single (α : Fin d → ℕ) (j : Fin d) :
    IsWeakDerivative.order (α + Pi.single j 1) = IsWeakDerivative.order α + 1 := by
  simp [IsWeakDerivative.order, Finset.sum_add_distrib]

/-- **Subgoal** (Theorem 2.6, T6.2 helper): `D^α φ` is smooth for smooth `φ`. -/
theorem contDiff_testDeriv {φ : Rd d → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (α : Fin d → ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (IsWeakDerivative.testDeriv α φ) := by
  unfold IsWeakDerivative.testDeriv
  have h := hφ.iteratedFDeriv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞))
    (i := (IsWeakDerivative.directions α).length) (by simp)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ => Rd d) ℝ
    (fun k => (IsWeakDerivative.directions α).get k)).contDiff.comp h

/-- **Subgoal** (Theorem 2.6, T6.2 helper): `D^α φ` has compact support when `φ` does. -/
theorem hasCompactSupport_testDeriv {φ : Rd d → ℝ} (hφc : HasCompactSupport φ)
    (α : Fin d → ℕ) : HasCompactSupport (IsWeakDerivative.testDeriv α φ) := by
  unfold IsWeakDerivative.testDeriv
  set v : Fin (IsWeakDerivative.directions α).length → Rd d :=
    fun k => (IsWeakDerivative.directions α).get k
  exact (hφc.iteratedFDeriv (𝕜 := ℝ) (IsWeakDerivative.directions α).length).comp_left
    (g := fun L : ContinuousMultilinearMap ℝ (fun _ : Fin _ => Rd d) ℝ => L v) rfl

/-- **Subgoal** (Theorem 2.6, T6.2 helper, commuting test derivatives): `D^{α+e_j} φ = ∂_j (D^α φ)`
for smooth `φ`. -/
theorem testDeriv_add_single {φ : Rd d → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (α : Fin d → ℕ) (j : Fin d) (x : Rd d) :
    IsWeakDerivative.testDeriv (α + Pi.single j 1) φ x =
      IsWeakDerivative.testDeriv (Pi.single j 1) (IsWeakDerivative.testDeriv α φ) x := by
  have := @iteratedFDeriv_list_perm.{0, 0}
  have := @directions_add_single_perm
  have := @list_get_cons.{0}
  rw [theorem_2_1_first.testDeriv_single]
  unfold IsWeakDerivative.testDeriv
  rw [iteratedFDeriv_list_perm hφ (directions_add_single_perm α j) x]
  show iteratedFDeriv ℝ ((IsWeakDerivative.directions α).length + 1) φ x
    (fun k : Fin ((IsWeakDerivative.directions α).length + 1) =>
      (Rd.basisVec j :: IsWeakDerivative.directions α).get k) = _
  rw [list_get_cons, iteratedFDeriv_succ_apply_left]
  simp only [Fin.cons_zero, Fin.tail_cons]
  rw [fderiv_continuousMultilinear_apply_const_apply
    ((hφ.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) x)]

/-- **Subgoal** (Theorem 2.6, T6.2 helper, weak derivatives compose across multi-indices):
if `D = ∂_j F` and `g = D^α D` weakly, then `g = D^{α+e_j} F` weakly. -/
theorem isWeakDerivative_add_single {α : Fin d → ℕ} {j : Fin d} {F D g : Rd d → ℝ}
    (hD : IsWeakDerivative (Pi.single j 1) F D) (hg : IsWeakDerivative α D g) :
    IsWeakDerivative (α + Pi.single j 1) F g := by
  have := @testDeriv_add_single
  have := @contDiff_testDeriv
  have := @hasCompactSupport_testDeriv
  have := @order_add_single
  refine ⟨hD.1, hg.2.1, fun φ hφ hφc => ?_⟩
  have e : (fun x => F x * IsWeakDerivative.testDeriv (α + Pi.single j 1) φ x) =
      fun x => F x * IsWeakDerivative.testDeriv (Pi.single j 1)
        (IsWeakDerivative.testDeriv α φ) x := by
    funext x; rw [testDeriv_add_single hφ]
  rw [e, hD.2.2 _ (contDiff_testDeriv hφ α) (hasCompactSupport_testDeriv hφc α),
    hg.2.2 φ hφ hφc, order_add_single]
  have h1 : IsWeakDerivative.order (Pi.single j 1 : Fin d → ℕ) = 1 := by
    simp [IsWeakDerivative.order]
  rw [h1]; ring

/-- **Subgoal** (Theorem 2.6, T6.2 helper, weak derivatives compose across multi-indices):
if `D = ∂_j F` and `g = D^{α+e_j} F` weakly, then `g = D^α D` weakly. -/
theorem isWeakDerivative_of_add_single {α : Fin d → ℕ} {j : Fin d} {F D g : Rd d → ℝ}
    (hD : IsWeakDerivative (Pi.single j 1) F D) (hg : IsWeakDerivative (α + Pi.single j 1) F g) :
    IsWeakDerivative α D g := by
  have := @testDeriv_add_single
  have := @contDiff_testDeriv
  have := @hasCompactSupport_testDeriv
  have := @order_add_single
  refine ⟨hD.2.1, hg.2.1, fun φ hφ hφc => ?_⟩
  have h1 : IsWeakDerivative.order (Pi.single j 1 : Fin d → ℕ) = 1 := by
    simp [IsWeakDerivative.order]
  have hD' := hD.2.2 _ (contDiff_testDeriv hφ α) (hasCompactSupport_testDeriv hφc α)
  have hg' := hg.2.2 φ hφ hφc
  have e : (fun x => F x * IsWeakDerivative.testDeriv (α + Pi.single j 1) φ x) =
      fun x => F x * IsWeakDerivative.testDeriv (Pi.single j 1)
        (IsWeakDerivative.testDeriv α φ) x := by
    funext x; rw [testDeriv_add_single hφ]
  rw [e, hD', h1, order_add_single] at hg'
  have : ∫ x, D x * IsWeakDerivative.testDeriv α φ x =
      (-1) * ((-1) ^ 1 * ∫ x, D x * IsWeakDerivative.testDeriv α φ x) := by ring
  rw [this, hg']; ring

/-- **Subgoal** (Theorem 2.6, T6.2: `W^{k+1,p} = {F ∈ W^{1,p} : ∂_j F ∈ W^{k,p} ∀ j}`). -/
theorem memW_succ_iff {d : ℕ} {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {F : Rd d → ℝ} :
    MemW (k + 1) p F ↔ MemW 1 p F ∧ ∀ j : Fin d, ∃ D : Rd d → ℝ,
      IsWeakDerivative (Pi.single j 1) F D ∧ MemW k p D := by
  have := @isWeakDerivative_add_single
  have := @isWeakDerivative_of_add_single
  have := @order_add_single
  have h1 : ∀ j : Fin d, IsWeakDerivative.order (Pi.single j 1 : Fin d → ℕ) = 1 := fun j => by
    simp [IsWeakDerivative.order]
  constructor
  · intro h
    refine ⟨⟨h.1, fun α hα => h.2 α (by omega)⟩, fun j => ?_⟩
    obtain ⟨D, hD, hDp⟩ := h.2 (Pi.single j 1) (by rw [h1]; omega)
    refine ⟨D, hD, hDp, fun α hα => ?_⟩
    obtain ⟨g, hg, hgp⟩ := h.2 (α + Pi.single j 1) (by rw [order_add_single]; omega)
    exact ⟨g, isWeakDerivative_of_add_single hD hg, hgp⟩
  · rintro ⟨hF, hD⟩
    refine ⟨hF.1, fun α hα => ?_⟩
    by_cases hα0 : α = 0
    · subst hα0
      exact hF.2 0 (by simp [IsWeakDerivative.order])
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hα0
    set α' : Fin d → ℕ := α - Pi.single j 1 with hα'
    have hαeq : α = α' + Pi.single j 1 := by
      funext i
      by_cases hij : i = j
      · subst hij; simp [hα']; simp at hj; omega
      · simp [hα', hij]
    obtain ⟨D, hDj, hDk⟩ := hD j
    have hord : IsWeakDerivative.order α' ≤ k := by
      have := order_add_single α' j; rw [← hαeq] at this; omega
    obtain ⟨g, hg, hgp⟩ := hDk.2 α' hord
    exact ⟨g, hαeq ▸ isWeakDerivative_add_single hDj hg, hgp⟩

/-- **Subgoal** (Theorem 2.6, T6.3a: `α ∈ multiIndices d k ↔ |α| ≤ k`). -/
theorem mem_multiIndices_iff {d k : ℕ} {α : Fin d → ℕ} :
    α ∈ MemW.multiIndices d k ↔ IsWeakDerivative.order α ≤ k := by
  unfold MemW.multiIndices
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨Finset.mem_image.2 ⟨fun i => ⟨α i, ?_⟩, Finset.mem_univ _, rfl⟩,
    h⟩⟩
  have : α i ≤ IsWeakDerivative.order α :=
    Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- **Subgoal** (Theorem 2.6, T6.3b: if `D = ∂_j F` weakly, the `D^{β+e_j} F` term of the
Sobolev norm equals the `D^β D` term). -/
theorem iInf_isWeakDerivative_add_single {d : ℕ} {p : ℝ≥0∞} {j : Fin d} {F D : Rd d → ℝ}
    (hD : IsWeakDerivative (Pi.single j 1) F D) (β : Fin d → ℕ) :
    (⨅ (g : Rd d → ℝ) (_ : IsWeakDerivative (β + Pi.single j 1) F g), eLpNorm g p volume) =
      ⨅ (g : Rd d → ℝ) (_ : IsWeakDerivative β D g), eLpNorm g p volume := by
  refine le_antisymm (le_iInf₂ fun g hg => iInf₂_le g (isWeakDerivative_add_single hD hg))
    (le_iInf₂ fun g hg => iInf₂_le g (isWeakDerivative_of_add_single hD hg))

/-- **Subgoal** (Theorem 2.6, T6.3c: the `α = 0` term of the Sobolev norm is `‖F‖_p`). -/
theorem iInf_isWeakDerivative_zero {d : ℕ} {p : ℝ≥0∞} {F : Rd d → ℝ} (hF : LocallyIntegrable F) :
    (⨅ (g : Rd d → ℝ) (_ : IsWeakDerivative 0 F g), eLpNorm g p volume) =
      eLpNorm F p volume := by
  have h0 := isWeakDerivative_zero_self hF
  refine le_antisymm (iInf₂_le F h0) (le_iInf₂ fun g hg => ?_)
  rw [eLpNorm_congr_ae (IsWeakDerivative.ae_unique h0 hg)]

/-- **Subgoal** (Theorem 2.6, T6.3d: every multi-index `α ≠ 0` is `β + e_j` for some `j`, `β`). -/
theorem exists_eq_add_single {d : ℕ} {α : Fin d → ℕ} (hα : α ≠ 0) :
    ∃ (j : Fin d) (β : Fin d → ℕ), α = β + Pi.single j 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hα
  refine ⟨j, α - Pi.single j 1, funext fun i => ?_⟩
  by_cases hi : i = j
  · subst hi; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    simp only [Pi.zero_apply] at hj; omega
  · simp [hi]

/-- **Subgoal** (Theorem 2.6, T6.3: the `W^{k+1,p}` norm is equivalent to
`‖F‖_p + ∑_j ‖∂_j F‖_{W^{k,p}}`). -/
theorem memW_norm_succ_equiv {d : ℕ} (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (F : Rd d → ℝ) (D : Fin d → Rd d → ℝ),
      (∀ j, IsWeakDerivative (Pi.single j 1) F (D j)) →
      MemW.norm (k + 1) p F ≤ C * (eLpNorm F p volume + ∑ j, MemW.norm k p (D j)) ∧
        eLpNorm F p volume + ∑ j, MemW.norm k p (D j) ≤ C * MemW.norm (k + 1) p F := by
  set a := (MemW.multiIndices d (k + 1)).card
  set b := (MemW.multiIndices d k).card
  refine ⟨((a + 1 + d * b : ℕ) : ℝ≥0), by positivity, fun F D hD => ?_⟩
  have hF : LocallyIntegrable F := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have : F = fun _ => F 0 := funext fun x => by rw [Subsingleton.elim x 0]
      rw [this]; exact locallyIntegrable_const _
    · exact (hD ⟨0, hd⟩).1
  have hC : ∀ n : ℕ, n ≤ a + 1 + d * b → ∀ x : ℝ≥0∞,
      (n : ℝ≥0∞) * x ≤ (((a + 1 + d * b : ℕ) : ℝ≥0) : ℝ≥0∞) * x := fun n hn x => by
    rw [ENNReal.coe_natCast]; gcongr
  set S := ∑ j, MemW.norm k p (D j)
  set T := MemW.norm (k + 1) p F
  have hterm : ∀ α ∈ MemW.multiIndices d (k + 1),
      (⨅ (g : Rd d → ℝ) (_ : IsWeakDerivative α F g), eLpNorm g p volume) ≤
        T := fun α hα => Finset.single_le_sum (fun _ _ => zero_le)
          (f := fun α => ⨅ (g : Rd d → ℝ) (_ : IsWeakDerivative α F g), eLpNorm g p volume) hα
  constructor
  · refine le_trans ?_ (hC a (by omega) _)
    change ∑ α ∈ MemW.multiIndices d (k + 1),
      (⨅ (g : Rd d → ℝ) (_ : IsWeakDerivative α F g), eLpNorm g p volume) ≤ _
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun α hα => ?_
    by_cases h0 : α = 0
    · subst h0; rw [iInf_isWeakDerivative_zero hF]; exact le_self_add
    · obtain ⟨j, β, rfl⟩ := exists_eq_add_single h0
      rw [iInf_isWeakDerivative_add_single (hD j)]
      have hβ : β ∈ MemW.multiIndices d k := by
        rw [mem_multiIndices_iff] at hα ⊢; rw [order_add_single] at hα; omega
      calc _ ≤ MemW.norm k p (D j) := Finset.single_le_sum (fun _ _ => zero_le)
            (f := fun β => ⨅ (g : Rd d → ℝ) (_ : IsWeakDerivative β (D j) g), eLpNorm g p volume) hβ
        _ ≤ S := Finset.single_le_sum (f := fun j => MemW.norm k p (D j))
            (fun _ _ => zero_le) (Finset.mem_univ j)
        _ ≤ _ := le_add_self
  · refine le_trans ?_ (hC (1 + d * b) (by omega) _)
    have h0 : (0 : Fin d → ℕ) ∈ MemW.multiIndices d (k + 1) := by
      rw [mem_multiIndices_iff]; simp [IsWeakDerivative.order]
    have hS : S ≤ ∑ _j : Fin d, ∑ _β ∈ MemW.multiIndices d k, T := by
      refine Finset.sum_le_sum fun j _ => ?_
      change ∑ β ∈ MemW.multiIndices d k,
        (⨅ (g : Rd d → ℝ) (_ : IsWeakDerivative β (D j) g), eLpNorm g p volume) ≤ _
      refine Finset.sum_le_sum fun β hβ => ?_
      rw [← iInf_isWeakDerivative_add_single (hD j)]
      refine hterm _ ?_
      rw [mem_multiIndices_iff] at hβ ⊢; rw [order_add_single]; omega
    calc eLpNorm F p volume + S ≤ T + ∑ _j : Fin d, ∑ _β ∈ MemW.multiIndices d k, T := by
          gcongr; rw [← iInf_isWeakDerivative_zero hF (p := p)]; exact hterm 0 h0
      _ = ((1 + d * b : ℕ) : ℝ≥0∞) * T := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring

/-- **Subgoal** (Theorem 2.6, T6.4: `𝓛^p_{k+1} = g_1 ⋆ 𝓛^p_k` (T1.4)). -/
theorem bessel_succ_iff {d : ℕ} {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p) {F : Rd d → ℝ} :
    F ∈ BesselSpace d (k + 1 : ℕ) (ENNReal.ofReal p) ↔
      ∃ G ∈ BesselSpace d k (ENNReal.ofReal p), F =ᵐ[volume] BesselSpace.potential d 1 G := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hcast : ((k + 1 : ℕ) : ℝ) = 1 + k := by push_cast; ring
  have hcongr : ∀ {G G' : Rd d → ℝ}, G =ᵐ[volume] G' →
      BesselSpace.potential d 1 G = BesselSpace.potential d 1 G' := fun {G G'} h => by
    funext x
    simp only [BesselSpace.potential, one_ne_zero, ite_false]
    exact integral_congr_ae (h.mono fun y hy => by simp only [hy])
  constructor
  · rintro ⟨f, hf, hF⟩
    refine ⟨BesselSpace.potential d k f, ⟨f, hf, EventuallyEq.rfl⟩, ?_⟩
    rw [hcast] at hF
    exact hF.trans (potential_potential one_pos hk0 hp1 hf).symm
  · rintro ⟨G, ⟨f, hf, hG⟩, hF⟩
    refine ⟨f, hf, ?_⟩
    rw [hcast]
    rw [hcongr hG] at hF
    exact hF.trans (potential_potential one_pos hk0 hp1 hf)

/-- **Subgoal** (Theorem 2.6, T6.5a: `g_α ⋆` maps `L^p` into `L^p`, `p ≥ 1` (Young, T1.2)). -/
theorem memLp_potential {d : ℕ} {α : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Rd d → ℝ}
    (hf : MemLp f p) : MemLp (BesselSpace.potential d α f) p := by
  have hle := BesselSpace.eLpNorm_potential_le hα hp hf
  rw [eLpNorm_besselKernel hα, one_mul] at hle
  exact memLp_iff.2 (hle.trans_lt hf.eLpNorm_lt_top)

/-- **Subgoal** (Theorem 2.6, T6.5b, our own argument; the paper cites [Ste70]: `R_j T` commutes
with `g_α ⋆` on `L^p`, `p > 1`: `-R_j T(g_α ⋆ h)` and `g_α ⋆ (-R_j T h)` are both `∂_j` of
`g_{1+α} ⋆ h` weakly (T4.4, T6.1, T1.4), so they agree a.e.). -/
theorem rieszTransform_steinOperator_potential {d : ℕ} (hd : 0 < d) (j : Fin d) {α : ℝ}
    (hα : 0 < α) {p : ℝ} (hp : 1 < p)
    {h : Rd d → ℝ} (hh : MemLp h (ENNReal.ofReal p)) :
    rieszTransform d j (steinOperator d (BesselSpace.potential d α h)) =ᵐ[volume]
      BesselSpace.potential d α (rieszTransform d j (steinOperator d h)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hgh := memLp_potential hα hp1 hh
  have h1h := memLp_potential one_pos hp1 hh
  obtain ⟨C, hC⟩ := memLp_rieszTransform hd j hp
  have hRT : MemLp (fun x => -rieszTransform d j (steinOperator d h) x) (ENNReal.ofReal p) :=
    (hC _ (eLpNorm_steinOperator_le hp1 hh).1).1.neg
  -- `∂_j (g_1 ⋆ (g_α ⋆ h)) = -R_j T (g_α ⋆ h)` (T4.4)
  have hA := isWeakDerivative_potential_one hd j hp hgh
  -- `∂_j (g_α ⋆ (g_1 ⋆ h)) = g_α ⋆ (-R_j T h)` (T4.4, T6.1)
  have hB := isWeakDerivative_potential hα hp h1h hRT (isWeakDerivative_potential_one hd j hp hh)
  -- both functions are `g_{1+α} ⋆ h` a.e.
  have hAB : BesselSpace.potential d 1 (BesselSpace.potential d α h) =ᵐ[volume]
      BesselSpace.potential d α (BesselSpace.potential d 1 h) :=
    (potential_potential one_pos hα hp1 hh).trans
      (by rw [add_comm]; exact (potential_potential hα one_pos hp1 hh).symm)
  have hu := IsWeakDerivative.ae_unique hA (isWeakDerivative_congr_ae_left hB hAB)
  filter_upwards [hu] with x hx
  have hneg : BesselSpace.potential d α (fun x => -rieszTransform d j (steinOperator d h) x) x =
      -BesselSpace.potential d α (rieszTransform d j (steinOperator d h)) x := by
    simp only [BesselSpace.potential, hα.ne', ite_false, mul_neg, integral_neg]
  rw [hneg] at hx
  exact neg_inj.1 hx

/-- **Subgoal** (Theorem 2.6, T6.5c, the identity inside T5.3: for `F ∈ W^{1,p}`, `p > 1`, with
weak derivatives `D_j = ∂_j F`, `F = g_1 ⋆ (g_1 ⋆ F + ∑_j R_j T D_j)` a.e.; the proof of T5.3
without the norm bound (T5.1, T5.2, T5.3a-c)). -/
theorem eq_potential_of_memW_one {d : ℕ} {p : ℝ} (hp : 1 < p) {F : Rd d → ℝ}
    (hF : MemW 1 (ENNReal.ofReal p) F)
    {D : Fin d → Rd d → ℝ} (hD : ∀ j, IsWeakDerivative (Pi.single j 1) F (D j)) :
    F =ᵐ[volume] BesselSpace.potential d 1 (fun x => BesselSpace.potential d 1 F x +
      ∑ j, rieszTransform d j (steinOperator d (D j)) x) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hP0 : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hR : ∀ j : Fin d, ∃ C : ℝ≥0, ∀ f : Rd d → ℝ, MemLp f (ENNReal.ofReal p) →
      MemLp (rieszTransform d j f) (ENNReal.ofReal p) ∧
        eLpNorm (rieszTransform d j f) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume :=
    fun j => memLp_rieszTransform (Fin.pos j) j hp
  choose CR hCR using hR
  set K : ℝ≥0 := 1 + ∑ j, 2 * CR j with hKdef
  have hFm : MemLp F (ENNReal.ofReal p) := hF.1
  have hord0 : IsWeakDerivative.order (0 : Fin d → ℕ) ≤ 1 := by
    simp [IsWeakDerivative.order]
  have hord1 : ∀ j : Fin d, IsWeakDerivative.order (Pi.single j 1 : Fin d → ℕ) ≤ 1 := by
    intro j; simp [IsWeakDerivative.order]
  have hDm : ∀ j, MemLp (D j) (ENNReal.ofReal p) := fun j => by
    obtain ⟨D', hD', hD'm⟩ := hF.2 (Pi.single j 1) (hord1 j)
    exact hD'm.ae_eq (IsWeakDerivative.ae_unique hD' (hD j))
  have hpot : ∀ f : Rd d → ℝ, MemLp f (ENNReal.ofReal p) →
      MemLp (BesselSpace.potential d 1 f) (ENNReal.ofReal p) := fun f hf => by
    have hle := BesselSpace.eLpNorm_potential_le one_pos hp1 hf
    rw [eLpNorm_besselKernel one_pos, one_mul] at hle
    exact memLp_iff.2 (hle.trans_lt hf.eLpNorm_lt_top)
  have hRT : ∀ j f, MemLp f (ENNReal.ofReal p) →
      MemLp (rieszTransform d j (steinOperator d f)) (ENNReal.ofReal p) := fun j f hf =>
    (hCR j _ (eLpNorm_steinOperator_le hp1 hf).1).1
  have hsum : ∀ G : Fin d → Rd d → ℝ, eLpNorm (fun x => ∑ j, G j x) (ENNReal.ofReal p) volume ≤
      ∑ j, eLpNorm (G j) (ENNReal.ofReal p) volume := fun G => by
    have := eLpNorm_sum_le (s := Finset.univ) (f := G) (μ := volume) hp1
    convert this using 2; funext x; simp [Finset.sum_apply]
  -- the density attached to `(a, Da)`: `g_1 ⋆ a + ∑_j R_j T (Da_j)`
  set S : (Rd d → ℝ) → (Fin d → Rd d → ℝ) → Rd d → ℝ := fun a Da x =>
    BesselSpace.potential d 1 a x + ∑ j, rieszTransform d j (steinOperator d (Da j)) x
    with hSdef
  have hSm : ∀ a Da, MemLp a (ENNReal.ofReal p) → (∀ j, MemLp (Da j) (ENNReal.ofReal p)) →
      MemLp (S a Da) (ENNReal.ofReal p) := fun a Da ha hDa =>
    (hpot a ha).add (memLp_finsetSum Finset.univ fun j _ => hRT j _ (hDa j))
  have hdiff : ∀ a Da, MemLp a (ENNReal.ofReal p) → (∀ j, MemLp (Da j) (ENNReal.ofReal p)) →
      eLpNorm (fun x => S a Da x - S F D x) (ENNReal.ofReal p) volume ≤
        eLpNorm (fun x => a x - F x) (ENNReal.ofReal p) volume +
          ∑ j, 2 * (CR j : ℝ≥0∞) * eLpNorm (fun x => Da j x - D j x) (ENNReal.ofReal p) volume := by
    intro a Da ha hDa
    have e : (fun x => S a Da x - S F D x) =
        (fun x => BesselSpace.potential d 1 a x - BesselSpace.potential d 1 F x) +
          fun x => ∑ j, (rieszTransform d j (steinOperator d (Da j)) x -
            rieszTransform d j (steinOperator d (D j)) x) := by
      funext x; simp only [hSdef, Pi.add_apply, Finset.sum_sub_distrib]; ring
    rw [e]
    refine (eLpNorm_add_le hp1).trans (add_le_add (eLpNorm_potential_one_sub_le hp1 ha hFm) ?_)
    refine (hsum fun j x => rieszTransform d j (steinOperator d (Da j)) x -
      rieszTransform d j (steinOperator d (D j)) x).trans (Finset.sum_le_sum fun j _ => ?_)
    exact eLpNorm_rieszTransform_steinOperator_sub_le (Fin.pos j) j hp (hCR j) (hDa j) (hDm j)
  -- the norm of the density `u = S F D`
  have hW0 : ∀ G : Rd d → ℝ, MemLp G (ENNReal.ofReal p) →
      eLpNorm G (ENNReal.ofReal p) volume ≤ MemW.norm 1 (ENNReal.ofReal p) G := fun G hG =>
    eLpNorm_le_memW_norm hord0 (isWeakDerivative_zero_self (hG.locallyIntegrable hp1))
  -- smooth approximants and their densities (T5.2)
  obtain ⟨ψ, hψ, hlim⟩ := exists_smooth_tendsto_memW hp.le hF
  set dψ : ℕ → Fin d → Rd d → ℝ := fun n j x => fderiv ℝ (ψ n) x (Rd.basisVec j) with hdψ
  have hψm : ∀ n, MemLp (ψ n) (ENNReal.ofReal p) := fun n =>
    (hψ n).1.continuous.memLp_of_hasCompactSupport (hψ n).2
  have hdψm : ∀ n j, MemLp (dψ n j) (ENNReal.ofReal p) := fun n j =>
    (((hψ n).1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hψ n).2.fderiv_apply (𝕜 := ℝ) _)
  have hψu : ∀ n, ψ n =ᵐ[volume] BesselSpace.potential d 1 (S (ψ n) (dψ n)) := fun n =>
    eq_potential_of_smooth_any_dim (hψ n).1 (hψ n).2
  have hWd : ∀ n j, eLpNorm (fun x => dψ n j x - D j x) (ENNReal.ofReal p) volume ≤
      MemW.norm 1 (ENNReal.ofReal p) (ψ n - F) := fun n j => by
    have h := isWeakDerivative_add
      (isWeakDerivative_single_of_contDiff ((hψ n).1.of_le (by exact_mod_cast le_top)) j)
      (isWeakDerivative_neg (hD j))
    have e1 : ψ n - F = ψ n + -F := sub_eq_add_neg _ _
    have e2 : (fun x => dψ n j x - D j x) =
        (fun x => fderiv ℝ (ψ n) x (Rd.basisVec j)) + -D j := by
      funext x; simp [hdψ, sub_eq_add_neg]
    rw [e1, e2]
    exact eLpNorm_le_memW_norm (hord1 j) h
  have hun : ∀ n, eLpNorm (fun x => S (ψ n) (dψ n) x - S F D x) (ENNReal.ofReal p) volume ≤
      K * MemW.norm 1 (ENNReal.ofReal p) (ψ n - F) := fun n => by
    refine (hdiff _ _ (hψm n) (hdψm n)).trans ?_
    calc _ ≤ MemW.norm 1 (ENNReal.ofReal p) (ψ n - F) +
          ∑ j, 2 * (CR j : ℝ≥0∞) * MemW.norm 1 (ENNReal.ofReal p) (ψ n - F) :=
          add_le_add (hW0 _ ((hψm n).sub hFm)) (Finset.sum_le_sum fun j _ => by
            gcongr; exact hWd n j)
      _ = K * MemW.norm 1 (ENNReal.ofReal p) (ψ n - F) := by
          rw [hKdef, ← Finset.sum_mul]; push_cast; ring
  -- `F = g_1 ⋆ u` a.e., by letting `n → ∞`
  have huM := hSm F D hFm hDm
  have hle : ∀ n, eLpNorm (fun x => F x - BesselSpace.potential d 1 (S F D) x)
      (ENNReal.ofReal p) volume ≤ MemW.norm 1 (ENNReal.ofReal p) (ψ n - F) +
        K * MemW.norm 1 (ENNReal.ofReal p) (ψ n - F) := fun n => by
    have hae : (fun x => F x - BesselSpace.potential d 1 (S F D) x) =ᵐ[volume]
        (fun x => F x - ψ n x) + fun x => BesselSpace.potential d 1 (S (ψ n) (dψ n)) x -
          BesselSpace.potential d 1 (S F D) x := by
      filter_upwards [hψu n] with x hx
      simp only [Pi.add_apply]; rw [hx]; ring
    rw [eLpNorm_congr_ae hae]
    refine (eLpNorm_add_le hp1).trans (add_le_add ?_ ?_)
    · exact (le_of_eq (eLpNorm_sub_comm F (ψ n) _ _)).trans (hW0 _ ((hψm n).sub hFm))
    · exact (eLpNorm_potential_one_sub_le hp1 (hSm _ _ (hψm n) (hdψm n)) huM).trans (hun n)
  have htend : Tendsto (fun n => MemW.norm 1 (ENNReal.ofReal p) (ψ n - F) +
      K * MemW.norm 1 (ENNReal.ofReal p) (ψ n - F)) atTop (𝓝 0) := by
    simpa using hlim.add (ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.coe_ne_top))
  have h0 := le_antisymm (ge_of_tendsto' htend hle) zero_le
  have hz := (eLpNorm_eq_zero_iff hP0).1 h0
  have hFu : F =ᵐ[volume] BesselSpace.potential d 1 (S F D) := by
    filter_upwards [hz] with x hx
    exact sub_eq_zero.1 hx
  exact hFu

/-- **Subgoal** (Theorem 2.6, T6.5d: linearity a.e. for finite sums, as T1.6a:
`g_α ⋆ (a + ∑_j b_j) = g_α ⋆ a + ∑_j g_α ⋆ b_j` a.e. for `a, b_j ∈ L^p`, `p ≥ 1`). -/
theorem potential_add_sum_ae {d : ℕ} {α : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp : 1 ≤ p) {a : Rd d → ℝ}
    {b : Fin d → Rd d → ℝ} (ha : MemLp a p) (hb : ∀ j, MemLp (b j) p) :
    BesselSpace.potential d α (fun x => a x + ∑ j, b j x) =ᵐ[volume]
      fun x => BesselSpace.potential d α a x + ∑ j, BesselSpace.potential d α (b j) x := by
  have hK := besselKernel.integrable (d := d) hα
  filter_upwards [ae_convolutionExistsAt_of_memLp hK hp ha,
    ae_all_iff.2 fun j => ae_convolutionExistsAt_of_memLp hK hp (hb j)] with x h1 h2
  rw [convolutionExistsAt_iff_integrable_swap] at h1
  have h2' := fun j => (convolutionExistsAt_iff_integrable_swap).1 (h2 j)
  simp only [ContinuousLinearMap.mul_apply'] at h1 h2'
  simp only [BesselSpace.potential, hα.ne', ite_false]
  rw [← integral_finsetSum _ fun j _ => h2' j, ← integral_add h1 (integrable_finsetSum _
    fun j _ => h2' j)]
  congr 1 with y
  rw [mul_add, Finset.mul_sum]

/-- **Subgoal** (Theorem 2.6, T6.5: inductive step for membership: `𝓛^p_k = W^{k,p}` implies
`𝓛^p_{k+1} = W^{k+1,p}` (T6.1, T6.2, T6.4, T4.4, T5.3)). -/
theorem mem_iff_succ {d : ℕ} {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p)
    (ih : ∀ F : Rd d → ℝ, F ∈ BesselSpace d k (ENNReal.ofReal p) ↔ MemW k (ENNReal.ofReal p) F) :
    ∀ F : Rd d → ℝ, F ∈ BesselSpace d (k + 1 : ℕ) (ENNReal.ofReal p) ↔
      MemW (k + 1) (ENNReal.ofReal p) F := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hcast : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
  have hRT : ∀ j : Fin d, ∀ f : Rd d → ℝ, MemLp f (ENNReal.ofReal p) →
      MemLp (rieszTransform d j (steinOperator d f)) (ENNReal.ofReal p) := fun j f hf => by
    obtain ⟨C, hC⟩ := memLp_rieszTransform (Fin.pos j) j hp
    exact (hC _ (eLpNorm_steinOperator_le hp1 hf).1).1
  have hcongr : ∀ {G G' : Rd d → ℝ}, G =ᵐ[volume] G' →
      BesselSpace.potential d 1 G = BesselSpace.potential d 1 G' := fun {G G'} h => by
    funext x
    simp only [BesselSpace.potential, one_ne_zero, ite_false]
    exact integral_congr_ae (h.mono fun y hy => by simp only [hy])
  obtain ⟨C1, hC1⟩ := memW_one_of_bessel (d := d) hp
  intro F
  rw [memW_succ_iff hp1]
  constructor
  · -- `𝓛^p_{k+1} ⊂ W^{k+1,p}`: `∂_j F = g_k ⋆ (-R_j T f)` (T4.4, T6.1)
    rintro ⟨f, hf, hF⟩
    rw [hcast] at hF
    have h1f := memLp_potential one_pos hp1 hf
    refine ⟨(hC1 F ⟨BesselSpace.potential d k f, memLp_potential hk0 hp1 hf,
      hF.trans (by rw [add_comm]; exact (potential_potential one_pos hk0 hp1 hf).symm)⟩).1,
      fun j => ?_⟩
    have hR := (hRT j f hf).neg
    refine ⟨BesselSpace.potential d k (fun x => -rieszTransform d j (steinOperator d f) x),
      ?_, (ih _).1 ⟨_, hR, EventuallyEq.rfl⟩⟩
    have hW := isWeakDerivative_potential hk0 hp h1f hR
      (isWeakDerivative_potential_one (Fin.pos j) j hp hf)
    exact isWeakDerivative_congr_ae_left hW (hF.trans (potential_potential hk0 one_pos hp1 hf).symm)
  · -- `W^{k+1,p} ⊂ 𝓛^p_{k+1}`: `F = g_1 ⋆ u`, `u = g_1 ⋆ F + ∑_j R_j T(∂_j F) ∈ 𝓛^p_k`
    -- (T5.3, T6.5b, T6.4)
    rintro ⟨hF1, hder⟩
    choose D hD hDk using hder
    have hFk : MemW k (ENNReal.ofReal p) F :=
      ⟨hF1.1, fun α hα => (memW_succ_iff hp1).2 ⟨hF1, fun j => ⟨D j, hD j, hDk j⟩⟩ |>.2 α
        (hα.trans (Nat.le_succ k))⟩
    obtain ⟨f0, hf0, hF0⟩ := (ih F).2 hFk
    choose h hh hDh using fun j => (ih (D j)).2 (hDk j)
    -- the weak derivatives `g_k ⋆ h_j` of `F`
    have hD' : ∀ j, IsWeakDerivative (Pi.single j 1) F (BesselSpace.potential d k (h j)) :=
      fun j => by
        obtain ⟨hl, hgl, hI⟩ := hD j
        refine ⟨hl, hgl.congr (hDh j), fun φ hφ hφc => ?_⟩
        rw [hI φ hφ hφc]
        congr 1
        exact integral_congr_ae ((hDh j).mono fun y hy => by simp only [hy])
    have hFu := eq_potential_of_memW_one hp hF1 hD'
    refine (bessel_succ_iff hk hp).2 ⟨_, ⟨fun x => BesselSpace.potential d 1 f0 x +
      ∑ j, rieszTransform d j (steinOperator d (h j)) x,
      (memLp_potential one_pos hp1 hf0).add (memLp_finsetSum _ fun j _ => hRT j _ (hh j)), ?_⟩,
      hFu⟩
    -- `u = g_k ⋆ (g_1 ⋆ f_0 + ∑_j R_j T h_j)` a.e.
    have hsum := potential_add_sum_ae hk0 hp1 (memLp_potential one_pos hp1 hf0)
      (fun j => hRT j _ (hh j))
    have hA : BesselSpace.potential d 1 F =ᵐ[volume]
        BesselSpace.potential d k (BesselSpace.potential d 1 f0) := by
      rw [hcongr hF0]
      exact (potential_potential one_pos hk0 hp1 hf0).trans
        (by rw [add_comm]; exact (potential_potential hk0 one_pos hp1 hf0).symm)
    have hB : ∀ j, rieszTransform d j (steinOperator d (BesselSpace.potential d k (h j)))
        =ᵐ[volume] BesselSpace.potential d k (rieszTransform d j (steinOperator d (h j))) :=
      fun j => rieszTransform_steinOperator_potential (Fin.pos j) j hk0 hp (hh j)
    filter_upwards [hsum, hA, ae_all_iff.2 hB] with x hx hAx hBx
    rw [hx, hAx, Finset.sum_congr rfl fun j _ => hBx j]

/-- **Subgoal** (Theorem 2.6, T6.6a: `‖F‖_{W^{k,p}} ≤ ‖F‖_{W^{k+1,p}}`, since every multi-index
with `|α| ≤ k` has `|α| ≤ k + 1` (T6.3a)). -/
theorem memW_norm_le_succ {d : ℕ} (k : ℕ) (p : ℝ≥0∞) (F : Rd d → ℝ) :
    MemW.norm k p F ≤ MemW.norm (k + 1) p F := by
  unfold MemW.norm
  refine Finset.sum_le_sum_of_subset fun α hα => mem_multiIndices_iff.2 ?_
  have := mem_multiIndices_iff.1 hα
  omega

/-- **Subgoal** (Theorem 2.6, T6.6b: `F ∈ W^{k,p}` has finite Sobolev norm: each term is at most
`‖g‖_p < ∞` for an `L^p` weak derivative `g`). -/
theorem memW_norm_lt_top {d : ℕ} {k : ℕ} {p : ℝ≥0∞} {F : Rd d → ℝ} (hF : MemW k p F) :
    MemW.norm k p F < ⊤ := by
  unfold MemW.norm
  refine ENNReal.sum_lt_top.2 fun α hα => ?_
  obtain ⟨g, hg, hgp⟩ := hF.2 α (mem_multiIndices_iff.1 hα)
  exact (iInf₂_le g hg).trans_lt hgp.eLpNorm_lt_top

/-- **Subgoal** (Theorem 2.6, T6.6c: a finite `𝓛^p_α` norm comes from a representation
`F = g_α ⋆ f`, `f ∈ L^p` (the infimum over the empty set is `∞`)). -/
theorem exists_rep_of_norm_lt_top {d : ℕ} {α : ℝ} {p : ℝ≥0∞} {F : Rd d → ℝ}
    (h : BesselSpace.norm α p F < ⊤) :
    ∃ f : Rd d → ℝ, MemLp f p ∧ F =ᵐ[volume] BesselSpace.potential d α f := by
  unfold BesselSpace.norm at h
  obtain ⟨f, hf⟩ := iInf_lt_iff.1 h
  obtain ⟨hfm, hf⟩ := iInf_lt_iff.1 hf
  obtain ⟨hF, -⟩ := iInf_lt_iff.1 hf
  exact ⟨f, hfm, hF⟩

/-- **Subgoal** (Theorem 2.6, T6.6d: `R_j T` is bounded on `L^p`, `1 < p < ∞`, with one constant
for all `j` (T2.9, T3.4)). -/
theorem rieszStein_bound {d : ℕ} {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ (j : Fin d) (f : Rd d → ℝ), MemLp f (ENNReal.ofReal p) →
      MemLp (rieszTransform d j (steinOperator d f)) (ENNReal.ofReal p) ∧
        eLpNorm (rieszTransform d j (steinOperator d f)) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hR : ∀ j : Fin d, ∃ C : ℝ≥0, ∀ f : Rd d → ℝ, MemLp f (ENNReal.ofReal p) →
      MemLp (rieszTransform d j f) (ENNReal.ofReal p) ∧
        eLpNorm (rieszTransform d j f) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume :=
    fun j => memLp_rieszTransform (Fin.pos j) j hp
  choose CR hCR using hR
  refine ⟨∑ j, 2 * CR j, fun j f hf => ?_⟩
  obtain ⟨hTm, hTle⟩ := eLpNorm_steinOperator_le hp1 hf
  obtain ⟨hm, hle⟩ := hCR j _ hTm
  refine ⟨hm, hle.trans ?_⟩
  calc (CR j : ℝ≥0∞) * eLpNorm (steinOperator d f) (ENNReal.ofReal p) volume
      ≤ CR j * (2 * eLpNorm f (ENNReal.ofReal p) volume) := by gcongr
    _ = ((2 * CR j : ℝ≥0) : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by push_cast; ring
    _ ≤ _ := by
        gcongr
        exact Finset.single_le_sum (f := fun j => 2 * CR j) (fun _ _ => zero_le)
          (Finset.mem_univ j)

/-- **Subgoal** (Theorem 2.6, T6.6e: `‖F‖_{𝓛^p_{k+1}} ≲ ‖F‖_{W^{k+1,p}}`. With `F = g_k ⋆ f_0`,
`∂_j F = g_k ⋆ h_j` (induction hypothesis), T5.3 gives `F = g_{k+1} ⋆ w`,
`w = g_1 ⋆ f_0 + ∑_j R_j T h_j`, so `‖F‖_{𝓛^p_{k+1}} = ‖w‖_p ≤ ‖F‖_{𝓛^p_k} + C ∑_j ‖∂_j F‖_{𝓛^p_k}`
(T1.7, T6.6d), then the induction hypothesis and T6.3). -/
theorem bessel_norm_succ_le {d : ℕ} {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p)
    (ih : ∃ C₁ C₂ : ℝ≥0, 0 < C₁ ∧ 0 < C₂ ∧ ∀ F : Rd d → ℝ, MemW k (ENNReal.ofReal p) F →
      BesselSpace.norm (k : ℝ) (ENNReal.ofReal p) F ≤ C₁ * MemW.norm k (ENNReal.ofReal p) F ∧
      MemW.norm k (ENNReal.ofReal p) F ≤ C₂ * BesselSpace.norm (k : ℝ) (ENNReal.ofReal p) F) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ F : Rd d → ℝ, MemW (k + 1) (ENNReal.ofReal p) F →
      BesselSpace.norm ((k + 1 : ℕ) : ℝ) (ENNReal.ofReal p) F ≤
        C * MemW.norm (k + 1) (ENNReal.ofReal p) F := by
  obtain ⟨C₁, C₂, hC₁, -, hih⟩ := ih
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hcast : ((k + 1 : ℕ) : ℝ) = 1 + k := by push_cast; ring
  have hcongr : ∀ {G G' : Rd d → ℝ}, G =ᵐ[volume] G' →
      BesselSpace.potential d 1 G = BesselSpace.potential d 1 G' := fun {G G'} h => by
    funext x
    simp only [BesselSpace.potential, one_ne_zero, ite_false]
    exact integral_congr_ae (h.mono fun y hy => by simp only [hy])
  obtain ⟨C3, -, h63⟩ := memW_norm_succ_equiv (d := d) k hp1
  obtain ⟨CR, hCR⟩ := rieszStein_bound (d := d) hp
  refine ⟨C₁ + CR * C₁ * C3, lt_of_lt_of_le hC₁ le_self_add, fun F hF => ?_⟩
  set N := MemW.norm (k + 1) (ENNReal.ofReal p) F with hN
  obtain ⟨hF1, hder⟩ := (memW_succ_iff hp1).1 hF
  choose D hD hDk using hder
  have hFk : MemW k (ENNReal.ofReal p) F := ⟨hF1.1, fun α hα => hF.2 α (by omega)⟩
  -- `F = g_k ⋆ f_0`, `∂_j F = g_k ⋆ h_j` (induction hypothesis, finite norms)
  obtain ⟨f0, hf0, hF0⟩ := exists_rep_of_norm_lt_top ((hih F hFk).1.trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (memW_norm_lt_top hFk)))
  choose h hh hDh using fun j => exists_rep_of_norm_lt_top ((hih _ (hDk j)).1.trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (memW_norm_lt_top (hDk j))))
  have hD' : ∀ j, IsWeakDerivative (Pi.single j 1) F (BesselSpace.potential d k (h j)) :=
    fun j => by
      obtain ⟨hl, hgl, hI⟩ := hD j
      refine ⟨hl, hgl.congr (hDh j), fun φ hφ hφc => ?_⟩
      rw [hI φ hφ hφc]
      congr 1
      exact integral_congr_ae ((hDh j).mono fun y hy => by simp only [hy])
  -- T5.3: `F = g_1 ⋆ (g_1 ⋆ F + ∑_j R_j T ∂_j F) = g_{k+1} ⋆ w`
  have hFu := eq_potential_of_memW_one hp hF1 hD'
  set w : Rd d → ℝ := fun x => BesselSpace.potential d 1 f0 x +
    ∑ j, rieszTransform d j (steinOperator d (h j)) x with hwdef
  have hw : MemLp w (ENNReal.ofReal p) :=
    (memLp_potential one_pos hp1 hf0).add (memLp_finsetSum _ fun j _ => (hCR j _ (hh j)).1)
  have hsum := potential_add_sum_ae hk0 hp1 (memLp_potential one_pos hp1 hf0)
    (fun j => (hCR j _ (hh j)).1)
  have hA : BesselSpace.potential d 1 F =ᵐ[volume]
      BesselSpace.potential d k (BesselSpace.potential d 1 f0) := by
    rw [hcongr hF0]
    exact (potential_potential one_pos hk0 hp1 hf0).trans
      (by rw [add_comm]; exact (potential_potential hk0 one_pos hp1 hf0).symm)
  have hB : ∀ j, rieszTransform d j (steinOperator d (BesselSpace.potential d k (h j)))
      =ᵐ[volume] BesselSpace.potential d k (rieszTransform d j (steinOperator d (h j))) :=
    fun j => rieszTransform_steinOperator_potential (Fin.pos j) j hk0 hp (hh j)
  have hu : (fun x => BesselSpace.potential d 1 F x + ∑ j, rieszTransform d j
      (steinOperator d (BesselSpace.potential d k (h j))) x) =ᵐ[volume]
        BesselSpace.potential d k w := by
    filter_upwards [hsum, hA, ae_all_iff.2 hB] with x hx hAx hBx
    rw [hx, hAx, Finset.sum_congr rfl fun j _ => hBx j]
  have hrep : F =ᵐ[volume] BesselSpace.potential d ((k + 1 : ℕ) : ℝ) w := by
    rw [hcast]
    exact hFu.trans (by rw [hcongr hu]; exact potential_potential one_pos hk0 hp1 hw)
  rw [norm_potential (by positivity) hp hw hrep]
  -- `‖w‖_p ≤ ‖f_0‖_p + C ∑_j ‖h_j‖_p` (Young, T6.6d), then T1.7, the induction hypothesis, T6.3
  have hf0n : eLpNorm (BesselSpace.potential d 1 f0) (ENNReal.ofReal p) volume ≤
      eLpNorm f0 (ENNReal.ofReal p) volume := by
    have := BesselSpace.eLpNorm_potential_le one_pos hp1 hf0
    rwa [eLpNorm_besselKernel one_pos, one_mul] at this
  have hsfun : (fun x => ∑ j, rieszTransform d j (steinOperator d (h j)) x) =
      ∑ j, rieszTransform d j (steinOperator d (h j)) := by
    funext x; simp [Finset.sum_apply]
  have hSn : eLpNorm (fun x => ∑ j, rieszTransform d j (steinOperator d (h j)) x)
      (ENNReal.ofReal p) volume ≤ ∑ j, CR * eLpNorm (h j) (ENNReal.ofReal p) volume := by
    rw [hsfun]
    refine (eLpNorm_sum_le hp1).trans ?_
    exact Finset.sum_le_sum fun j _ => (hCR j _ (hh j)).2
  have hf0B : eLpNorm f0 (ENNReal.ofReal p) volume ≤ C₁ * N := by
    rw [← norm_potential hk0 hp hf0 hF0]
    exact (hih F hFk).1.trans (by gcongr; exact memW_norm_le_succ k _ F)
  have hhB : ∀ j, eLpNorm (h j) (ENNReal.ofReal p) volume ≤
      C₁ * MemW.norm k (ENNReal.ofReal p) (D j) := fun j => by
    rw [← norm_potential hk0 hp (hh j) (hDh j)]
    exact (hih _ (hDk j)).1
  calc eLpNorm w (ENNReal.ofReal p) volume
      ≤ eLpNorm (BesselSpace.potential d 1 f0) (ENNReal.ofReal p) volume +
          eLpNorm (fun x => ∑ j, rieszTransform d j (steinOperator d (h j)) x)
            (ENNReal.ofReal p) volume :=
        eLpNorm_add_le (f := BesselSpace.potential d 1 f0)
          (g := fun x => ∑ j, rieszTransform d j (steinOperator d (h j)) x) hp1
    _ ≤ C₁ * N + ∑ j, CR * (C₁ * MemW.norm k (ENNReal.ofReal p) (D j)) := by
        refine add_le_add (hf0n.trans hf0B) (hSn.trans (Finset.sum_le_sum fun j _ => ?_))
        gcongr
        exact hhB j
    _ = C₁ * N + CR * C₁ * ∑ j, MemW.norm k (ENNReal.ofReal p) (D j) := by
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ C₁ * N + CR * C₁ * (C3 * N) := by
        gcongr
        exact le_add_self.trans (h63 F D hD).2
    _ = ↑(C₁ + CR * C₁ * C3) * N := by push_cast; ring

/-- **Subgoal** (Theorem 2.6, T6.6f: `‖F‖_{W^{k+1,p}} ≲ ‖F‖_{𝓛^p_{k+1}}`. With `F = g_{k+1} ⋆ f`,
`∂_j F = g_k ⋆ (-R_j T f)` (T4.4, T6.1, uniqueness of weak derivatives), so by T6.3, Young and
the induction hypothesis `‖F‖_{W^{k+1,p}} ≲ ‖f‖_p + ∑_j ‖R_j T f‖_p ≲ ‖f‖_p`, and
`‖f‖_p = ‖F‖_{𝓛^p_{k+1}}` (T1.7)). -/
theorem memW_norm_succ_le {d : ℕ} {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p)
    (ih : ∃ C₁ C₂ : ℝ≥0, 0 < C₁ ∧ 0 < C₂ ∧ ∀ F : Rd d → ℝ, MemW k (ENNReal.ofReal p) F →
      BesselSpace.norm (k : ℝ) (ENNReal.ofReal p) F ≤ C₁ * MemW.norm k (ENNReal.ofReal p) F ∧
      MemW.norm k (ENNReal.ofReal p) F ≤ C₂ * BesselSpace.norm (k : ℝ) (ENNReal.ofReal p) F) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ F : Rd d → ℝ, MemW (k + 1) (ENNReal.ofReal p) F →
      MemW.norm (k + 1) (ENNReal.ofReal p) F ≤
        C * BesselSpace.norm ((k + 1 : ℕ) : ℝ) (ENNReal.ofReal p) F := by
  obtain ⟨C₁, C₂, -, -, hih⟩ := ih
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hcast : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
  obtain ⟨C3, hC3, h63⟩ := memW_norm_succ_equiv (d := d) k hp1
  obtain ⟨CR, hCR⟩ := rieszStein_bound (d := d) hp
  have hCpos : 0 < C3 * (1 + d * (C₂ * CR)) := mul_pos hC3 (lt_of_lt_of_le one_pos le_self_add)
  refine ⟨C3 * (1 + d * (C₂ * CR)), hCpos, fun F hF => ?_⟩
  rcases eq_or_ne (BesselSpace.norm ((k + 1 : ℕ) : ℝ) (ENNReal.ofReal p) F) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hCpos.ne')]
    exact le_top
  -- `F = g_{k+1} ⋆ f` and `‖F‖_{𝓛^p_{k+1}} = ‖f‖_p` (T1.7)
  obtain ⟨f, hf, hFf⟩ := exists_rep_of_norm_lt_top (lt_top_iff_ne_top.2 hfin)
  rw [norm_potential (by positivity) hp hf hFf]
  rw [hcast] at hFf
  obtain ⟨hF1, hder⟩ := (memW_succ_iff hp1).1 hF
  choose D hD hDk using hder
  -- `∂_j F = g_k ⋆ (-R_j T f)` (T4.4, T6.1, uniqueness of weak derivatives)
  have h1f := memLp_potential one_pos hp1 hf
  have hDe : ∀ j, D j =ᵐ[volume]
      BesselSpace.potential d k (fun x => -rieszTransform d j (steinOperator d f) x) := by
    intro j
    have hW := isWeakDerivative_potential hk0 hp h1f (hCR j f hf).1.neg
      (isWeakDerivative_potential_one (Fin.pos j) j hp hf)
    exact IsWeakDerivative.ae_unique (hD j) (isWeakDerivative_congr_ae_left hW
      (hFf.trans (potential_potential hk0 one_pos hp1 hf).symm))
  -- the induction hypothesis and the `L^p` bound for `R_j T`
  have hDn : ∀ j, MemW.norm k (ENNReal.ofReal p) (D j) ≤
      C₂ * (CR * eLpNorm f (ENNReal.ofReal p) volume) := by
    intro j
    refine (hih _ (hDk j)).2.trans ?_
    gcongr
    refine iInf_le_of_le _ (iInf_le_of_le (hCR j f hf).1.neg (iInf_le_of_le (hDe j) ?_))
    exact (eLpNorm_neg (rieszTransform d j (steinOperator d f)) _ _).le.trans (hCR j f hf).2
  -- Young: `‖F‖_p ≤ ‖f‖_p`
  have hFn : eLpNorm F (ENNReal.ofReal p) volume ≤ eLpNorm f (ENNReal.ofReal p) volume := by
    rw [eLpNorm_congr_ae hFf]
    have := BesselSpace.eLpNorm_potential_le (by positivity : (0 : ℝ) < k + 1) hp1 hf
    rwa [eLpNorm_besselKernel (by positivity), one_mul] at this
  -- T6.3
  calc MemW.norm (k + 1) (ENNReal.ofReal p) F
      ≤ C3 * (eLpNorm F (ENNReal.ofReal p) volume + ∑ j, MemW.norm k (ENNReal.ofReal p) (D j)) :=
        (h63 F D hD).1
    _ ≤ C3 * (eLpNorm f (ENNReal.ofReal p) volume +
          ∑ _j : Fin d, C₂ * (CR * eLpNorm f (ENNReal.ofReal p) volume)) := by
        gcongr with j
        exact hDn j
    _ = ↑(C3 * (1 + d * (C₂ * CR))) * eLpNorm f (ENNReal.ofReal p) volume := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **Subgoal** (Theorem 2.6, T6.6: inductive step for the norm equivalence (T6.3, T1.7,
T4.5, T5.3)). -/
theorem norm_equiv_succ {d : ℕ} {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p)
    (ih : ∃ C₁ C₂ : ℝ≥0, 0 < C₁ ∧ 0 < C₂ ∧ ∀ F : Rd d → ℝ, MemW k (ENNReal.ofReal p) F →
      BesselSpace.norm (k : ℝ) (ENNReal.ofReal p) F ≤ C₁ * MemW.norm k (ENNReal.ofReal p) F ∧
      MemW.norm k (ENNReal.ofReal p) F ≤ C₂ * BesselSpace.norm (k : ℝ) (ENNReal.ofReal p) F) :
    ∃ C₁ C₂ : ℝ≥0, 0 < C₁ ∧ 0 < C₂ ∧ ∀ F : Rd d → ℝ, MemW (k + 1) (ENNReal.ofReal p) F →
      BesselSpace.norm ((k + 1 : ℕ) : ℝ) (ENNReal.ofReal p) F ≤
          C₁ * MemW.norm (k + 1) (ENNReal.ofReal p) F ∧
        MemW.norm (k + 1) (ENNReal.ofReal p) F ≤
          C₂ * BesselSpace.norm ((k + 1 : ℕ) : ℝ) (ENNReal.ofReal p) F := by
  obtain ⟨C₁, h1, hA⟩ := bessel_norm_succ_le hk hp ih
  obtain ⟨C₂, h2, hB⟩ := memW_norm_succ_le hk hp ih
  exact ⟨C₁, C₂, h1, h2, fun F hF => ⟨hA F hF, hB F hF⟩⟩

/-! ### T7. Dimension zero and assembly -/

/-- **Subgoal** (Theorem 2.6, T7.1a: Lebesgue measure on the point `ℝ⁰` is a probability measure,
`|ℝ⁰| = 1`). -/
theorem isProbabilityMeasure_volume_dim_zero : IsProbabilityMeasure (volume : Measure (Rd 0)) := by
  refine ⟨?_⟩
  have h := (PiLp.volume_preserving_ofLp (ι := Fin 0)).measure_preimage
    (s := (univ : Set (Fin 0 → ℝ))) MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at h
  rw [h, MeasureTheory.volume_pi, Measure.pi_univ]
  simp

/-- **Subgoal** (Theorem 2.6, T7.1b: `∫_{ℝ⁰} g_α = ĝ_α(0) = 1`). -/
theorem integral_besselKernel_dim_zero {α : ℝ} (hα : 0 < α) :
    ∫ x : Rd 0, besselKernel 0 α x = 1 := by
  have h := besselKernel.fourier_eq (d := 0) hα 0
  simp only [inner_zero_right, mul_zero, neg_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Real.one_rpow, Complex.ofReal_one] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- **Subgoal** (Theorem 2.6, T7.1c: in dimension `0`, `g_α = δ`, i.e. `g_α ⋆ f = f` for `α > 0`).
-/
theorem potential_dim_zero {α : ℝ} (hα : 0 < α) (f : Rd 0 → ℝ) :
    BesselSpace.potential 0 α f = f := by
  funext x
  simp only [BesselSpace.potential, hα.ne', ite_false]
  calc ∫ y, besselKernel 0 α (x - y) * f y = ∫ y, besselKernel 0 α y * f x := by
        congr 1 with y; rw [Subsingleton.elim (x - y) y, Subsingleton.elim y x]
    _ = f x := by rw [integral_mul_const, integral_besselKernel_dim_zero hα, one_mul]

/-- **Subgoal** (Theorem 2.6, T7.1d: every function on `ℝ⁰` is in `L^p`). -/
theorem memLp_dim_zero (p : ℝ≥0∞) (F : Rd 0 → ℝ) : MemLp F p := by
  have := isProbabilityMeasure_volume_dim_zero
  have : F = fun _ => F 0 := funext fun x => by rw [Subsingleton.elim x 0]
  rw [this]; exact memLp_const _

/-- **Subgoal** (Theorem 2.6, T7.1e: on `ℝ⁰` the only multi-index is `0` and `D^0 F = F`: any weak
derivative of `F` equals `F`). -/
theorem eq_of_isWeakDerivative_dim_zero {α : Fin 0 → ℕ} {F g : Rd 0 → ℝ}
    (h : IsWeakDerivative α F g) : g = F := by
  obtain ⟨-, -, h⟩ := h
  have hα : α = 0 := Subsingleton.elim _ _
  subst hα
  have : Finite (Rd 0) := Finite.of_subsingleton
  have h1 := h (fun _ => 1) contDiff_const (Set.toFinite _).isCompact
  have hc : ∀ G : Rd 0 → ℝ, G = fun _ => G 0 := fun G => funext fun x => by
    rw [Subsingleton.elim x 0]
  simp only [IsWeakDerivative.testDeriv_zero, IsWeakDerivative.order, Finset.univ_eq_empty,
    Finset.sum_empty, pow_zero, one_mul, mul_one] at h1
  rw [hc F, hc g] at h1
  have := isProbabilityMeasure_volume_dim_zero
  have hr : (volume : Measure (Rd 0)).real univ = 1 := by simp [Measure.real]
  simp only [integral_const, hr, one_smul] at h1
  rw [hc F, hc g, h1]

/-- **Subgoal** (Theorem 2.6, T7.1f: the multi-indices on `ℝ⁰` with `|α| ≤ k` are `{0}`). -/
theorem multiIndices_dim_zero (k : ℕ) : MemW.multiIndices 0 k = {0} :=
  Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_image.2
    ⟨fun i => i.elim0, Finset.mem_univ _, Subsingleton.elim _ _⟩,
      by simp [IsWeakDerivative.order]⟩, fun _ _ => Subsingleton.elim _ _⟩

/-- **Subgoal** (Theorem 2.6, T7.1: dimension `d = 0`: `g_α = δ`, `𝓛^p_k = L^p = W^{k,p}` with
equal norms). -/
theorem dim_zero {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p) :
    (∀ F : Rd 0 → ℝ, F ∈ BesselSpace 0 k (ENNReal.ofReal p) ↔ MemW k (ENNReal.ofReal p) F) ∧
    ∃ C₁ C₂ : ℝ≥0, 0 < C₁ ∧ 0 < C₂ ∧ ∀ F : Rd 0 → ℝ, MemW k (ENNReal.ofReal p) F →
      BesselSpace.norm (k : ℝ) (ENNReal.ofReal p) F ≤ C₁ * MemW.norm k (ENNReal.ofReal p) F ∧
      MemW.norm k (ENNReal.ofReal p) F ≤ C₂ * BesselSpace.norm (k : ℝ) (ENNReal.ofReal p) F := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set q := ENNReal.ofReal p with hq_def
  have hq : 1 ≤ q := by rw [hq_def, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hself : ∀ F : Rd 0 → ℝ, IsWeakDerivative 0 F F := fun F =>
    isWeakDerivative_zero_self ((memLp_dim_zero q F).locallyIntegrable hq)
  have hpot : ∀ F : Rd 0 → ℝ, F =ᵐ[volume] BesselSpace.potential 0 k F := fun F => by
    rw [potential_dim_zero hk0]
  have hbes : ∀ F : Rd 0 → ℝ, F ∈ BesselSpace 0 k q := fun F => ⟨F, memLp_dim_zero q F, hpot F⟩
  have hmemW : ∀ F : Rd 0 → ℝ, MemW k q F := fun F =>
    ⟨memLp_dim_zero q F, fun α _ =>
      ⟨F, by rw [Subsingleton.elim α 0]; exact hself F, memLp_dim_zero q F⟩⟩
  have hbnorm : ∀ F : Rd 0 → ℝ, BesselSpace.norm (k : ℝ) q F = eLpNorm F q volume := fun F => by
    apply le_antisymm
    · exact iInf₂_le_of_le F (memLp_dim_zero q F) (iInf_le_of_le (hpot F) le_rfl)
    · refine le_iInf fun f => le_iInf fun _ => le_iInf fun hF => ?_
      rw [potential_dim_zero hk0] at hF
      exact (eLpNorm_congr_ae hF).le
  have hwnorm : ∀ F : Rd 0 → ℝ, MemW.norm k q F = eLpNorm F q volume := fun F => by
    rw [MemW.norm, multiIndices_dim_zero, Finset.sum_singleton]
    apply le_antisymm
    · exact iInf₂_le_of_le F (hself F) le_rfl
    · refine le_iInf fun g => le_iInf fun hg => ?_
      rw [eq_of_isWeakDerivative_dim_zero hg]
  refine ⟨fun F => iff_of_true (hbes F) (hmemW F), 1, 1, one_pos, one_pos, fun F _ => ?_⟩
  rw [hbnorm, hwnorm]
  simp

/-- **Subgoal** (Theorem 2.6, T7.2: membership `𝓛^p_k = W^{k,p}`, `k ≥ 1`, by induction from
`k = 1` (T4.5, T5.3, T6.5)). -/
theorem mem_iff {d : ℕ} {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p) :
    ∀ F : Rd d → ℝ, F ∈ BesselSpace d k (ENNReal.ofReal p) ↔ MemW k (ENNReal.ofReal p) F := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨C1, hC1⟩ := memW_one_of_bessel (d := d) hp
    obtain ⟨C2, hC2⟩ := bessel_of_memW_one (d := d) hp
    intro F
    simp only [Nat.cast_one]
    exact ⟨fun h => (hC1 F h).1, fun h => (hC2 F h).1⟩
  | succ n hn ih => exact mem_iff_succ hn hp ih

/-- **Subgoal** (Theorem 2.6, T7.3: norm equivalence, `k ≥ 1`, by induction from `k = 1` (T4.5,
T5.3, T6.6)). -/
theorem norm_equiv {d : ℕ} {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p) :
    ∃ C₁ C₂ : ℝ≥0, 0 < C₁ ∧ 0 < C₂ ∧ ∀ F : Rd d → ℝ, MemW k (ENNReal.ofReal p) F →
      BesselSpace.norm (k : ℝ) (ENNReal.ofReal p) F ≤ C₁ * MemW.norm k (ENNReal.ofReal p) F ∧
      MemW.norm k (ENNReal.ofReal p) F ≤ C₂ * BesselSpace.norm (k : ℝ) (ENNReal.ofReal p) F := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨C1, hC1⟩ := memW_one_of_bessel (d := d) hp
    obtain ⟨C2, hC2⟩ := bessel_of_memW_one (d := d) hp
    refine ⟨C2 + 1, C1 + 1, lt_of_lt_of_le one_pos le_add_self,
      lt_of_lt_of_le one_pos le_add_self, fun F hF => ?_⟩
    simp only [Nat.cast_one]
    have hb := hC2 F hF
    exact ⟨hb.2.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 le_self_add) _),
      (hC1 F hb.1).2.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 le_self_add) _)⟩
  | succ n hn ih => exact norm_equiv_succ hn hp ih

end theorem_2_6

end WeakPathwiseIto
