/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Bessel.BesselSpace
public import WeakPathwiseIto.Sobolev.MemW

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

This route does not need the Mikhlin–Hörmander multiplier result. All bodies are `sorry` (decomposition
only). -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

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

/-- **Subgoal** (Theorem 2.6, T1.3: the semigroup law `g_α ⋆ g_β = g_{α+β}` a.e.). -/
theorem besselKernel_conv {d : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (fun x => ∫ y, besselKernel d α (x - y) * besselKernel d β y) =ᵐ[volume]
      besselKernel d (α + β) := by
  have := @besselKernel.fourier_eq
  have := @besselKernel.integrable
  have := @besselKernel.nonneg
  sorry

/-- **Subgoal** (Theorem 2.6, T1.4: `g_α ⋆ (g_β ⋆ f) = g_{α+β} ⋆ f` for `f ∈ L^p`, `p ≥ 1`). -/
theorem potential_potential {d : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : Rd d → ℝ} (hf : MemLp f p) :
    BesselSpace.potential d α (BesselSpace.potential d β f) =ᵐ[volume]
      BesselSpace.potential d (α + β) f := by
  have := @besselKernel_conv
  have := @besselKernel.integrable
  sorry

/-- **Subgoal** (Theorem 2.6, T1.5: the Fourier transform of `g_α ⋆ f` for `f ∈ L¹` is
`(1 + 4π²|ξ|²)^{-α/2} f̂`). -/
theorem fourier_potential {d : ℕ} {α : ℝ} (hα : 0 < α) {f : Rd d → ℝ} (hf : Integrable f)
    (ξ : Rd d) :
    ∫ x, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
        (BesselSpace.potential d α f x : ℂ) =
      (((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-(α / 2)) : ℝ) : ℂ) *
        ∫ x, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * (f x : ℂ) := by
  have := @besselKernel.fourier_eq
  have := @besselKernel.integrable
  sorry

/-- **Subgoal** (Theorem 2.6, T4.2: Schwartz functions are dense in `L^p`, `1 ≤ p < ∞`). -/
theorem exists_schwartz_tendsto {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {f : Rd d → ℝ}
    (hf : MemLp f (ENNReal.ofReal p)) :
    ∃ φ : ℕ → SchwartzMap (Rd d) ℝ,
      Tendsto (fun n => eLpNorm (fun x => φ n x - f x) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  sorry

/-- **Subgoal** (Theorem 2.6, T1.6: `f ↦ g_α ⋆ f` is injective on `L^p`, `1 < p < ∞` (pairing
with Schwartz functions and Fourier inversion)). -/
theorem potential_injective {d : ℕ} {α : ℝ} (hα : 0 < α) {p : ℝ} (hp : 1 < p)
    {f f' : Rd d → ℝ} (hf : MemLp f (ENNReal.ofReal p)) (hf' : MemLp f' (ENNReal.ofReal p))
    (h : BesselSpace.potential d α f =ᵐ[volume] BesselSpace.potential d α f') :
    f =ᵐ[volume] f' := by
  have := @fourier_potential
  have := @exists_schwartz_tendsto
  sorry

/-- **Subgoal** (Theorem 2.6, T1.7: `‖g_α ⋆ f‖_{𝓛^p_α} = ‖f‖_p` (T1.6)). -/
theorem norm_potential {d : ℕ} {α : ℝ} (hα : 0 < α) {p : ℝ} (hp : 1 < p) {f : Rd d → ℝ}
    (hf : MemLp f (ENNReal.ofReal p)) {F : Rd d → ℝ}
    (hF : F =ᵐ[volume] BesselSpace.potential d α f) :
    BesselSpace.norm α (ENNReal.ofReal p) F = eLpNorm f (ENNReal.ofReal p) volume := by
  have := @potential_injective
  sorry

/-! ### T2. Riesz transforms -/

/-- **Subgoal** (Theorem 2.6, T2.1: the Riesz kernel `K_j(y) = c_d y_j/|y|^{d+1}` is a
Calderón–Zygmund kernel: `|K_j(y)| ≤ C |y|^{-d}`, `|∇K_j(y)| ≤ C |y|^{-d-1}`). -/
theorem rieszKernel_bounds {d : ℕ} (hd : 0 < d) (j : Fin d) :
    ∃ C : ℝ, ∀ y : Rd d, y ≠ 0 →
      |Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1)| ≤ C * ‖y‖ ^ (-(d : ℝ)) ∧
      ‖fderiv ℝ (fun z : Rd d => Rd.coord j z / ‖z‖ ^ ((d : ℝ) + 1)) y‖ ≤
        C * ‖y‖ ^ (-(d : ℝ) - 1) := by
  sorry

/-- **Subgoal** (Theorem 2.6, T2.2: cancellation: the Riesz kernel has mean zero on spheres, so
the truncated integrals of a Schwartz function converge (the principal value exists)). -/
theorem tendsto_rieszTruncation {d : ℕ} (hd : 0 < d) (j : Fin d) (f : SchwartzMap (Rd d) ℝ)
    (x : Rd d) :
    ∃ L : ℝ, Tendsto (fun ε => Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
      ∫ y in {y : Rd d | ε ≤ ‖y‖}, Rd.coord j y / ‖y‖ ^ ((d : ℝ) + 1) * f (x - y))
      (𝓝[>] 0) (𝓝 L) := by
  have := @rieszKernel_bounds
  sorry

/-- **Subgoal** (Theorem 2.6, T2.3: antisymmetry `∫ (R_j f) g = -∫ f (R_j g)` for Schwartz
`f, g`). -/
theorem integral_rieszTransform_mul {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f g : SchwartzMap (Rd d) ℝ) :
    ∫ x, rieszTransform d j f x * g x = -∫ x, f x * rieszTransform d j g x := by
  have := @tendsto_rieszTruncation
  sorry

/-- **Subgoal** (Theorem 2.6, T2.4: the Fourier multiplier of `R_j` is `-i ξ_j/|ξ|` (with
`f̂(ξ) = ∫ e^{-2πi⟨x,ξ⟩} f`), in the weak form `∫ (R_j f) ĝ = ∫ f̂ (multiplier · g)` against
Schwartz `g` — stated through the `L²` pairing of the Fourier transforms). -/
theorem fourier_rieszTransform {d : ℕ} (hd : 0 < d) (j : Fin d) (f : SchwartzMap (Rd d) ℝ)
    (ξ : Rd d) (hξ : ξ ≠ 0) :
    Tendsto (fun R : ℝ => ∫ x in Metric.ball (0 : Rd d) R,
        Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * (rieszTransform d j f x : ℂ))
      atTop (𝓝 (-(Complex.I * (Rd.coord j ξ / ‖ξ‖ : ℝ)) *
        ∫ x, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * (f x : ℂ))) := by
  have := @tendsto_rieszTruncation
  sorry

/-- **Subgoal** (Theorem 2.6, T2.5: `L²` bound `‖R_j f‖_2 ≤ ‖f‖_2` (Plancherel, `|ξ_j|/|ξ| ≤ 1`)). -/
theorem eLpNorm_two_rieszTransform_le {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f : SchwartzMap (Rd d) ℝ) :
    eLpNorm (rieszTransform d j f) 2 volume ≤ eLpNorm (f : Rd d → ℝ) 2 volume := by
  have := @fourier_rieszTransform
  sorry

/-- **Subgoal** (Theorem 2.6, T2.6: weak type `(1,1)` of `R_j` (Calderón–Zygmund decomposition,
T2.1, T2.5; cf. Carleson's `WeakCalderonZygmund`)). -/
theorem weakType_one_rieszTransform {d : ℕ} (hd : 0 < d) (j : Fin d) :
    ∃ C : ℝ≥0, ∀ (f : SchwartzMap (Rd d) ℝ) (t : ℝ), 0 < t →
      ENNReal.ofReal t * volume {x | t < |rieszTransform d j f x|} ≤
        C * eLpNorm (f : Rd d → ℝ) 1 volume := by
  have := @rieszKernel_bounds
  have := @eLpNorm_two_rieszTransform_le
  sorry

/-- **Subgoal** (Theorem 2.6, T2.7: Marcinkiewicz interpolation between T2.6 and T2.5:
`‖R_j f‖_p ≤ C_p ‖f‖_p` for `1 < p ≤ 2` (cf. Carleson's `RealInterpolation`)). -/
theorem eLpNorm_rieszTransform_le_of_le_two {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ}
    (hp : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0, ∀ f : SchwartzMap (Rd d) ℝ,
      eLpNorm (rieszTransform d j f) (ENNReal.ofReal p) volume ≤
        C * eLpNorm (f : Rd d → ℝ) (ENNReal.ofReal p) volume := by
  have := @weakType_one_rieszTransform
  have := @eLpNorm_two_rieszTransform_le
  sorry

/-- **Subgoal** (Theorem 2.6, T2.8: duality (T2.3, T2.7 at the conjugate exponent):
`‖R_j f‖_p ≤ C_p ‖f‖_p` for `2 ≤ p < ∞`). -/
theorem eLpNorm_rieszTransform_le_of_two_le {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ}
    (hp : 2 ≤ p) :
    ∃ C : ℝ≥0, ∀ f : SchwartzMap (Rd d) ℝ,
      eLpNorm (rieszTransform d j f) (ENNReal.ofReal p) volume ≤
        C * eLpNorm (f : Rd d → ℝ) (ENNReal.ofReal p) volume := by
  have := @integral_rieszTransform_mul
  have := @eLpNorm_rieszTransform_le_of_le_two
  sorry

/-- **Subgoal** (Theorem 2.6, T2.9: `R_j` on all of `L^p`, `1 < p < ∞`: the principal value
exists a.e. (maximal truncated operator) and `‖R_j f‖_p ≤ C_p ‖f‖_p`). -/
theorem memLp_rieszTransform {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ f : Rd d → ℝ, MemLp f (ENNReal.ofReal p) →
      MemLp (rieszTransform d j f) (ENNReal.ofReal p) ∧
        eLpNorm (rieszTransform d j f) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume := by
  have := @eLpNorm_rieszTransform_le_of_le_two
  have := @eLpNorm_rieszTransform_le_of_two_le
  have := @exists_schwartz_tendsto
  have := @rieszKernel_bounds
  sorry

/-- **Subgoal** (Theorem 2.6, T2.10: `R_j` is linear on `L^p`). -/
theorem rieszTransform_add {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp : 1 < p)
    {f g : Rd d → ℝ} (hf : MemLp f (ENNReal.ofReal p)) (hg : MemLp g (ENNReal.ofReal p)) :
    rieszTransform d j (f + g) =ᵐ[volume] rieszTransform d j f + rieszTransform d j g := by
  have := @memLp_rieszTransform
  sorry

/-! ### T3. Stein's lemma: the multiplier `2π|ξ|(1 + 4π²|ξ|²)^{-1/2}` -/

/-- **Subgoal** (Theorem 2.6, T3.1: `A_m ≥ 0`). -/
theorem steinCoeff_nonneg (m : ℕ) : 0 ≤ steinCoeff m := by
  sorry

/-- **Subgoal** (Theorem 2.6, T3.3: binomial series `√(1 - t) = 1 - ∑ A_m t^m` on `[0, 1]`). -/
theorem sqrt_one_sub_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (1 - t) = 1 - ∑' m, steinCoeff m * t ^ m := by
  have := @steinCoeff_nonneg
  sorry

/-- **Subgoal** (Theorem 2.6, T3.2: `∑_m A_m = 1`). -/
theorem hasSum_steinCoeff : HasSum steinCoeff 1 := by
  have := @steinCoeff_nonneg
  have := @sqrt_one_sub_eq
  sorry

/-- **Subgoal** (Theorem 2.6, T3.4: `T` is bounded on `L^p`, `‖T f‖_p ≤ 2 ‖f‖_p` (Young, T1.2,
T3.1, T3.2)). -/
theorem eLpNorm_steinOperator_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Rd d → ℝ}
    (hf : MemLp f p) :
    MemLp (steinOperator d f) p ∧ eLpNorm (steinOperator d f) p volume ≤ 2 * eLpNorm f p volume := by
  have := @eLpNorm_besselKernel
  have := @steinCoeff_nonneg
  have := @hasSum_steinCoeff
  have := @BesselSpace.eLpNorm_potential_le
  sorry

/-- **Subgoal** (Theorem 2.6, T3.5: the Fourier multiplier of `T` on `L¹` (T1.5, T3.3 with
`t = (1 + 4π²|ξ|²)^{-1}`)). -/
theorem fourier_steinOperator {d : ℕ} {f : Rd d → ℝ} (hf : Integrable f) (ξ : Rd d) :
    ∫ x, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * (steinOperator d f x : ℂ) =
      ((2 * Real.pi * ‖ξ‖ * (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ x, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * (f x : ℂ) := by
  have := @fourier_potential
  have := @sqrt_one_sub_eq
  have := @hasSum_steinCoeff
  have := @steinCoeff_nonneg
  sorry

/-! ### T4. `𝓛^p_1 ⊂ W^{1,p}` -/

/-- **Subgoal** (Theorem 2.6, T4.1: for Schwartz `f`, `∂_j (g_1 ⋆ f) = -R_j (T f)` pointwise
(Fourier: `2πiξ_j (1 + 4π²|ξ|²)^{-1/2} = -(-iξ_j/|ξ|) · 2π|ξ| (1 + 4π²|ξ|²)^{-1/2}`)). -/
theorem fderiv_potential_one_schwartz {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f : SchwartzMap (Rd d) ℝ) (x : Rd d) :
    fderiv ℝ (BesselSpace.potential d 1 f) x (Rd.basisVec j) =
      -rieszTransform d j (steinOperator d f) x := by
  have := @fourier_potential
  have := @fourier_rieszTransform
  have := @fourier_steinOperator
  sorry

/-- **Subgoal** (Theorem 2.6, T4.3: weak derivatives pass to `L^p` limits). -/
theorem isWeakDerivative_of_tendsto {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {α : Fin d → ℕ}
    {u v : ℕ → Rd d → ℝ} {f g : Rd d → ℝ} (huv : ∀ n, IsWeakDerivative α (u n) (v n))
    (hf : MemLp f (ENNReal.ofReal p)) (hg : MemLp g (ENNReal.ofReal p))
    (hu : Tendsto (fun n => eLpNorm (u n - f) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    (hv : Tendsto (fun n => eLpNorm (v n - g) (ENNReal.ofReal p) volume) atTop (𝓝 0)) :
    IsWeakDerivative α f g := by
  sorry

/-- **Subgoal** (Theorem 2.6, T4.4: for `f ∈ L^p`, `∂_j (g_1 ⋆ f) = -R_j (T f)` weakly (T4.1–
T4.3, T2.9, T3.4)). -/
theorem isWeakDerivative_potential_one {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp : 1 < p)
    {f : Rd d → ℝ} (hf : MemLp f (ENNReal.ofReal p)) :
    IsWeakDerivative (Pi.single j 1) (BesselSpace.potential d 1 f)
      (fun x => -rieszTransform d j (steinOperator d f) x) := by
  have := @fderiv_potential_one_schwartz
  have := @exists_schwartz_tendsto
  have := @isWeakDerivative_of_tendsto
  have := @memLp_rieszTransform
  have := @rieszTransform_add
  have := @eLpNorm_steinOperator_le
  sorry

/-- **Subgoal** (Theorem 2.6, T4.5: `𝓛^p_1 ⊂ W^{1,p}` with `‖F‖_{W^{1,p}} ≤ C ‖F‖_{𝓛^p_1}`). -/
theorem memW_one_of_bessel {d : ℕ} {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ F : Rd d → ℝ, F ∈ BesselSpace d 1 (ENNReal.ofReal p) →
      MemW 1 (ENNReal.ofReal p) F ∧
        MemW.norm 1 (ENNReal.ofReal p) F ≤ C * BesselSpace.norm 1 (ENNReal.ofReal p) F := by
  have := @isWeakDerivative_potential_one
  have := @memLp_rieszTransform
  have := @eLpNorm_steinOperator_le
  have := @norm_potential
  sorry

/-! ### T5. `W^{1,p} ⊂ 𝓛^p_1` -/

/-- **Subgoal** (Theorem 2.6, T5.1: smooth compactly supported functions are dense in
`W^{1,p}`, `1 ≤ p < ∞` (cutoff and mollification)). -/
theorem exists_smooth_tendsto_memW {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {F : Rd d → ℝ}
    (hF : MemW 1 (ENNReal.ofReal p) F) :
    ∃ φ : ℕ → Rd d → ℝ, (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ n) ∧
        HasCompactSupport (φ n)) ∧
      Tendsto (fun n => MemW.norm 1 (ENNReal.ofReal p) (φ n - F)) atTop (𝓝 0) := by
  sorry

/-- **Subgoal** (Theorem 2.6, T5.2: for smooth compactly supported `F`,
`F = g_1 ⋆ (g_1 ⋆ F + ∑_j R_j T (∂_j F))` (Fourier: `(1 + 4π²|ξ|²)^{1/2} = (1 + 4π²|ξ|²)^{-1/2}
+ ∑_j (-iξ_j/|ξ|) · 2π|ξ|(1 + 4π²|ξ|²)^{-1/2} · 2πiξ_j`)). -/
theorem eq_potential_of_smooth {d : ℕ} (hd : 0 < d) {F : Rd d → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hFc : HasCompactSupport F) :
    F =ᵐ[volume] BesselSpace.potential d 1 (fun x => BesselSpace.potential d 1 F x +
      ∑ j : Fin d, rieszTransform d j
        (steinOperator d (fun y => fderiv ℝ F y (Rd.basisVec j))) x) := by
  have := @fourier_potential
  have := @fourier_rieszTransform
  have := @fourier_steinOperator
  have := @potential_injective
  sorry

/-- **Subgoal** (Theorem 2.6, T5.3: `W^{1,p} ⊂ 𝓛^p_1` with `‖F‖_{𝓛^p_1} ≤ C ‖F‖_{W^{1,p}}`
(T5.1, T5.2, T2.9, T3.4, Young)). -/
theorem bessel_of_memW_one {d : ℕ} {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ F : Rd d → ℝ, MemW 1 (ENNReal.ofReal p) F →
      F ∈ BesselSpace d 1 (ENNReal.ofReal p) ∧
        BesselSpace.norm 1 (ENNReal.ofReal p) F ≤ C * MemW.norm 1 (ENNReal.ofReal p) F := by
  have := @exists_smooth_tendsto_memW
  have := @eq_potential_of_smooth
  have := @memLp_rieszTransform
  have := @rieszTransform_add
  have := @eLpNorm_steinOperator_le
  have := @norm_potential
  sorry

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

/-- **Subgoal** (Theorem 2.6, T6.2: `W^{k+1,p} = {F ∈ W^{1,p} : ∂_j F ∈ W^{k,p} ∀ j}`). -/
theorem memW_succ_iff {d : ℕ} {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {F : Rd d → ℝ} :
    MemW (k + 1) p F ↔ MemW 1 p F ∧ ∀ j : Fin d, ∃ D : Rd d → ℝ,
      IsWeakDerivative (Pi.single j 1) F D ∧ MemW k p D := by
  sorry

/-- **Subgoal** (Theorem 2.6, T6.3: the `W^{k+1,p}` norm is equivalent to
`‖F‖_p + ∑_j ‖∂_j F‖_{W^{k,p}}`). -/
theorem memW_norm_succ_equiv {d : ℕ} (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (F : Rd d → ℝ) (D : Fin d → Rd d → ℝ),
      (∀ j, IsWeakDerivative (Pi.single j 1) F (D j)) →
      MemW.norm (k + 1) p F ≤ C * (eLpNorm F p volume + ∑ j, MemW.norm k p (D j)) ∧
        eLpNorm F p volume + ∑ j, MemW.norm k p (D j) ≤ C * MemW.norm (k + 1) p F := by
  have := @memW_succ_iff
  sorry

/-- **Subgoal** (Theorem 2.6, T6.4: `𝓛^p_{k+1} = g_1 ⋆ 𝓛^p_k` (T1.4)). -/
theorem bessel_succ_iff {d : ℕ} {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p) {F : Rd d → ℝ} :
    F ∈ BesselSpace d (k + 1 : ℕ) (ENNReal.ofReal p) ↔
      ∃ G ∈ BesselSpace d k (ENNReal.ofReal p), F =ᵐ[volume] BesselSpace.potential d 1 G := by
  have := @potential_potential
  sorry

/-- **Subgoal** (Theorem 2.6, T6.5: inductive step for membership: `𝓛^p_k = W^{k,p}` implies
`𝓛^p_{k+1} = W^{k+1,p}` (T6.1, T6.2, T6.4, T4.4, T5.3)). -/
theorem mem_iff_succ {d : ℕ} {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p)
    (ih : ∀ F : Rd d → ℝ, F ∈ BesselSpace d k (ENNReal.ofReal p) ↔ MemW k (ENNReal.ofReal p) F) :
    ∀ F : Rd d → ℝ, F ∈ BesselSpace d (k + 1 : ℕ) (ENNReal.ofReal p) ↔
      MemW (k + 1) (ENNReal.ofReal p) F := by
  have := @isWeakDerivative_potential
  have := @memW_succ_iff
  have := @bessel_succ_iff
  have := @isWeakDerivative_potential_one
  have := @memW_one_of_bessel
  have := @bessel_of_memW_one
  sorry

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
  have := @memW_norm_succ_equiv
  have := @norm_potential
  have := @memW_one_of_bessel
  have := @bessel_of_memW_one
  have := @mem_iff_succ
  have := @bessel_succ_iff
  sorry

/-! ### T7. Dimension zero and assembly -/

/-- **Subgoal** (Theorem 2.6, T7.1: dimension `d = 0`: `g_α = δ`, `𝓛^p_k = L^p = W^{k,p}` with
equal norms). -/
theorem dim_zero {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p) :
    (∀ F : Rd 0 → ℝ, F ∈ BesselSpace 0 k (ENNReal.ofReal p) ↔ MemW k (ENNReal.ofReal p) F) ∧
    ∃ C₁ C₂ : ℝ≥0, 0 < C₁ ∧ 0 < C₂ ∧ ∀ F : Rd 0 → ℝ, MemW k (ENNReal.ofReal p) F →
      BesselSpace.norm (k : ℝ) (ENNReal.ofReal p) F ≤ C₁ * MemW.norm k (ENNReal.ofReal p) F ∧
      MemW.norm k (ENNReal.ofReal p) F ≤ C₂ * BesselSpace.norm (k : ℝ) (ENNReal.ofReal p) F := by
  sorry

/-- **Subgoal** (Theorem 2.6, T7.2: membership `𝓛^p_k = W^{k,p}`, `k ≥ 1`, by induction from
`k = 1` (T4.5, T5.3, T6.5)). -/
theorem mem_iff {d : ℕ} {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p) :
    ∀ F : Rd d → ℝ, F ∈ BesselSpace d k (ENNReal.ofReal p) ↔ MemW k (ENNReal.ofReal p) F := by
  have := @dim_zero
  have := @memW_one_of_bessel
  have := @bessel_of_memW_one
  have := @mem_iff_succ
  sorry

/-- **Subgoal** (Theorem 2.6, T7.3: norm equivalence, `k ≥ 1`, by induction from `k = 1` (T4.5,
T5.3, T6.6)). -/
theorem norm_equiv {d : ℕ} {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p) :
    ∃ C₁ C₂ : ℝ≥0, 0 < C₁ ∧ 0 < C₂ ∧ ∀ F : Rd d → ℝ, MemW k (ENNReal.ofReal p) F →
      BesselSpace.norm (k : ℝ) (ENNReal.ofReal p) F ≤ C₁ * MemW.norm k (ENNReal.ofReal p) F ∧
      MemW.norm k (ENNReal.ofReal p) F ≤ C₂ * BesselSpace.norm (k : ℝ) (ENNReal.ofReal p) F := by
  have := @dim_zero
  have := @memW_one_of_bessel
  have := @bessel_of_memW_one
  have := @norm_equiv_succ
  sorry

end theorem_2_6

end WeakPathwiseIto
