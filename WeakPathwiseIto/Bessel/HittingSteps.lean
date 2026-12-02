/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Bessel.CanonicalWienerSpace
public import WeakPathwiseIto.Bessel.WienerLawExists
public import WeakPathwiseIto.Bessel.BesselCapacity
public import WeakPathwiseIto.Bessel.Theorem26Steps
public import WeakPathwiseIto.Sobolev.IsWeakGradient
public import WeakPathwiseIto.Appendix.HeatKernel
public import WeakPathwiseIto.Main.IsItoIntegral

/-!
# Breakdown of [Fuk93, Thm 4.2.1] for Brownian motion

The paper (Section 2.2, after Definition 2.8) uses: "`E` is polar iff `E` is `(1, 2)`-polar
[Fuk93, p. 25]". The direction `B_{1,2}(E) = 0 ⇒ ℙ_y(hit E) = 0` for Lebesgue-a.e. `y` is
`IsBrownianPolar.ae_hitting_eq_zero_of_isNull`; the passage to every starting point is
`IsBrownianPolar.of_ae_hitting_eq_zero`. This file follows the Dirichlet-form proof for
Brownian motion (generator `Δ/2`, form `𝓔(u,u) = ½∫|∇u|²`, `𝓔_1 = 𝓔 + (·,·)_{L²}`):

* **C** capacity side: `B_{1,2}(S) = 0` gives open `U ⊇ S` of arbitrarily small `1`-capacity
  `Cap_1(U)` (`‖g_1 ⋆ h‖²_{L²} + ‖∇(g_1 ⋆ h)‖²_{L²} = ‖h‖²_{L²}`, superlevel sets of the
  lower-semicontinuous potential are open);
* **M** Markov property of the canonical process and the Gaussian law of `B(s)`;
* **E** the (finite-horizon) `1`-equilibrium potential `e_U(y) = 𝔼_y[e^{-σ_U}; σ_U ≤ T]` is
  dominated by every `1`-excessive `v ≥ 1` on `U` (supermartingale `e^{-t} v(B_t)`, optional
  stopping at dyadic first-entrance times, Fatou);
* **O** the obstacle problem: every `u ∈ H¹` with `u ≥ 1` a.e. on `U` has a `1`-excessive
  majorant `v ≥ 1` on `U` with `‖v‖²_{L²} ≤ 𝓔_1(u,u)`;
* **G** assembly: `∫ e_U² ≤ Cap_1(U)`, so capacity zero makes the equilibrium potentials tend to
  `0` in `L²`, and `ℙ_y(hit S) ≤ e^T e_U(y)`;
* **P** passage from Lebesgue-a.e. starting points to every starting point.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform

namespace WeakPathwiseIto

namespace brownianHitting

variable {d : ℕ} {T : ℝ}

/-! ### Auxiliary objects of [Fuk93] (not paper definitions) -/

/-- The event that the canonical path visits `S` during `[0, T]`. -/
def hitEvent (d : ℕ) (T : ℝ) (S : Set (Rd d)) : Set (CanonicalWienerSpace d T) :=
  {ω | ∃ t : Icc (0 : ℝ) T, ω t ∈ S}

/-- The first hitting time `σ_S = inf {t ∈ [0, T] : ω(t) ∈ S}`. -/
def firstHit (S : Set (Rd d)) (ω : CanonicalWienerSpace d T) : ℝ :=
  sInf {t : ℝ | ∃ h : t ∈ Icc (0 : ℝ) T, ω ⟨t, h⟩ ∈ S}

/-- The finite-horizon `1`-equilibrium potential `e_S(y) = 𝔼_y[e^{-σ_S}; σ_S ≤ T]`. -/
def eqPotT (T : ℝ) (S : Set (Rd d)) (y : Rd d) : ℝ≥0∞ :=
  ∫⁻ ω in hitEvent d T S, ENNReal.ofReal (Real.exp (-firstHit S ω))
    ∂CanonicalWienerSpace.P (T := T) y

/-- The Brownian (heat) semigroup `P_t v(y) = ∫ p_t(z - y) v(z) dz` on `[0, ∞]`-valued
functions. -/
def heatSemigroup (d : ℕ) (t : ℝ) (v : Rd d → ℝ≥0∞) (y : Rd d) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (heatKernel d t (z - y)) * v z

/-- `v` is `1`-excessive for Brownian motion: lower semicontinuous and `e^{-t} P_t v ≤ v`. -/
def IsOneExcessive (v : Rd d → ℝ≥0∞) : Prop :=
  LowerSemicontinuous v ∧ ∀ t : ℝ, 0 < t → ∀ y, ENNReal.ofReal (Real.exp
      (-t)) * heatSemigroup d t v y ≤ v y

/-- The `1`-order energy `𝓔_1(u,u) = ½ ∫ |∇u|² + ∫ u²` of the Dirichlet form of Brownian
motion, for `u` with weak gradient `G`. -/
def energyOne (u : Rd d → ℝ) (G : Rd d → Rd d) : ℝ≥0∞ :=
  2⁻¹ * (∫⁻ x, ‖G x‖ₑ ^ 2) + ∫⁻ x, ‖u x‖ₑ ^ 2

/-- Fukushima's `1`-capacity of an open set: `Cap_1(U) = inf {𝓔_1(u,u) : u ≥ 1 a.e. on U}`. -/
def capOneOpen (U : Set (Rd d)) : ℝ≥0∞ :=
  ⨅ (u : Rd d → ℝ) (G : Rd d → Rd d) (_ : IsWeakGradient u G)
    (_ : ∀ᵐ x ∂volume.restrict U, 1 ≤ u x), energyOne u G

/-- The shifted path `θ_s ω = ω(s + ·)` on `[0, T - s]`. -/
def shiftPath (s : ℝ) (hs : 0 ≤ s) (ω : CanonicalWienerSpace d T) :
    CanonicalWienerSpace d (T - s) :=
  ⟨fun u => ω ⟨u + s, by linarith [u.2.1], by linarith [u.2.2]⟩,
    ω.continuous.comp (by fun_prop)⟩

/-- The restriction of a path on `[0, T]` to `[0, T']`, `T' ≤ T`. -/
def restrictPath {T' : ℝ} (h : T' ≤ T) (ω : CanonicalWienerSpace d T) :
    CanonicalWienerSpace d T' :=
  ⟨fun u => ω ⟨u, u.2.1, u.2.2.trans h⟩, ω.continuous.comp (by fun_prop)⟩

/-- The event that some dyadic time `k T / 2^n`, `k ≤ 2^n`, lies in `S`. -/
def dyadicHitEvent (d : ℕ) (T : ℝ) (n : ℕ) (S : Set (Rd d)) : Set (CanonicalWienerSpace d T) :=
  {ω | ∃ k : ℕ, k ≤ 2 ^ n ∧ CanonicalWienerSpace.B ((k : ℝ) * T / 2 ^ n) ω ∈ S}

/-- The dyadic first-entrance time `min {k T / 2^n : k ≤ 2^n, B(k T / 2^n) ∈ S}`. -/
def dyadicHit (n : ℕ) (S : Set (Rd d)) (ω : CanonicalWienerSpace d T) : ℝ :=
  sInf ((fun k : ℕ => (k : ℝ) * T / 2 ^ n) ''
    {k | k ≤ 2 ^ n ∧ CanonicalWienerSpace.B ((k : ℝ) * T / 2 ^ n) ω ∈ S})

/-! ### C: capacity zero gives open sets of small `1`-capacity -/

/-- **Subgoal** (Thm 4.2.1 route, C1): superlevel sets of the potential `g_1 ⋆ h`, `h ≥ 0`,
are open (lower semicontinuity). -/
theorem isOpen_superlevel_nonnegPotential {h : Rd d → ℝ} (hm : Measurable h) (h0 : 0 ≤ h)
    (c : ℝ≥0∞) : IsOpen {x | c < BesselSpace.nonnegPotential d 1 h x} :=
  (besselCapacity.lowerSemicontinuous_nonnegPotential one_pos hm h0).isOpen_preimage c

/-- **Subgoal** (Thm 4.2.1 route, C2.1): for `0 ≤ h ∈ L²` the potential `g_1 ⋆ h` is finite
a.e. (Young: `g_1 ∈ L¹`). -/
theorem nonnegPotential_lt_top_ae {h : Rd d → ℝ} (hm : Measurable h) (h0 : 0 ≤ h)
    (h2 : MemLp h 2 volume) : ∀ᵐ x, BesselSpace.nonnegPotential d 1 h x < ⊤ := by
  have hGm : Measurable fun z : Rd d => ENNReal.ofReal (besselKernel d 1 z) :=
    (besselCapacity.lowerSemicontinuous_besselKernel (d := d) one_pos).measurable
  set K : Rd d → ℝ≥0∞ := fun z => ENNReal.ofReal (besselKernel d 1 z)
  set F : Rd d → ℝ≥0∞ := fun y => ENNReal.ofReal (h y)
  have hFm : Measurable F := hm.ennreal_ofReal
  have heq : BesselSpace.nonnegPotential d 1 h = fun x => ∫⁻ y, K (x - y) * F y := by
    funext x; simp [BesselSpace.nonnegPotential, K, F]
  have hK : ∫⁻ z, K z < ⊤ := by
    have := (besselKernel.integrable (d := d) one_pos).hasFiniteIntegral
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) this
    simp only [K]
    rw [Real.enorm_eq_ofReal (besselKernel.nonneg one_pos z)]
  have hF : ∫⁻ y, F y ^ (2 : ℝ) < ⊤ := by
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num) (by norm_num)
      h2.eLpNorm_lt_top
    refine lt_of_le_of_lt (lintegral_mono fun y => ?_) this
    simp only [F, ENNReal.toReal_ofNat]
    rw [Real.enorm_eq_ofReal (h0 y)]
  have hY := BesselSpace.young.lintegral_rpow_conv_le (d := d) (q := 2)
      (by norm_num) hGm.aemeasurable
    hFm.aemeasurable
  have hfin : ∫⁻ x, (∫⁻ y, K (x - y) * F y) ^ (2 : ℝ) ≠ ⊤ :=
    (lt_of_le_of_lt hY (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg
        (by norm_num) hK.ne) hF)).ne
  have hmeas : Measurable fun x => ∫⁻ y, K (x - y) * F y :=
    ((hGm.comp (measurable_fst.sub measurable_snd)).mul (hFm.comp
        measurable_snd)).lintegral_prod_right'
  rw [heq]
  filter_upwards [ae_lt_top' (hmeas.pow_const (2 : ℝ)).aemeasurable hfin] with x hx
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 hx

/-- **Subgoal** (Thm 4.2.1 route, C2.2): where it is finite, the `[0,∞]`-valued potential is
the real potential `g_1 ⋆ h`. -/
theorem nonnegPotential_eq_ofReal_of_lt_top {h : Rd d → ℝ} (hm : Measurable h) (h0 : 0 ≤ h)
    {x : Rd d} (hx : BesselSpace.nonnegPotential d 1 h x < ⊤) :
    BesselSpace.nonnegPotential d 1 h x = ENNReal.ofReal (BesselSpace.potential d 1 h x) := by
  have hGm : Measurable fun z : Rd d => besselKernel d 1 z := by
    have := (besselCapacity.lowerSemicontinuous_besselKernel (d := d)
        one_pos).measurable.ennreal_toReal
    convert this using 1
    funext z
    simp [ENNReal.toReal_ofReal (besselKernel.nonneg one_pos z)]
  simp only [BesselSpace.nonnegPotential, BesselSpace.potential, one_ne_zero, ite_false] at hx ⊢
  have hnn : 0 ≤ᵐ[volume] fun y => besselKernel d 1 (x - y) * h y :=
    ae_of_all _ fun y => mul_nonneg (besselKernel.nonneg one_pos _) (h0 y)
  have hsm : AEStronglyMeasurable (fun y => besselKernel d 1 (x - y) * h y) volume :=
    ((hGm.comp (measurable_const.sub measurable_id)).mul hm).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnn hsm]
  have hcongr : ∫⁻ y, ENNReal.ofReal (besselKernel d 1 (x - y) * h y) =
      ∫⁻ y, ENNReal.ofReal (besselKernel d 1 (x - y)) * ENNReal.ofReal (h y) :=
    lintegral_congr fun y => ENNReal.ofReal_mul (besselKernel.nonneg one_pos _)
  rw [hcongr, ENNReal.ofReal_toReal hx.ne]

/-- **Subgoal** (Thm 4.2.1 route, C2): for `0 ≤ h ∈ L²`, `g_1 ⋆ h` agrees a.e. with its
`[0,∞]`-valued version. -/
theorem nonnegPotential_eq_ofReal_ae {h : Rd d → ℝ} (hm : Measurable h) (h0 : 0 ≤ h)
    (h2 : MemLp h 2 volume) :
    ∀ᵐ x, BesselSpace.nonnegPotential d 1 h x = ENNReal.ofReal (BesselSpace.potential d 1 h x) := by
  filter_upwards [nonnegPotential_lt_top_ae hm h0 h2] with x hx
  exact nonnegPotential_eq_ofReal_of_lt_top hm h0 hx

/-- **Subgoal** (Thm 4.2.1 route, C3.1; Theorem 2.6 with `k = 1`, `p = 2`): `g_1 ⋆ h` has an
`L²` weak gradient for `h ∈ L²`. -/
theorem exists_weakGradient_potential_one {h : Rd d → ℝ} (_hm : Measurable h)
    (h2 : MemLp h 2 volume) :
    ∃ G : Rd d → Rd d, IsWeakGradient (BesselSpace.potential d 1 h) G ∧ MemLp G 2 volume := by
  -- Step 1: Theorem 2.6 (T4.5) with `p = 2` puts `g_1 ⋆ h` in `W^{1,2}`.
  obtain ⟨C, hC⟩ := theorem_2_6.memW_one_of_bessel (d := d) (p := 2) one_lt_two
  have hp : ENNReal.ofReal 2 = 2 := by norm_num
  have hF : BesselSpace.potential d 1 h ∈ BesselSpace d 1 (ENNReal.ofReal 2) :=
    ⟨h, by rw [hp]; exact h2, Filter.EventuallyEq.rfl⟩
  have hW := (hC _ hF).1
  rw [hp] at hW
  -- Step 2: pick the first-order weak derivatives `∂_i (g_1 ⋆ h) ∈ L²`.
  have hex : ∀ i : Fin d, ∃ g : Rd d → ℝ,
      IsWeakDerivative (Pi.single i 1) (BesselSpace.potential d 1 h) g ∧ MemLp g 2 volume := by
    intro i
    refine hW.2 _ ?_
    simp [IsWeakDerivative.order]
  choose g hg using hex
  -- Step 3: assemble `G = ∑_i g_i e_i`.
  refine ⟨fun x => ∑ i, g i x • Rd.basisVec i, fun j => ?_, ?_⟩
  · have hc : (fun x => Rd.coord j (∑ i, g i x • Rd.basisVec i)) = g j := by
      funext x
      simp [Rd.coord, Rd.basisVec, sum_inner, inner_smul_left, EuclideanSpace.inner_single_right]
    rw [hc]
    exact (hg j).1
  · exact memLp_finsetSum _ fun i _ => (hg i).2.smul (memLp_top_const (Rd.basisVec i))

/-- **Subgoal** (Thm 4.2.1 route, C3.2.0; bookkeeping): for a.e.-strongly measurable `f`,
`‖f‖²_{L²} = ∫ |f|²` (unfold `eLpNorm` at `p = 2`). -/
theorem eLpNorm_two_sq {E : Type*} [NormedAddCommGroup E] {f : Rd d → E}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 volume ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **Subgoal** (Thm 4.2.1 route, C3.2a; Plancherel for Schwartz data): for Schwartz `ψ`,
`∫ |g_1 ⋆ ψ|² = ∫ |(1 + 4π²|ξ|²)^{-1/2} ψ̂(ξ)|² dξ`. Sketch: `g_1 ⋆ ψ = 𝓕⁻(m ψ̂)` pointwise
(T4.1l), `m ψ̂ ∈ L¹ ∩ L²` since `|m| ≤ 1`, so the integral inverse transform agrees a.e. with the
`L²` one (T2.5g), and the `L²` transform is an isometry. The argument is copied from
`theorem_2_6.eLpNorm_two_rieszTransform_le` (T2.5) with the Riesz multiplier replaced by `m`. -/
theorem lintegral_potential_one_sq_schwartz (ψ : SchwartzMap (Rd d) ℝ) :
    ∫⁻ x, ‖BesselSpace.potential d 1 ψ x‖ₑ ^ 2 =
      ∫⁻ ξ, ‖(((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        𝓕 (fun z => (ψ z : ℂ)) ξ‖ₑ ^ 2 := by
  set ψc : SchwartzMap (Rd d) ℂ := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ
  have hψc : (ψc : Rd d → ℂ) = fun z => (ψ z : ℂ) := rfl
  set Fh : Rd d → ℂ := 𝓕 (fun z => (ψ z : ℂ)) with hFh
  have hFS : Fh = ⇑(𝓕 ψc : SchwartzMap (Rd d) ℂ) := by
    rw [hFh, ← hψc, SchwartzMap.fourier_coe]
  set m : Rd d → ℂ := fun ξ => (((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    with hmdef
  -- Step 1: the multiplier `m(ξ) = (1 + 4π²|ξ|²)^{-1/2}` is measurable and `|m| ≤ 1`.
  have hm : ∀ ξ, ‖m ξ‖ ≤ 1 := by
    intro ξ
    simp only [hmdef, Complex.norm_real, Real.norm_eq_abs]
    have h1 : (1 : ℝ) ≤ 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
      have : 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
      linarith
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hmm : Measurable m := by
    simp only [hmdef]
    fun_prop
  set h : Rd d → ℂ := fun ξ => m ξ * Fh ξ with hhdef
  have hhle : ∀ ξ, ‖h ξ‖ ≤ ‖Fh ξ‖ := fun ξ => by
    rw [hhdef, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hm ξ)
  have hFm : AEStronglyMeasurable Fh volume := by
    rw [hFS]; exact (𝓕 ψc : SchwartzMap (Rd d) ℂ).continuous.aestronglyMeasurable
  have hhm : AEStronglyMeasurable h volume := hmm.aestronglyMeasurable.mul hFm
  have hF1 : Integrable Fh := by rw [hFS]; exact (𝓕 ψc : SchwartzMap (Rd d) ℂ).integrable
  have hF2 : MemLp Fh 2 := by rw [hFS]; exact (𝓕 ψc : SchwartzMap (Rd d) ℂ).memLp 2
  have hh1 : Integrable h := hF1.mono hhm (Eventually.of_forall hhle)
  have hh2 : MemLp h 2 := hF2.of_le hhm (Eventually.of_forall hhle)
  -- Step 2: `g_1 ⋆ ψ = 𝓕⁻(m ψ̂)` pointwise (T4.1l).
  have hR : (fun x => (BesselSpace.potential d 1 ψ x : ℂ)) = 𝓕⁻ h := by
    funext x
    rw [theorem_2_6.ofReal_potential_eq_integral_fourier one_pos ψ x, Real.fourierInv_eq']
    congr 1 with ξ
    simp only [smul_eq_mul, hhdef, hmdef, hFh]
    ring_nf
  have hae := theorem_2_6.fourierInv_ae_eq_L2 hh1 hh2
  have hRc : Continuous fun x => (BesselSpace.potential d 1 ψ x : ℂ) := by
    rw [hR, Real.fourierInv_eq_fourier_comp_neg]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hh1.comp_neg
  have hRr : Continuous (BesselSpace.potential d 1 ψ) := by
    have := Complex.continuous_re.comp hRc
    simpa [Function.comp_def] using this
  -- Step 3: Plancherel on `L²` for the inverse transform.
  rw [← eLpNorm_two_sq hRr.aestronglyMeasurable, ← eLpNorm_two_sq hhm]
  congr 1
  calc eLpNorm (BesselSpace.potential d 1 ψ) 2 volume
      = eLpNorm (fun x => (BesselSpace.potential d 1 ψ x : ℂ)) 2 volume :=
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

/-- **Subgoal** (Thm 4.2.1 route, C3.2b; the identity for Schwartz data): for Schwartz `φ`,
`‖g_1 ⋆ φ‖²_2 + Σ_j ‖g_1 ⋆ ∂_j φ‖²_2 = ‖φ‖²_2`. Sketch: by C3.2a applied to `φ` and to
`∂_j φ`, whose transform is `2πi ξ_j φ̂` (T4.1j), the left side is
`∫ m(ξ)² (1 + 4π² Σ_j ξ_j²) |φ̂|² = ∫ |φ̂|²`, which is `‖φ‖²_2` by Plancherel. -/
theorem plancherel_potential_one_schwartz (φ : SchwartzMap (Rd d) ℝ) :
    (∫⁻ x, ‖BesselSpace.potential d 1 φ x‖ₑ ^ 2) +
        ∑ j : Fin d, ∫⁻ x, ‖BesselSpace.potential d 1
          (fun z => fderiv ℝ φ z (Rd.basisVec j)) x‖ₑ ^ 2 =
      eLpNorm (φ : Rd d → ℝ) 2 volume ^ 2 := by
  set φc : SchwartzMap (Rd d) ℂ := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ
  have hφc : (φc : Rd d → ℂ) = fun z => (φ z : ℂ) := rfl
  set F : Rd d → ℂ := 𝓕 (fun z => (φ z : ℂ)) with hF
  set s : Rd d → ℝ := fun ξ => (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-(1 / 2 : ℝ)) with hs
  -- Step 1: (C3.2a) for `φ` and for `∂_j φ`, with `(∂_j φ)^ = 2πi ξ_j φ̂`.
  have h0 := lintegral_potential_one_sq_schwartz φ
  have hFc : Continuous F := by
    rw [hF, ← hφc, ← SchwartzMap.fourier_coe]; exact (𝓕 φc).continuous
  have hsc : Continuous s := by
    simp only [hs]
    exact Continuous.rpow_const (by fun_prop) fun ξ => Or.inl (by positivity)
  have hj : ∀ j : Fin d, ∫⁻ x, ‖BesselSpace.potential d 1
      (fun z => fderiv ℝ φ z (Rd.basisVec j)) x‖ₑ ^ 2 =
      ∫⁻ ξ, ‖((s ξ : ℝ) : ℂ) * (2 * Real.pi * Complex.I * (Rd.coord j ξ : ℂ) * F ξ)‖ₑ ^ 2 := by
    intro j
    set ψ : SchwartzMap (Rd d) ℝ := LineDeriv.lineDerivOp (Rd.basisVec j) φ with hψdef
    have hψ : (fun z => fderiv ℝ φ z (Rd.basisVec j)) = ⇑ψ := by
      funext z; rw [hψdef, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [hψ, lintegral_potential_one_sq_schwartz ψ]
    congr 1
    funext ξ
    rw [← hψ, theorem_2_6.fourier_fderiv_basisVec j φ ξ]
  rw [h0, Finset.sum_congr rfl fun j _ => hj j]
  -- Step 2: pointwise `|m F|² + Σ_j |m 2πiξ_j F|² = |F|²` since `m² (1 + 4π²|ξ|²) = 1`.
  have hpt : ∀ ξ, ‖((s ξ : ℝ) : ℂ) * F ξ‖ₑ ^ 2 + ∑ j : Fin d,
      ‖((s ξ : ℝ) : ℂ) * (2 * Real.pi * Complex.I * (Rd.coord j ξ : ℂ) * F ξ)‖ₑ ^ 2 =
      ‖F ξ‖ₑ ^ 2 := by
    intro ξ
    have he : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z => by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp only [he]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity,
      ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun j _ => by positivity)]
    congr 1
    set r : ℝ := 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 with hr
    have hr0 : 0 < r := by positivity
    have hs0 : 0 ≤ s ξ := Real.rpow_nonneg hr0.le _
    have hsr : s ξ ^ 2 * r = 1 := by
      simp only [hs]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
      norm_num
      rw [Real.rpow_neg_one, inv_mul_cancel₀ hr0.ne']
    have hc : ∑ j : Fin d, Rd.coord j ξ ^ 2 = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Rd.coord, Rd.basisVec, EuclideanSpace.inner_single_right]
    have hn : ∀ j : Fin d, ‖((s ξ : ℝ) : ℂ) * (2 * Real.pi * Complex.I * (Rd.coord j ξ : ℂ) *
        F ξ)‖ ^ 2 = (s ξ ^ 2 * 4 * Real.pi ^ 2 * ‖F ξ‖ ^ 2) * Rd.coord j ξ ^ 2 := by
      intro j
      simp only [norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
        abs_of_nonneg hs0, abs_of_pos Real.pi_pos, Complex.norm_ofNat, mul_one]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]
      ring
    rw [Finset.sum_congr rfl fun j _ => hn j, ← Finset.mul_sum, hc]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    rw [hr] at hsr
    linear_combination (‖F ξ‖ ^ 2) * hsr
  -- Step 3: integrate, then Plancherel for Schwartz functions.
  have hmeas : AEMeasurable (fun ξ => ‖((s ξ : ℝ) : ℂ) * F ξ‖ₑ ^ 2) volume := by
    exact (((Complex.continuous_ofReal.comp hsc).mul hFc).measurable.enorm.pow_const 2).aemeasurable
  rw [← lintegral_finsetSum' _ fun j _ => ?_, ← lintegral_add_left' hmeas]
  · simp_rw [hpt]
    rw [← eLpNorm_two_sq hFc.aestronglyMeasurable]
    congr 1
    calc eLpNorm F 2 volume = eLpNorm (φc : Rd d → ℂ) 2 volume := by
          rw [hF, ← hφc, ← SchwartzMap.fourier_coe,
            ← eLpNorm_congr_ae ((𝓕 φc : SchwartzMap (Rd d) ℂ).coeFn_toLp 2 volume),
            ← eLpNorm_congr_ae (φc.coeFn_toLp 2 volume), ← Lp.enorm_def, ← Lp.enorm_def,
            ← ofReal_norm, ← ofReal_norm, SchwartzMap.norm_fourier_toL2_eq]
      _ = eLpNorm (φ : Rd d → ℝ) 2 volume :=
          eLpNorm_congr_norm_ae φc.continuous.aestronglyMeasurable
            φ.continuous.aestronglyMeasurable
            (Eventually.of_forall fun x => by rw [hφc, Complex.norm_real])
  · have hFc : Continuous F := by
      rw [hF, ← hφc, ← SchwartzMap.fourier_coe]; exact (𝓕 φc).continuous
    have : Continuous s := by
      simp only [hs]
      exact Continuous.rpow_const (by fun_prop) fun ξ => Or.inl (by positivity)
    have hcj : Continuous fun ξ : Rd d => Rd.coord j ξ := by unfold Rd.coord; fun_prop
    exact (((Complex.continuous_ofReal.comp hsc).mul (((continuous_const.mul
      (Complex.continuous_ofReal.comp hcj)).mul hFc))).measurable.enorm.pow_const 2).aemeasurable

/-- **Subgoal** (Thm 4.2.1 route, C3.2c; extension to `L²` by density): for `d > 0` and
`h ∈ L²`, `‖g_1 ⋆ h‖²_2 + Σ_j ‖R_j T h‖²_2 = ‖h‖²_2`. Sketch: take Schwartz `φ_n → h` in `L²`
(T4.2). Then `g_1 ⋆ φ_n → g_1 ⋆ h` (contraction, T5.3c) and `R_j T φ_n → R_j T h` (T5.3b) in
`L²`, and `g_1 ⋆ ∂_j φ_n = ∂_j (g_1 ⋆ φ_n) = -R_j T φ_n` (T4.1k, T4.1). So C3.2b passes to the
limit, since `L²` convergence gives convergence of the norms. -/
theorem plancherel_potential_one_rieszStein (hd : 0 < d) {h : Rd d → ℝ} (h2 : MemLp h 2 volume) :
    (∫⁻ x, ‖BesselSpace.potential d 1 h x‖ₑ ^ 2) +
        ∑ j : Fin d, ∫⁻ x, ‖theorem_2_6.rieszTransform d j (theorem_2_6.steinOperator d h) x‖ₑ ^ 2 =
      eLpNorm h 2 volume ^ 2 := by
  have hp2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hp1 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have h2' : MemLp h (ENNReal.ofReal 2) volume := by rw [hp2]; exact h2
  -- Step 1: `L²` convergence of `f_n → g` gives convergence of `‖f_n‖²_2`.
  have hconv : ∀ {f : ℕ → Rd d → ℝ} {g : Rd d → ℝ} (hf : ∀ n, MemLp (f n) 2 volume)
      (hg : MemLp g 2 volume), Tendsto (fun n => eLpNorm (f n - g) 2 volume) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (f n) 2 volume ^ 2) atTop (𝓝 (eLpNorm g 2 volume ^ 2)) := by
    intro f g hf hg hlim
    have hL := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2 hlim
    have hn := (continuous_norm.tendsto _).comp hL
    have e : ∀ {k : Rd d → ℝ} (hk : MemLp k 2 volume),
        eLpNorm k 2 volume = ENNReal.ofReal ‖hk.toLp k‖ := fun hk => by
      rw [Lp.norm_toLp, ENNReal.ofReal_toReal hk.eLpNorm_ne_top]
    have hfe : (fun n => eLpNorm (f n) 2 volume ^ 2) =
        fun n => ENNReal.ofReal ‖(hf n).toLp (f n)‖ ^ 2 := funext fun n => by rw [e (hf n)]
    rw [hfe, e hg]
    exact ENNReal.Tendsto.pow ((ENNReal.continuous_ofReal.tendsto _).comp hn)
  -- Step 2: Schwartz approximants `φ_n → h` in `L²` (T4.2).
  obtain ⟨φ, hφ⟩ := theorem_2_6.exists_schwartz_tendsto (p := 2) one_le_two h2'
  rw [hp2] at hφ
  have hφm : ∀ n, MemLp (fun x => φ n x) 2 volume := fun n => (φ n).memLp _
  have hφm' : ∀ n, MemLp (fun x => φ n x) (ENNReal.ofReal 2) volume := fun n => (φ n).memLp _
  obtain ⟨C, hC⟩ := theorem_2_6.rieszStein_bound (d := d) (p := 2) one_lt_two
  have hRm : ∀ j (f : Rd d → ℝ), MemLp f (ENNReal.ofReal 2) volume →
      MemLp (theorem_2_6.rieszTransform d j (theorem_2_6.steinOperator d f)) 2 volume :=
    fun j f hf => by have := (hC j f hf).1; rw [hp2] at this; exact this
  -- Step 3: the potentials and the `R_j T`-gradients converge in `L²` (T5.3b, T5.3c).
  have hu : Tendsto (fun n => eLpNorm (BesselSpace.potential d 1 fun x => φ n x) 2 volume ^ 2)
      atTop (𝓝 (eLpNorm (BesselSpace.potential d 1 h) 2 volume ^ 2)) := by
    refine hconv (fun n => theorem_2_6.memLp_potential one_pos hp1 (hφm n))
      (theorem_2_6.memLp_potential one_pos hp1 h2) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφ
      (fun n => bot_le) fun n => ?_
    exact theorem_2_6.eLpNorm_potential_one_sub_le hp1 (hφm n) h2
  have hR : ∀ j : Fin d, Tendsto (fun n => eLpNorm (theorem_2_6.rieszTransform d j
      (theorem_2_6.steinOperator d fun x => φ n x)) 2 volume ^ 2) atTop
      (𝓝 (eLpNorm (theorem_2_6.rieszTransform d j (theorem_2_6.steinOperator d h)) 2 volume ^ 2))
      := by
    intro j
    obtain ⟨C', hC'⟩ := theorem_2_6.memLp_rieszTransform hd j one_lt_two
    refine hconv (fun n => hRm j _ (hφm' n)) (hRm j _ h2') ?_
    have h2C : Tendsto (fun n => (2 * (C' : ℝ≥0∞)) *
        eLpNorm (fun x => φ n x - h x) 2 volume) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hφ (Or.inr (by finiteness))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2C
      (fun n => bot_le) fun n => ?_
    have := theorem_2_6.eLpNorm_rieszTransform_steinOperator_sub_le hd j one_lt_two hC'
      (hφm' n) h2'
    rw [hp2] at this
    exact this
  -- Step 4: the Schwartz identity (C3.2b), with `∂_j (g_1 ⋆ φ) = g_1 ⋆ ∂_j φ = -R_j T φ`.
  have hid : ∀ n, eLpNorm (BesselSpace.potential d 1 fun x => φ n x) 2 volume ^ 2 +
      ∑ j : Fin d, eLpNorm (theorem_2_6.rieszTransform d j
        (theorem_2_6.steinOperator d fun x => φ n x)) 2 volume ^ 2 =
      eLpNorm (fun x => φ n x) 2 volume ^ 2 := by
    intro n
    rw [← plancherel_potential_one_schwartz (φ n), eLpNorm_two_sq
        (theorem_2_6.contDiff_potential_schwartz one_pos (φ n)).continuous.aestronglyMeasurable]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eLpNorm_two_sq (hRm j _ (hφm' n)).aestronglyMeasurable]
    refine lintegral_congr fun x => ?_
    rw [← theorem_2_6.fderiv_potential_schwartz one_pos j (φ n) x,
      theorem_2_6.fderiv_potential_one_schwartz hd j (φ n) x, enorm_neg]
  -- Step 5: pass to the limit.
  have hlim := hu.add (tendsto_finsetSum Finset.univ fun j _ => hR j)
  simp only [hid] at hlim
  have hφl := hconv hφm h2 (by simpa [Pi.sub_def] using hφ)
  rw [← eLpNorm_two_sq (theorem_2_6.memLp_potential one_pos hp1 h2).aestronglyMeasurable,
    Finset.sum_congr rfl fun j _ => (eLpNorm_two_sq (hRm j _ h2').aestronglyMeasurable).symm]
  exact tendsto_nhds_unique hlim hφl

/-- **Subgoal** (Thm 4.2.1 route, C3.2d; uniqueness of the gradient): for `d > 0`, `h ∈ L²` and
any weak gradient `G` of `g_1 ⋆ h`, `∫ |G|² = Σ_j ∫ |R_j T h|²`. Sketch: `|G|² = Σ_j |G^j|²`
pointwise. Each `G^j` and `-R_j T h` are weak derivatives `∂_j (g_1 ⋆ h)` (T4.4), so they agree
a.e. by uniqueness of weak derivatives (the existing `IsWeakDerivative.ae_unique`, Section 2.1;
it is already imported, so nothing is copied). -/
theorem lintegral_weakGradient_sq_eq (hd : 0 < d) {h : Rd d → ℝ}
    (h2 : MemLp h 2 volume) {G : Rd d → Rd d}
    (hG : IsWeakGradient (BesselSpace.potential d 1 h) G) :
    ∫⁻ x, ‖G x‖ₑ ^ 2 =
      ∑ j : Fin d, ∫⁻ x, ‖theorem_2_6.rieszTransform d j (theorem_2_6.steinOperator d h) x‖ₑ ^ 2 :=
          by
  have h2' : MemLp h (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]; exact h2
  -- Step 1: `|G|² = Σ_j |G^j|²` pointwise.
  have hpt : ∀ x, ‖G x‖ₑ ^ 2 = ∑ j : Fin d, ‖Rd.coord j (G x)‖ₑ ^ 2 := by
    intro x
    have he : ∀ {E : Type} [NormedAddCommGroup E] (z : E), ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) :=
      fun z => by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp only [he]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Rd.coord, Rd.basisVec, EuclideanSpace.inner_single_right]
  -- Step 2: uniqueness of weak derivatives (`IsWeakDerivative.ae_unique`, Section 2.1) against
  -- the explicit weak derivative `∂_j (g_1 ⋆ h) = -R_j T h` (T4.4).
  have hae : ∀ j : Fin d, (fun x => Rd.coord j (G x)) =ᵐ[volume]
      fun x => -theorem_2_6.rieszTransform d j (theorem_2_6.steinOperator d h) x := fun j =>
    IsWeakDerivative.ae_unique (hG j)
      (theorem_2_6.isWeakDerivative_potential_one hd j one_lt_two h2')
  simp_rw [hpt]
  rw [lintegral_finsetSum' _ fun j _ =>
    ((hG j).2.1.aestronglyMeasurable.enorm.pow_const 2)]
  refine Finset.sum_congr rfl fun j _ => lintegral_congr_ae ?_
  filter_upwards [hae j] with x hx
  rw [hx, enorm_neg]

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, C3.2; Plancherel with the multiplier
`(1 + 4π²|ξ|²)^{-1/2}`): `‖g_1 ⋆ h‖²_{L²} + ‖∇(g_1 ⋆ h)‖²_{L²} = ‖h‖²_{L²}`. -/
theorem plancherel_potential_one {h : Rd d → ℝ} (hm : Measurable h) (h2 : MemLp h 2 volume)
    {G : Rd d → Rd d} (hG : IsWeakGradient (BesselSpace.potential d 1 h) G) :
    (∫⁻ x, ‖BesselSpace.potential d 1 h x‖ₑ ^ 2) + ∫⁻ x, ‖G x‖ₑ ^ 2 = eLpNorm h 2 volume ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- Dimension `0`: `g_1 ⋆ h = h` (T7.1c) and `ℝ⁰ = {0}`, so `G = 0`.
    have hG0 : ∀ x, ‖G x‖ₑ = 0 := fun x => by
      rw [Subsingleton.elim (G x) 0, enorm_zero]
    simp only [hG0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, lintegral_zero,
      add_zero, theorem_2_6.potential_dim_zero one_pos]
    exact (eLpNorm_two_sq h2.aestronglyMeasurable).symm
  · -- `d > 0`: C3.2d then C3.2c.
    rw [lintegral_weakGradient_sq_eq hd h2 hG]
    exact plancherel_potential_one_rieszStein hd h2

/-- **Subgoal** (Thm 4.2.1 route, C3): `𝓔_1(g_1 ⋆ h) ≤ ‖h‖²_{L²}` (the factor `½` only
helps). -/
theorem energyOne_potential_le {h : Rd d → ℝ} (hm : Measurable h) (h2 : MemLp h 2 volume) :
    ∃ G : Rd d → Rd d, IsWeakGradient (BesselSpace.potential d 1 h) G ∧
      energyOne (BesselSpace.potential d 1 h) G ≤ eLpNorm h 2 volume ^ 2 := by
  obtain ⟨G, hG, -⟩ := exists_weakGradient_potential_one hm h2
  refine ⟨G, hG, ?_⟩
  rw [energyOne, ← plancherel_potential_one hm h2 hG, add_comm (∫⁻ x, _ ∂volume)]
  gcongr
  calc 2⁻¹ * ∫⁻ x, ‖G x‖ₑ ^ 2 ≤ 1 * ∫⁻ x, ‖G x‖ₑ ^ 2 := by
        gcongr; exact ENNReal.inv_le_one.2 one_le_two
    _ = _ := one_mul _

/-- **Subgoal** (Thm 4.2.1 route, C4.1): weak gradients scale: `∇(c u) = c ∇u`. -/
theorem isWeakGradient_const_smul {u : Rd d → ℝ} {G : Rd d → Rd d} (hG : IsWeakGradient u G)
    (c : ℝ) : IsWeakGradient (fun x => c * u x) (fun x => c • G x) := by
  intro i
  obtain ⟨hu, hg, hint⟩ := hG i
  refine ⟨?_, ?_, fun φ hφ hφc => ?_⟩
  · have := hu.smul c
    convert this using 1
  · have := hg.smul c
    convert this using 1
    funext x
    simp [Rd.coord, inner_smul_left]
  · have h1 := hint φ hφ hφc
    have e1 : (fun x => c * u x * IsWeakDerivative.testDeriv (Pi.single i 1) φ x) =
        fun x => c * (u x * IsWeakDerivative.testDeriv (Pi.single i 1) φ x) := by
      funext x; ring
    have e2 : (fun x => Rd.coord i (c • G x) * φ x) = fun x => c * (Rd.coord i (G x) * φ x) := by
      funext x; simp [Rd.coord, inner_smul_left]; ring
    simp only at e1 e2 ⊢
    rw [e1, e2, integral_const_mul, integral_const_mul, h1]
    ring

/-- **Subgoal** (Thm 4.2.1 route, C4.2): `𝓔_1(c u) = c² 𝓔_1(u)`. -/
theorem energyOne_const_smul (u : Rd d → ℝ) (G : Rd d → Rd d) (c : ℝ) :
    energyOne (fun x => c * u x) (fun x => c • G x) = ENNReal.ofReal (c ^ 2) * energyOne u G := by
  have hc : ‖c‖ₑ ^ 2 = ENNReal.ofReal (c ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  unfold energyOne
  simp_rw [enorm_smul, enorm_mul, mul_pow, hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
  ring

/-- **Subgoal** (Thm 4.2.1 route, C4): the open superlevel set `{g_1 ⋆ h > 1 - δ}` has
`Cap_1 ≤ (1 - δ)^{-2} ‖h‖²_{L²}` (test function `(1-δ)^{-1} g_1 ⋆ h`). -/
theorem capOneOpen_superlevel_le {h : Rd d → ℝ} (hm : Measurable h) (h0 : 0 ≤ h)
    (h2 : MemLp h 2 volume) {δ : ℝ} (_hδ0 : 0 < δ) (hδ1 : δ < 1) :
    capOneOpen {x | ENNReal.ofReal (1 - δ) < BesselSpace.nonnegPotential d 1 h x} ≤
      ENNReal.ofReal (((1 - δ)⁻¹) ^ 2) * eLpNorm h 2 volume ^ 2 := by
  have hc0 : 0 < 1 - δ := by linarith
  set U := {x | ENNReal.ofReal (1 - δ) < BesselSpace.nonnegPotential d 1 h x} with hUdef
  have hUm : MeasurableSet U := (isOpen_superlevel_nonnegPotential hm h0 _).measurableSet
  -- Step 1: the test function `u = (1-δ)^{-1} g_1 ⋆ h` with gradient `(1-δ)^{-1} G` (C3, C4.1).
  obtain ⟨G, hG, hE⟩ := energyOne_potential_le hm h2
  -- Step 2: `u ≥ 1` a.e. on `U`, since `g_1 ⋆ h` agrees a.e. with its `[0, ∞]` version (C2).
  have hu : ∀ᵐ x ∂volume.restrict U, 1 ≤ (1 - δ)⁻¹ * BesselSpace.potential d 1 h x := by
    filter_upwards [ae_restrict_of_ae (nonnegPotential_eq_ofReal_ae hm h0 h2),
      ae_restrict_mem hUm] with x hx hxU
    have hlt : 1 - δ < BesselSpace.potential d 1 h x := by
      have : ENNReal.ofReal (1 - δ) < ENNReal.ofReal (BesselSpace.potential d 1 h x) := by
        rw [← hx]; exact hxU
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0.le).1 this
    rw [le_inv_mul_iff₀ hc0, mul_one]
    exact hlt.le
  -- Step 3: `Cap_1(U) ≤ 𝓔_1(u) = (1-δ)^{-2} 𝓔_1(g_1 ⋆ h) ≤ (1-δ)^{-2} ‖h‖²` (C4.2).
  calc capOneOpen U
      ≤ energyOne (fun x => (1 - δ)⁻¹ * BesselSpace.potential d 1 h x)
          (fun x => (1 - δ)⁻¹ • G x) :=
        iInf_le_of_le _ (iInf_le_of_le _ (iInf_le_of_le (isWeakGradient_const_smul hG _)
          (iInf_le _ hu)))
    _ = ENNReal.ofReal (((1 - δ)⁻¹) ^ 2) * energyOne (BesselSpace.potential d 1 h) G :=
        energyOne_const_smul _ _ _
    _ ≤ _ := by gcongr

/-- **Subgoal** (Thm 4.2.1 route, C5): a `(1,2)`-null set (Definition 2.7) lies in open sets
of arbitrarily small `1`-capacity. -/
theorem exists_open_capOneOpen_lt {S : Set (Rd d)} (h : besselCapacity.IsNull d 1 2 S)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ U, IsOpen U ∧ S ⊆ U ∧ capOneOpen U < ε := by
  -- Step 1: capacity zero gives an admissible `h ≥ 0` with `g_1 ⋆ h ≥ 1` on `S` and
  -- `‖h‖²_2 < ε / 4`.
  have hpos : besselCapacity d 1 2 S < ε / 4 := by
    rw [h]; exact ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨g, hgm, hg0, hgS, hglt⟩ := besselCapacity.exists_feasible_lt hpos
  have hglt' : eLpNorm g 2 volume ^ 2 < ε / 4 := by
    have : ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) := by norm_num
    rwa [this, ENNReal.rpow_natCast] at hglt
  have hg2 : MemLp g 2 volume := by
    have : eLpNorm g 2 volume ^ 2 < ⊤ := hglt'.trans_le le_top
    exact lt_top_iff_ne_top.2 fun ht => by rw [ht] at this; simp at this
  -- Step 2: the open superlevel set `{g_1 ⋆ g > 1/2}` (C1) contains `S` and has
  -- `Cap_1 ≤ 4 ‖g‖²_2 < ε` (C4 with `δ = 1/2`).
  refine ⟨{x | ENNReal.ofReal (1 - 1 / 2) < BesselSpace.nonnegPotential d 1 g x},
    isOpen_superlevel_nonnegPotential hgm hg0 _, fun x hx => ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (hgS x hx)
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).2 (by norm_num)
  · refine (capOneOpen_superlevel_le hgm hg0 hg2 (by norm_num) (by norm_num)).trans_lt ?_
    have h4 : ENNReal.ofReal (((1 - 1 / 2 : ℝ)⁻¹) ^ 2) = 4 := by
      rw [show (((1 - 1 / 2 : ℝ)⁻¹) ^ 2) = (4 : ℝ) by norm_num]; norm_num
    rw [h4, mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)).1 hglt'

/-! ### M: Markov property of the canonical process -/

/-- **Subgoal** (Thm 4.2.1 route, M1): `B(0) = y` `ℙ_y`-a.s. -/
theorem ae_B_zero (hT : 0 ≤ T) (y : Rd d) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) y, CanonicalWienerSpace.B 0 ω = y := by
  have h0I : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hBm : Measurable (CanonicalWienerSpace.B (d := d) (T := T) 0) := by
    unfold CanonicalWienerSpace.B
    simp only [h0I, dite_true]
    exact ContinuousMap.measurable_eval _
  obtain ⟨Ω', _, Q, W, hW, hQ, hB, hind, hP⟩ := CanonicalWienerSpace.isLaw_P (T := T) y
  have hG : AEMeasurable (fun ω' => CanonicalWienerSpace.ofCoords (T := T) y
      (fun i t => W i t ω') fun i => hW i ω') Q := by
    refine CanonicalWienerSpace.aemeasurable_of_aemeasurable_eval fun r => ?_
    simp only [CanonicalWienerSpace.ofCoords, ContinuousMap.coe_mk]
    exact aemeasurable_const.add (Finset.aemeasurable_fun_sum _ fun i _ =>
      ((hB i).toIsPreBrownianReal.aemeasurable _).smul_const _)
  rw [hP, ae_map_iff hG (measurableSet_eq_fun hBm measurable_const)]
  have h0 : ∀ᵐ ω' ∂Q, ∀ i, W i 0 ω' = 0 :=
    ae_all_iff.2 fun i => (hB i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [h0] with ω' hω'
  simp [CanonicalWienerSpace.B, h0I, CanonicalWienerSpace.ofCoords, hω']

/-- **Subgoal** (Thm 4.2.1 route, M2.1): for independent real Brownian motions `W^1, …, W^d`,
the vector `(W^i_s)_i` has law `N(0, s)^{⊗d}`. -/
theorem map_W_eval_eq_pi {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {W : Fin d → ℝ≥0 → Ω' → ℝ}
    (hB : ∀ i, ProbabilityTheory.IsBrownianReal (W i) Q)
    (hind : ProbabilityTheory.iIndepFun (fun i ω' t => W i t ω') Q) (s : ℝ≥0) :
    Q.map (fun ω' i => W i s ω') =
      Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 s := by
  have hind' : ProbabilityTheory.iIndepFun (fun i ω' => W i s ω') Q :=
    hind.comp (fun _ (p : ℝ≥0 → ℝ) => p s) fun _ => measurable_pi_apply s
  have hL := fun i => (hB i).toIsPreBrownianReal.hasLaw_eval s
  rw [(ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun i => (hL i).aemeasurable).1 hind']
  congr 1; funext i; exact (hL i).map_eq

/-- **Subgoal** (Thm 4.2.1 route, M2.2; Tonelli in `n` variables): the lower integral of a
product of coordinate functions over `Measure.pi` is the product of the lower integrals. -/
theorem lintegral_fin_prod_eq_prod {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (i : Fin n) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  set_option backward.isDefEq.respectTransparency false in
  induction n with
  | zero => simp
  | succ n n_ih =>
      calc
        _ = ∫⁻ x : E 0 × ((i : Fin n) → E (Fin.succ i)),
            f 0 x.1 * ∏ i : Fin n, f (Fin.succ i) (x.2 i)
            ∂((μ 0).prod (Measure.pi (fun i ↦ μ i.succ))) := by
          rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
            (MeasurableEquiv.measurableEmbedding _)]
          simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
            Fin.zero_succAbove, cast_eq, Fin.cons_zero]
        _ = (∫⁻ x, f 0 x ∂μ 0)
            * ∏ i : Fin n, ∫⁻ (x : E (Fin.succ i)), f (Fin.succ i) x ∂(μ i.succ) := by
          rw [← n_ih (fun i => hf i.succ), ← lintegral_prod_mul (hf 0).aemeasurable
            (Finset.measurable_prod _ fun i _ => (hf i.succ).comp
                (measurable_pi_apply i)).aemeasurable]
        _ = ∏ i, ∫⁻ x, f i x ∂(μ i) := by rw [Fin.prod_univ_succ]

/-- **Subgoal** (Thm 4.2.1 route, M2.3; Tonelli over a finite index type): `M2.2` for a general
`Fintype` index. -/
theorem lintegral_pi_prod_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ a, f i a ∂μ i := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft _ e).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_prod_eq_prod fun i => hf (e i)

/-- **Subgoal** (Thm 4.2.1 route, M2.4): `N(0, s)^{⊗d}` has density `∏_i φ_s(x_i)` w.r.t.
Lebesgue measure on `ℝ^{Fin d}`. -/
theorem pi_gaussianReal_eq_withDensity {s : ℝ≥0} (hs : s ≠ 0) :
    Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 s) =
      volume.withDensity fun x => ∏ i, ProbabilityTheory.gaussianPDF 0 s (x i) := by
  refine Measure.pi_eq fun t ht => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht), volume_pi, Measure.restrict_pi_pi,
    lintegral_pi_prod_eq_prod fun _ => ProbabilityTheory.measurable_gaussianPDF _ _]
  exact Finset.prod_congr rfl fun i _ => (ProbabilityTheory.gaussianReal_apply 0 hs (t i)).symm

/-- **Subgoal** (Thm 4.2.1 route, M2.5): the product of `d` one-dimensional `N(0,s)` densities is
the heat kernel `p_s` on `ℝ^d`. -/
theorem prod_gaussianPDF_eq_heatKernel {s : ℝ≥0} (hs : 0 < s) (x : Fin d → ℝ) :
    ∏ i, ProbabilityTheory.gaussianPDF 0 s (x i) =
      ENNReal.ofReal (heatKernel d s (WithLp.toLp 2 x)) := by
  simp only [ProbabilityTheory.gaussianPDF]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => ProbabilityTheory.gaussianPDFReal_nonneg _ _ _]
  congr 1
  have hs' : (0 : ℝ) < s := hs
  simp only [ProbabilityTheory.gaussianPDFReal, sub_zero, heatKernel]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, EuclideanSpace.real_norm_sq_eq]
  congr 1
  · have h2 : (0 : ℝ) < 2 * Real.pi * s := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2.le, ← Real.rpow_natCast, ← Real.rpow_mul h2.le]
    congr 1; ring
  · simp only [neg_div, Finset.sum_div, Finset.sum_neg_distrib]

/-- **Subgoal** (Thm 4.2.1 route, M2): the law of `B(s)` under `ℙ_y` has density
`p_s(· - y)`. -/
theorem lintegral_B_eq_heatSemigroup {s : ℝ} (hs : 0 < s) (hsT : s ≤ T) {g : Rd d → ℝ≥0∞}
    (hg : Measurable g) (y : Rd d) :
    ∫⁻ ω, g (CanonicalWienerSpace.B s ω) ∂CanonicalWienerSpace.P (T := T) y =
      heatSemigroup d s g y := by
  obtain ⟨Ω', _, Q, W, hW, hQ, hB, hind, hP⟩ := CanonicalWienerSpace.isLaw_P (T := T) y
  have hsI : s ∈ Icc 0 T := ⟨hs.le, hsT⟩
  have hBm : Measurable (CanonicalWienerSpace.B (d := d) (T := T) s) := by
    unfold CanonicalWienerSpace.B
    simp only [hsI, dite_true]
    exact ContinuousMap.measurable_eval _
  have hG : AEMeasurable (fun ω' => CanonicalWienerSpace.ofCoords (T := T) y
      (fun i t => W i t ω') fun i => hW i ω') Q := by
    refine CanonicalWienerSpace.aemeasurable_of_aemeasurable_eval fun r => ?_
    simp only [CanonicalWienerSpace.ofCoords, ContinuousMap.coe_mk]
    exact aemeasurable_const.add (Finset.aemeasurable_fun_sum _ fun i _ =>
      ((hB i).toIsPreBrownianReal.aemeasurable _).smul_const _)
  set φ : (Fin d → ℝ) → Rd d := fun v => y + WithLp.toLp 2 v with hφ
  have hφm : Measurable φ := measurable_const.add (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
  have hV : AEMeasurable (fun ω' i => W i s.toNNReal ω') Q :=
    AEMeasurable.of_eval fun i => (hB i).toIsPreBrownianReal.aemeasurable _
  have hcomp : ∀ ω', CanonicalWienerSpace.B s (CanonicalWienerSpace.ofCoords (T := T) y
      (fun i t => W i t ω') fun i => hW i ω') = φ (fun i => W i s.toNNReal ω') := by
    intro ω'
    simp only [CanonicalWienerSpace.B, hsI, dite_true, CanonicalWienerSpace.ofCoords,
      ContinuousMap.coe_mk, hφ]
    congr 1
    ext j
    simp [Rd.basisVec, Pi.single_apply]
  have hs0 : s.toNNReal ≠ 0 := by simpa using hs
  have hsr : ((s.toNNReal : ℝ)) = s := Real.coe_toNNReal _ hs.le
  rw [hP, lintegral_map' (f := fun ω => g (CanonicalWienerSpace.B s ω))
      (hg.comp hBm).aemeasurable hG]
  simp_rw [hcomp]
  rw [← lintegral_map' (f := fun v => g (φ v)) (hg.comp hφm).aemeasurable hV,
      map_W_eval_eq_pi hB hind,
    pi_gaussianReal_eq_withDensity hs0,
    lintegral_withDensity_eq_lintegral_mul _ (f := fun x : Fin d → ℝ => ∏ i,
        ProbabilityTheory.gaussianPDF 0 s.toNNReal (x i))
      (Finset.measurable_prod _ fun i _ => (ProbabilityTheory.measurable_gaussianPDF _ _).comp
          (measurable_pi_apply i))
      (show Measurable fun a => g (φ a) from hg.comp hφm)]
  simp only [Pi.mul_apply, prod_gaussianPDF_eq_heatKernel (pos_iff_ne_zero.2 hs0), hsr, hφ]
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [show (∫⁻ a : Fin d → ℝ, ENNReal.ofReal (heatKernel d s (WithLp.toLp 2 a)) * g
      (y + WithLp.toLp 2 a))
      = ∫⁻ z : Rd d, ENNReal.ofReal (heatKernel d s z) * g (y + z) from
    hmp.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
      (fun z : Rd d => ENNReal.ofReal (heatKernel d s z) * g (y + z))]
  unfold heatSemigroup
  rw [← lintegral_add_right_eq_self (fun z : Rd d => ENNReal.ofReal (heatKernel d s
      (z - y)) * g z) y]
  simp only [add_sub_cancel_right, add_comm y]

/-- **Subgoal** (Thm 4.2.1 route, M0): a map into `C([0,T'], ℝ^d)` is measurable once every
evaluation is (Borel = cylinder σ-algebra). -/
theorem measurable_of_eval {α : Type*} [MeasurableSpace α] {T' : ℝ} {g : α → CanonicalWienerSpace d
    T'}
    (hg : ∀ s, Measurable fun a => g a s) : Measurable g := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap g (inferInstance : MeasurableSpace (CanonicalWienerSpace d T')) ≤ _
  rw [CanonicalWienerSpace.measurableSpace_eq_comap_coe, MeasurableSpace.comap_comp]
  exact (measurable_pi_iff.2 hg).comap_le

/-- **Subgoal** (Thm 4.2.1 route, M3): restricting `ℙ_y` on `C([0,T])` to `[0,T']` gives
`ℙ_y` on `C([0,T'])` (uniqueness of the law). -/
theorem map_restrictPath {T' : ℝ} (_hT' : 0 ≤ T') (h : T' ≤ T) (y : Rd d) :
    (CanonicalWienerSpace.P (T := T) y).map (restrictPath h) = CanonicalWienerSpace.P
        (T := T') y := by
  obtain ⟨Ω', _, Q, W, hW, hQ, hB, hind, hP⟩ := CanonicalWienerSpace.isLaw_P (T := T) y
  have hG : AEMeasurable (fun ω' => CanonicalWienerSpace.ofCoords (T := T) y
      (fun i t => W i t ω') fun i => hW i ω') Q := by
    refine CanonicalWienerSpace.aemeasurable_of_aemeasurable_eval fun r => ?_
    simp only [CanonicalWienerSpace.ofCoords, ContinuousMap.coe_mk]
    exact aemeasurable_const.add (Finset.aemeasurable_fun_sum _ fun i _ =>
      ((hB i).toIsPreBrownianReal.aemeasurable _).smul_const _)
  have hr : Measurable (restrictPath (d := d) h) := measurable_of_eval fun s =>
      ContinuousMap.measurable_eval _
  refine CanonicalWienerSpace.isLaw_unique ?_ (CanonicalWienerSpace.isLaw_P y)
  refine ⟨Ω', inferInstance, Q, W, hW, hQ, hB, hind, ?_⟩
  rw [hP, AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hG]
  rfl

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, M4.1; independence of vector functionals): if
`X_1, …, X_d` are independent and, for each `i`, `φ(X_i)` and `ψ(X_i)` are independent, then the
vectors `(φ(X_i))_i` and `(ψ(X_i))_i` are independent. Sketch: the joint law of
`((φ X_i, ψ X_i))_i` is `⊗_i (law φX_i ⊗ law ψX_i)`; regroup it with the measurable equivalence
`(ι → α × β) ≃ (ι → α) × (ι → β)` (Mathlib's `measurePreserving_arrowProdEquivProdArrow`). -/
theorem indepFun_pi_of_iIndepFun {Ω ι γ α β : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace γ] [MeasurableSpace α] [MeasurableSpace β] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {X : ι → Ω → γ} (hX : ∀ i, AEMeasurable (X i) Q)
    (hind : ProbabilityTheory.iIndepFun X Q) {φ : γ → α} {ψ : γ → β} (hφ : Measurable φ)
    (hψ : Measurable ψ)
    (hpair : ∀ i, ProbabilityTheory.IndepFun (fun ω => φ (X i ω)) (fun ω => ψ (X i ω)) Q) :
    ProbabilityTheory.IndepFun (fun ω i => φ (X i ω)) (fun ω i => ψ (X i ω)) Q := by
  have hφX : ∀ i, AEMeasurable (fun ω => φ (X i ω)) Q := fun i => hφ.comp_aemeasurable (hX i)
  have hψX : ∀ i, AEMeasurable (fun ω => ψ (X i ω)) Q := fun i => hψ.comp_aemeasurable (hX i)
  have hpX : ∀ i, AEMeasurable (fun ω => (φ (X i ω), ψ (X i ω))) Q := fun i =>
    (hφX i).prodMk (hψX i)
  have hΦ : AEMeasurable (fun ω i => φ (X i ω)) Q := AEMeasurable.of_eval hφX
  have hΨ : AEMeasurable (fun ω i => ψ (X i ω)) Q := AEMeasurable.of_eval hψX
  have hiφ : ProbabilityTheory.iIndepFun (fun i ω => φ (X i ω)) Q :=
    hind.comp (fun _ => φ) fun _ => hφ
  have hiψ : ProbabilityTheory.iIndepFun (fun i ω => ψ (X i ω)) Q :=
    hind.comp (fun _ => ψ) fun _ => hψ
  have hip : ProbabilityTheory.iIndepFun (fun i ω => (φ (X i ω), ψ (X i ω))) Q :=
    hind.comp (fun _ g => (φ g, ψ g)) fun _ => hφ.prodMk hψ
  have : ∀ i, IsProbabilityMeasure (Q.map fun ω => φ (X i ω)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hφX i)).2 inferInstance
  have : ∀ i, IsProbabilityMeasure (Q.map fun ω => ψ (X i ω)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hψX i)).2 inferInstance
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hΦ hΨ,
    (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map hφX).1 hiφ,
    (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map hψX).1 hiψ]
  have hpi := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map hpX).1 hip
  simp_rw [fun i => (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (hφX i)
    (hψX i)).1 (hpair i)] at hpi
  rw [← (measurePreserving_arrowProdEquivProdArrow α β ι _ _).map_eq, ← hpi,
    AEMeasurable.map_map_of_aemeasurable (MeasurableEquiv.measurable _).aemeasurable
      (AEMeasurable.of_eval hpX)]
  rfl

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, M4.2; weak Markov property of one coordinate): for a
real Brownian motion `W` with continuous paths, the increment path `t ↦ W(s₀+t) - W(s₀)` and the
past `(W(t))_{t ≤ s₀}` are independent as `C`-valued random variables. Sketch: Mathlib's
`IsPreBrownianReal.indepFun_shift` for the product-valued versions, and the Borel σ-algebra of
`C(X, ℝ)` is the cylinder σ-algebra (`X` second countable, locally compact). -/
theorem indepFun_shift_past {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {W : ℝ≥0 → Ω' → ℝ}
    (hW : ∀ ω', Continuous fun t => W t ω') (hB : ProbabilityTheory.IsBrownianReal W Q)
    (s0 : ℝ≥0) :
    ProbabilityTheory.IndepFun
      (fun ω' => (⟨fun t => W (s0 + t) ω' - W s0 ω',
        ((hW ω').comp (continuous_const.add continuous_id)).sub continuous_const⟩ : C(ℝ≥0, ℝ)))
      (fun ω' => (⟨fun t : Iic s0 => W t ω', (hW ω').comp continuous_subtype_val⟩ :
        C(Iic s0, ℝ))) Q := by
  have hcoe : ∀ (X : Type) [TopologicalSpace X] [SecondCountableTopology X]
      [LocallyCompactSpace X], (ContinuousMap.measurableSpace : MeasurableSpace C(X, ℝ)) =
        MeasurableSpace.comap (fun c : C(X, ℝ) => (c : X → ℝ)) MeasurableSpace.pi := by
    intro X _ _ _
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  have : CompactSpace (Iic s0) :=
    isCompact_iff_compactSpace.1 (by rw [← Set.Icc_bot]; exact isCompact_Icc)
  have h := hB.toIsPreBrownianReal.indepFun_shift s0
  rw [ProbabilityTheory.IndepFun_iff_Indep] at h ⊢
  rw [hcoe ℝ≥0, hcoe (Iic s0), MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  exact h

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, M4.3): the coordinate paths `W^1, …, W^d`, as
`C(ℝ≥0, ℝ)`-valued random variables, are independent. Sketch: the Borel σ-algebra of
`C(ℝ≥0, ℝ)` is the cylinder σ-algebra, so the generated σ-algebras are unchanged. -/
theorem iIndepFun_continuousMap {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {W : Fin d → ℝ≥0 → Ω' → ℝ}
    (hW : ∀ i ω', Continuous fun t => W i t ω')
    (hind : ProbabilityTheory.iIndepFun (fun i ω' t => W i t ω') Q) :
    ProbabilityTheory.iIndepFun (fun i ω' => (⟨fun t => W i t ω', hW i ω'⟩ : C(ℝ≥0, ℝ))) Q := by
  have hcoe : (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ≥0, ℝ)) =
      MeasurableSpace.comap (fun c : C(ℝ≥0, ℝ) => (c : ℝ≥0 → ℝ)) MeasurableSpace.pi := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  rw [ProbabilityTheory.iIndepFun_iff_iIndep] at hind ⊢
  simp only [hcoe, MeasurableSpace.comap_comp]
  exact hind

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, M4.4): the shifted coordinates
`W^i(s₀ + ·) - W^i(s₀)` are again independent Brownian motions (Mathlib's
`IsBrownianReal.shift`), so `x + ∑_i (W^i(s₀ + ·) - W^i(s₀)) e_i` has law `ℙ_x` on
`C([0, T'], ℝ^d)` (uniqueness of the law). -/
theorem P_eq_map_shift {T' : ℝ} {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {W : Fin d → ℝ≥0 → Ω' → ℝ} (hW : ∀ i ω', Continuous fun t => W i t ω')
    (hQ : IsProbabilityMeasure Q) (hB : ∀ i, ProbabilityTheory.IsBrownianReal (W i) Q)
    (hind : ProbabilityTheory.iIndepFun (fun i ω' t => W i t ω') Q) (s0 : ℝ≥0) (x : Rd d) :
    CanonicalWienerSpace.P (T := T') x = Q.map fun ω' => CanonicalWienerSpace.ofCoords x
      (fun i t => W i (s0 + t) ω' - W i s0 ω')
      (fun i => ((hW i ω').comp (continuous_const.add continuous_id)).sub continuous_const) := by
  have hind' : ProbabilityTheory.iIndepFun
      (fun i ω' (t : ℝ≥0) => W i (s0 + t) ω' - W i s0 ω') Q :=
    hind.comp (fun _ g t => g (s0 + t) - g s0) fun _ => by fun_prop
  exact CanonicalWienerSpace.isLaw_unique (CanonicalWienerSpace.isLaw_P x)
    ⟨Ω', inferInstance, Q, fun i t ω' => W i (s0 + t) ω' - W i s0 ω',
      fun i ω' => ((hW i ω').comp (continuous_const.add continuous_id)).sub continuous_const,
      hQ, fun i => (hB i).shift s0, hind', rfl⟩

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, M4.5): the pathwise identity
`θ_s(y + W) = (y + W(s)) + (W(s + ·) - W(s))` for paths built from coordinates. -/
theorem shiftPath_ofCoords {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (y : Rd d) (w : Fin d → ℝ≥0 → ℝ)
    (hw : ∀ i, Continuous (w i)) :
    shiftPath s hs (CanonicalWienerSpace.ofCoords (T := T) y w hw) =
      CanonicalWienerSpace.ofCoords (T := T - s)
        (CanonicalWienerSpace.B s (CanonicalWienerSpace.ofCoords (T := T) y w hw))
        (fun i t => w i (s.toNNReal + t) - w i s.toNNReal)
        (fun i => ((hw i).comp (continuous_const.add continuous_id)).sub continuous_const) := by
  ext u : 1
  have hu : 0 ≤ (u : ℝ) := u.2.1
  simp only [shiftPath, CanonicalWienerSpace.ofCoords, CanonicalWienerSpace.B,
    dite_eq_left (show s ∈ Icc (0 : ℝ) T from ⟨hs, hsT⟩), ContinuousMap.coe_mk]
  rw [Real.toNNReal_add hu hs, add_comm (u : ℝ).toNNReal, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_smul, add_sub_cancel]

/-- **Subgoal** (Thm 4.2.1 route, M5.1): translation invariance,
`ℙ_y = (ω ↦ ω + y)_* ℙ_0`. -/
theorem P_eq_map_add (y : Rd d) :
    CanonicalWienerSpace.P (T := T) y =
      (CanonicalWienerSpace.P (T := T) 0).map (fun ω => ω + ContinuousMap.const _ y) := by
  obtain ⟨Ω', _, Q, W, hW, hQ, hB, hind, hP⟩ := CanonicalWienerSpace.isLaw_P (T := T) (0 : Rd d)
  have hG : AEMeasurable (fun ω' => CanonicalWienerSpace.ofCoords (T := T) (0 : Rd d)
      (fun i t => W i t ω') fun i => hW i ω') Q := by
    refine CanonicalWienerSpace.aemeasurable_of_aemeasurable_eval fun r => ?_
    simp only [CanonicalWienerSpace.ofCoords, ContinuousMap.coe_mk]
    exact aemeasurable_const.add (Finset.aemeasurable_fun_sum _ fun i _ =>
      ((hB i).toIsPreBrownianReal.aemeasurable _).smul_const _)
  have hadd : Measurable fun ω : CanonicalWienerSpace d T => ω + ContinuousMap.const _ y :=
    (continuous_id.add continuous_const).measurable
  refine CanonicalWienerSpace.isLaw_unique (CanonicalWienerSpace.isLaw_P y)
    ⟨Ω', inferInstance, Q, W, hW, hQ, hB, hind, ?_⟩
  rw [hP, AEMeasurable.map_map_of_aemeasurable hadd.aemeasurable hG]
  congr 1
  funext ω'
  ext s : 1
  simp only [Function.comp_apply, ContinuousMap.add_apply, ContinuousMap.const_apply,
    CanonicalWienerSpace.ofCoords, ContinuousMap.coe_mk, zero_add]
  exact add_comm _ _

/-- **Subgoal** (Thm 4.2.1 route, M5): `y ↦ 𝔼_y[F]` is measurable for measurable `F ≥ 0`. -/
theorem measurable_lintegral_P {f : CanonicalWienerSpace d T → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun y : Rd d => ∫⁻ ω, f ω ∂CanonicalWienerSpace.P (T := T) y := by
  have hadd : ∀ y : Rd d, Measurable fun ω : CanonicalWienerSpace d T => ω + ContinuousMap.const _
      y :=
    fun y => measurable_of_eval fun s => (ContinuousMap.measurable_eval s).add_const _
  have heq : (fun y : Rd d => ∫⁻ ω, f ω ∂CanonicalWienerSpace.P (T := T) y) =
      fun y => ∫⁻ ω, f (ω + ContinuousMap.const _ y) ∂CanonicalWienerSpace.P (T := T) 0 := by
    funext y
    rw [P_eq_map_add y, lintegral_map hf (hadd y)]
  rw [heq]
  have := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) (0 : Rd d)
  have hj : Measurable fun p : Rd d × CanonicalWienerSpace d T => p.2 + ContinuousMap.const _ p.1 :=
    measurable_of_eval fun s => ((ContinuousMap.measurable_eval s).comp measurable_snd).add
        measurable_fst
  exact (hf.comp hj).lintegral_prod_right'

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, M4): simple Markov property at time `s` for the natural
filtration: `𝔼_y[F(θ_s B); A] = 𝔼_y[𝔼_{B(s)}[F]; A]` for `A ∈ 𝓕_s`. Sketch: realize `ℙ_y` as the
law of `y + ∑_i W^i e_i`; the event `A` and `B(s)` are functions of the past `(W^i(t))_{t ≤ s}`,
which is independent of the increment paths `W^i(s + ·) - W^i(s)` (M4.1–M4.3);
`θ_s B = B(s) + (increment path)` (M4.5) and the increment path realizes `ℙ_x` (M4.4), so
Fubini on the product law gives the identity. -/
theorem markov_property {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) {A : Set (CanonicalWienerSpace d T)}
    (hA : MeasurableSet[IsItoIntegral.naturalSigma d T s] A)
    {f : CanonicalWienerSpace d (T - s) → ℝ≥0∞} (hf : Measurable f) (y : Rd d) :
    ∫⁻ ω in A, f (shiftPath s hs ω) ∂CanonicalWienerSpace.P (T := T) y =
      ∫⁻ ω in A, (∫⁻ ω', f ω' ∂CanonicalWienerSpace.P (T := T - s) (CanonicalWienerSpace.B s ω))
        ∂CanonicalWienerSpace.P (T := T) y := by
  obtain ⟨S, hS, rfl⟩ := hA
  obtain ⟨Ω', _, Q, W, hW, hQ, hB, hind, hP⟩ := CanonicalWienerSpace.isLaw_P (T := T) y
  set s0 : ℝ≥0 := s.toNNReal with hs0
  have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs, hsT⟩
  have : CompactSpace (Iic s0) :=
    isCompact_iff_compactSpace.1 (by rw [← Set.Icc_bot]; exact isCompact_Icc)
  -- the path map and its pieces
  set X : Ω' → CanonicalWienerSpace d T := fun ω' => CanonicalWienerSpace.ofCoords y
    (fun i t => W i t ω') fun i => hW i ω' with hXdef
  have hX : AEMeasurable X Q := by
    refine CanonicalWienerSpace.aemeasurable_of_aemeasurable_eval fun r => ?_
    simp only [hXdef, CanonicalWienerSpace.ofCoords, ContinuousMap.coe_mk]
    exact aemeasurable_const.add (Finset.aemeasurable_fun_sum _ fun i _ =>
      ((hB i).toIsPreBrownianReal.aemeasurable _).smul_const _)
  set Xc : Fin d → Ω' → C(ℝ≥0, ℝ) := fun i ω' => ⟨fun t => W i t ω', hW i ω'⟩ with hXc
  have hXcm : ∀ i, AEMeasurable (Xc i) Q := fun i =>
    CanonicalWienerSpace.aemeasurable_of_aemeasurable_eval fun t =>
      (hB i).toIsPreBrownianReal.aemeasurable t
  set φ : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := fun c => ⟨fun t => c (s0 + t) - c s0,
    (c.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩ with hφdef
  set ψ : C(ℝ≥0, ℝ) → C(Iic s0, ℝ) := fun c => ⟨fun t : Iic s0 => c t,
    c.continuous.comp continuous_subtype_val⟩ with hψdef
  have hφ : Measurable φ := ContinuousMap.measurable_iff_eval.2 fun t =>
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hψ : Measurable ψ := ContinuousMap.measurable_iff_eval.2 fun t =>
    ContinuousMap.measurable_eval _
  set Φ : Ω' → Fin d → C(ℝ≥0, ℝ) := fun ω' i => φ (Xc i ω') with hΦdef
  set Ψ : Ω' → Fin d → C(Iic s0, ℝ) := fun ω' i => ψ (Xc i ω') with hΨdef
  have hΦm : AEMeasurable Φ Q := AEMeasurable.of_eval fun i => hφ.comp_aemeasurable (hXcm i)
  have hΨm : AEMeasurable Ψ Q := AEMeasurable.of_eval fun i => hψ.comp_aemeasurable (hXcm i)
  have hI : ProbabilityTheory.IndepFun Ψ Φ Q :=
    (indepFun_pi_of_iIndepFun hXcm (iIndepFun_continuousMap hW hind) hφ hψ fun i =>
      indepFun_shift_past (hW i) (hB i) s0).symm
  -- the deterministic maps
  have hmemI : ∀ v : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ s}, ((v : ℝ)).toNNReal ∈ Iic s0 :=
    fun v => Real.toNNReal_le_toNNReal v.2
  set Λ : (Fin d → C(Iic s0, ℝ)) → ({v : Icc (0 : ℝ) T // (v : ℝ) ≤ s} → Rd d) :=
    fun p v => y + ∑ i, p i ⟨((v : ℝ)).toNNReal, hmemI v⟩ • Rd.basisVec i with hΛdef
  have hΛ : Measurable Λ := by
    refine measurable_pi_iff.2 fun v => ?_
    exact measurable_const.add (Finset.measurable_sum _ fun i _ =>
      ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)).smul_const _)
  set Pz : (Fin d → C(Iic s0, ℝ)) → Rd d :=
    fun p => y + ∑ i, p i ⟨s0, Set.mem_Iic.2 le_rfl⟩ • Rd.basisVec i with hPzdef
  have hPz : Measurable Pz := measurable_const.add (Finset.measurable_sum _ fun i _ =>
    ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)).smul_const _)
  set Ξ : Rd d × (Fin d → C(ℝ≥0, ℝ)) → CanonicalWienerSpace d (T - s) :=
    fun q => CanonicalWienerSpace.ofCoords q.1 (fun i => q.2 i) fun i => (q.2 i).continuous
    with hΞdef
  have hΞ : Measurable Ξ := by
    refine measurable_of_eval fun u => ?_
    simp only [hΞdef, CanonicalWienerSpace.ofCoords, ContinuousMap.coe_mk]
    exact measurable_fst.add (Finset.measurable_sum _ fun i _ =>
      ((ContinuousMap.measurable_eval _).comp ((measurable_pi_apply i).comp
        measurable_snd)).smul_const _)
  -- pointwise identities
  have e1 : ∀ ω', (fun v : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ s} => X ω' v) = Λ (Ψ ω') := by
    intro ω'
    rfl
  have e2 : ∀ ω', CanonicalWienerSpace.B s (X ω') = Pz (Ψ ω') := by
    intro ω'
    simp only [CanonicalWienerSpace.B, dite_eq_left hsI]
    rfl
  have e3 : ∀ ω', shiftPath s hs (X ω') = Ξ (CanonicalWienerSpace.B s (X ω'), Φ ω') := by
    intro ω'
    exact shiftPath_ofCoords hs hsT y (fun i t => W i t ω') fun i => hW i ω'
  -- measurability on path space
  have hev : Measurable fun ω : CanonicalWienerSpace d T =>
      fun v : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ s} => ω v :=
    measurable_pi_iff.2 fun v => ContinuousMap.measurable_eval _
  have hAm : MeasurableSet ((fun ω : CanonicalWienerSpace d T =>
      fun v : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ s} => ω v) ⁻¹' S) := hev hS
  have hshift : Measurable (shiftPath (d := d) (T := T) s hs) :=
    measurable_of_eval fun u => ContinuousMap.measurable_eval _
  have hBs : Measurable (CanonicalWienerSpace.B (d := d) (T := T) s) := by
    have : CanonicalWienerSpace.B (d := d) (T := T) s = fun ω => ω ⟨s, hsI⟩ := by
      funext ω
      simp only [CanonicalWienerSpace.B, dite_eq_left hsI]
    rw [this]
    exact ContinuousMap.measurable_eval _
  set E : Rd d → ℝ≥0∞ := fun x => ∫⁻ ω', f ω' ∂CanonicalWienerSpace.P (T := T - s) x with hEdef
  have hE : Measurable E := measurable_lintegral_P hf
  have hEx : ∀ x, ∫⁻ c, f (Ξ (x, c)) ∂(Q.map Φ) = E x := by
    intro x
    have hm : Measurable fun c => f (Ξ (x, c)) :=
      hf.comp (hΞ.comp (measurable_const.prodMk measurable_id))
    have hmapeq : CanonicalWienerSpace.P (T := T - s) x = Q.map fun a => Ξ (x, Φ a) := by
      rw [P_eq_map_shift (T' := T - s) hW hQ hB hind s0 x]
      congr 1
    rw [lintegral_map' hm.aemeasurable hΦm]
    show _ = ∫⁻ ω', f ω' ∂CanonicalWienerSpace.P (T := T - s) x
    have hmeas : AEMeasurable (fun a => Ξ (x, Φ a)) Q :=
      (hΞ.comp (measurable_const.prodMk measurable_id)).comp_aemeasurable hΦm
    rw [hmapeq]
    exact (lintegral_map' hf.aemeasurable hmeas).symm
  have : IsProbabilityMeasure (Q.map Φ) := (Measure.isProbabilityMeasure_map_iff hΦm).2 hQ
  have : IsProbabilityMeasure (Q.map Ψ) := (Measure.isProbabilityMeasure_map_iff hΨm).2 hQ
  set G : (Fin d → C(Iic s0, ℝ)) × (Fin d → C(ℝ≥0, ℝ)) → ℝ≥0∞ :=
    fun q => (Λ ⁻¹' S).indicator 1 q.1 * f (Ξ (Pz q.1, q.2)) with hGdef
  have hG : Measurable G :=
    ((measurable_one.indicator (hΛ hS)).comp measurable_fst).mul
      (hf.comp (hΞ.comp ((hPz.comp measurable_fst).prodMk measurable_snd)))
  have hL : Measurable (((fun ω : CanonicalWienerSpace d T =>
      fun v : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ s} => ω v) ⁻¹' S).indicator
        (fun ω => f (shiftPath s hs ω))) := (hf.comp hshift).indicator hAm
  have hR : Measurable (((fun ω : CanonicalWienerSpace d T =>
      fun v : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ s} => ω v) ⁻¹' S).indicator
        (fun ω => E (CanonicalWienerSpace.B s ω))) := (hE.comp hBs).indicator hAm
  rw [← lintegral_indicator hAm, ← lintegral_indicator hAm, hP,
    lintegral_map' hL.aemeasurable hX, lintegral_map' hR.aemeasurable hX]
  calc ∫⁻ ω', ((fun ω : CanonicalWienerSpace d T =>
          fun v : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ s} => ω v) ⁻¹' S).indicator
          (fun ω => f (shiftPath s hs ω)) (X ω') ∂Q
      = ∫⁻ ω', G (Ψ ω', Φ ω') ∂Q := by
        refine lintegral_congr fun ω' => ?_
        simp only [hGdef, indicator, mem_preimage, Pi.one_apply]
        have hiff : X ω' ∈ (fun ω : CanonicalWienerSpace d T =>
            fun v : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ s} => ω v) ⁻¹' S ↔ Ψ ω' ∈ Λ ⁻¹' S :=
          Iff.rfl
        simp only [hiff, e3 ω', e2 ω']
        by_cases h : Ψ ω' ∈ Λ ⁻¹' S
        · rw [ite_eq_left h, one_mul]
          exact ite_eq_left h
        · rw [ite_eq_right h, zero_mul]
          exact ite_eq_right h
    _ = ∫⁻ q, G q ∂(Q.map fun ω' => (Ψ ω', Φ ω')) :=
        (lintegral_map' hG.aemeasurable (hΨm.prodMk hΦm)).symm
    _ = ∫⁻ p, ∫⁻ c, G (p, c) ∂(Q.map Φ) ∂(Q.map Ψ) := by
        rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hΨm hΦm).1 hI,
          lintegral_prod _ hG.aemeasurable]
    _ = ∫⁻ p, (Λ ⁻¹' S).indicator 1 p * E (Pz p) ∂(Q.map Ψ) := by
        refine lintegral_congr fun p => ?_
        simp only [hGdef]
        have hm : Measurable fun c => f (Ξ (Pz p, c)) :=
          hf.comp (hΞ.comp (measurable_const.prodMk measurable_id))
        rw [lintegral_const_mul _ hm, hEx]
    _ = ∫⁻ ω', (Λ ⁻¹' S).indicator 1 (Ψ ω') * E (Pz (Ψ ω')) ∂Q :=
        lintegral_map' (((measurable_one.indicator (hΛ hS))).mul
          (hE.comp hPz)).aemeasurable hΨm
    _ = _ := by
        refine lintegral_congr fun ω' => ?_
        simp only [indicator, mem_preimage, Pi.one_apply]
        have hiff : X ω' ∈ (fun ω : CanonicalWienerSpace d T =>
            fun v : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ s} => ω v) ⁻¹' S ↔ Ψ ω' ∈ Λ ⁻¹' S :=
          Iff.rfl
        simp only [hiff, e2 ω']
        by_cases h : Ψ ω' ∈ Λ ⁻¹' S
        · rw [ite_eq_left h, one_mul]
          exact (ite_eq_left h).symm
        · rw [ite_eq_right h, zero_mul]
          exact (ite_eq_right h).symm

/-! ### E: equilibrium potentials are dominated by `1`-excessive functions -/

/-- **Subgoal** (Thm 4.2.1 route, E1): hitting an open set is an event (rational times). -/
theorem measurableSet_hitEvent {U : Set (Rd d)} (hU : IsOpen U) :
    MeasurableSet (hitEvent d T U) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  have hset : hitEvent d T U = ⋃ s ∈ D, {ω : CanonicalWienerSpace d T | ω s ∈ U} := by
    ext ω
    simp only [hitEvent, mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨s, hs1, hs2⟩ := hDd.exists_mem_open (hU.preimage ω.continuous) ⟨t, ht⟩
      exact ⟨s, hs1, hs2⟩
    · rintro ⟨s, -, hs⟩
      exact ⟨s, hs⟩
  rw [hset]
  exact MeasurableSet.biUnion hDc fun s _ =>
    (continuous_eval_const s).measurable hU.measurableSet

/-- **Subgoal** (Thm 4.2.1 route, E2): the first hitting time of an open set is measurable. -/
theorem measurable_firstHit {U : Set (Rd d)} (hU : IsOpen U) :
    Measurable (firstHit (T := T) U) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  refine measurable_of_Iio fun a => ?_
  have hset : firstHit (T := T) U ⁻¹' Iio a =
      (⋃ s ∈ D, {ω : CanonicalWienerSpace d T | (s : ℝ) < a ∧ ω s ∈ U}) ∪
        ((hitEvent d T U)ᶜ ∩ {_ω | 0 < a}) := by
    ext ω
    rw [mem_preimage, mem_Iio, mem_union, mem_iUnion₂, mem_inter_iff, mem_compl_iff]
    simp only [mem_ofPred_eq, firstHit]
    by_cases hω : ω ∈ hitEvent d T U
    · obtain ⟨t0, ht0⟩ := hω
      have hne : {t : ℝ | ∃ h : t ∈ Icc (0:ℝ) T, ω ⟨t, h⟩ ∈ U}.Nonempty := ⟨t0, t0.2, ht0⟩
      have hbdd : BddBelow {t : ℝ | ∃ h : t ∈ Icc (0:ℝ) T, ω ⟨t, h⟩ ∈ U} :=
        ⟨0, fun t ⟨h, _⟩ => h.1⟩
      rw [csInf_lt_iff hbdd hne]
      constructor
      · rintro ⟨t, ⟨ht, htU⟩, hta⟩
        left
        have ho : IsOpen {s : Icc (0:ℝ) T | (s:ℝ) < a ∧ ω s ∈ U} :=
          (isOpen_lt continuous_subtype_val continuous_const).inter (hU.preimage ω.continuous)
        obtain ⟨s, hs1, hs2⟩ := hDd.exists_mem_open ho ⟨⟨t, ht⟩, hta, htU⟩
        exact ⟨s, hs1, hs2⟩
      · rintro (⟨s, -, hsa, hsU⟩ | ⟨hn, -⟩)
        · exact ⟨s, ⟨s.2, hsU⟩, hsa⟩
        · exact absurd ⟨t0, ht0⟩ hn
    · have hemp : {t : ℝ | ∃ h : t ∈ Icc (0:ℝ) T, ω ⟨t, h⟩ ∈ U} = ∅ := by
        ext t
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h, ht⟩
        exact hω ⟨⟨t, h⟩, ht⟩
      rw [hemp, Real.sInf_empty]
      constructor
      · intro ha
        exact Or.inr ⟨hω, ha⟩
      · rintro (⟨s, -, hsa, hsU⟩ | ⟨-, ha⟩)
        · exact absurd ⟨s, hsU⟩ hω
        · exact ha
  rw [hset]
  refine (MeasurableSet.biUnion hDc fun s _ => ?_).union ((measurableSet_hitEvent hU).compl.inter
      ?_)
  · exact (MeasurableSet.const _).inter ((continuous_eval_const s).measurable hU.measurableSet)
  · exact MeasurableSet.const _

/-- **Subgoal** (Thm 4.2.1 route, E3): on the hitting event, `σ_U ∈ [0, T]`. -/
theorem firstHit_mem_Icc {S : Set (Rd d)} {ω : CanonicalWienerSpace d T}
    (hω : ω ∈ hitEvent d T S) : firstHit S ω ∈ Icc 0 T := by
  obtain ⟨t0, ht0⟩ := hω
  have hne : {t : ℝ | ∃ h : t ∈ Icc (0:ℝ) T, ω ⟨t, h⟩ ∈ S}.Nonempty := ⟨t0, t0.2, ht0⟩
  have hbdd : BddBelow {t : ℝ | ∃ h : t ∈ Icc (0:ℝ) T, ω ⟨t, h⟩ ∈ S} :=
    ⟨0, fun t ⟨h, _⟩ => h.1⟩
  exact ⟨le_csInf hne fun t ⟨h, _⟩ => h.1, (csInf_le hbdd ⟨t0.2, ht0⟩).trans t0.2.2⟩

/-- **Subgoal** (Thm 4.2.1 route, E4): `ℙ_y(σ_U ≤ T) ≤ e^T e_U(y)`. -/
theorem hitProb_le_eqPotT {U : Set (Rd d)} (hU : IsOpen U) (y : Rd d) :
    CanonicalWienerSpace.P (T := T) y (hitEvent d T U) ≤
      ENNReal.ofReal (Real.exp T) * eqPotT T U y := by
  have hm : Measurable fun ω : CanonicalWienerSpace d T =>
      ENNReal.ofReal (Real.exp (-firstHit U ω)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_firstHit hU).neg)
  have hle : ENNReal.ofReal (Real.exp (-T)) * CanonicalWienerSpace.P (T := T) y (hitEvent d T U) ≤
      eqPotT T U y := by
    unfold eqPotT
    rw [← setLIntegral_const]
    refine setLIntegral_mono hm fun ω hω => ENNReal.ofReal_le_ofReal ?_
    exact Real.exp_le_exp.2 (neg_le_neg (firstHit_mem_Icc hω).2)
  calc CanonicalWienerSpace.P (T := T) y (hitEvent d T U)
      = ENNReal.ofReal (Real.exp T) * (ENNReal.ofReal (Real.exp (-T)) *
          CanonicalWienerSpace.P (T := T) y (hitEvent d T U)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by gcongr

/-- **Subgoal** (Thm 4.2.1 route, E5): the equilibrium potential of an open set is
measurable in the starting point. -/
theorem measurable_eqPotT {U : Set (Rd d)} (hU : IsOpen U) : Measurable (eqPotT (d := d) T U) := by
  have hf : Measurable ((hitEvent d T U).indicator
      fun ω => ENNReal.ofReal (Real.exp (-firstHit U ω))) :=
    (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_firstHit hU).neg)).indicator (measurableSet_hitEvent hU)
  have := measurable_lintegral_P hf
  convert this using 1
  funext y
  rw [eqPotT, lintegral_indicator (measurableSet_hitEvent hU)]

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, E6): for `1`-excessive `v`, `e^{-t} v(B_t)` is a
`ℙ_y`-supermartingale for the natural filtration (Markov property). -/
theorem supermartingale_of_isOneExcessive {v : Rd d → ℝ≥0∞} (hv : IsOneExcessive v)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) {A : Set (CanonicalWienerSpace d T)}
    (hA : MeasurableSet[IsItoIntegral.naturalSigma d T s] A) (y : Rd d) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-t)) * v (CanonicalWienerSpace.B t ω)
        ∂CanonicalWienerSpace.P (T := T) y ≤
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-s)) * v (CanonicalWienerSpace.B s ω)
        ∂CanonicalWienerSpace.P (T := T) y := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hsT : s ≤ T := hst.trans htT
  have hvm : Measurable v := hv.1.measurable
  have h1 : t - s ∈ Icc 0 (T - s) := ⟨by linarith, by linarith⟩
  have h2 : t ∈ Icc 0 T := ⟨by linarith, htT⟩
  -- Step 1: `B_{t-s}` of the path shifted by `s` is `B_t`.
  have hBm : Measurable (CanonicalWienerSpace.B (d := d) (T := T - s) (t - s)) := by
    unfold CanonicalWienerSpace.B
    simp only [h1, dite_true]
    exact ContinuousMap.measurable_eval _
  have hshift : ∀ ω : CanonicalWienerSpace d T,
      CanonicalWienerSpace.B (t - s) (shiftPath s hs ω) = CanonicalWienerSpace.B t ω := by
    intro ω
    simp only [CanonicalWienerSpace.B, h1, h2, dite_true, shiftPath, ContinuousMap.coe_mk]
    congr 1
    ext
    simp
  -- Step 2: Markov property at time `s` with `f(ω') = e^{-t} v(B_{t-s}(ω'))`.
  set f : CanonicalWienerSpace d (T - s) → ℝ≥0∞ :=
    fun ω' => ENNReal.ofReal (Real.exp (-t)) * v (CanonicalWienerSpace.B (t - s) ω') with hfdef
  have hf : Measurable f := measurable_const.mul (hvm.comp hBm)
  have hL : ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-t)) * v (CanonicalWienerSpace.B t ω)
        ∂CanonicalWienerSpace.P (T := T) y =
      ∫⁻ ω in A, f (shiftPath s hs ω) ∂CanonicalWienerSpace.P (T := T) y := by
    simp only [hfdef, hshift]
  rw [hL, markov_property hs hsT hA hf y]
  -- Step 3: the inner integral is `e^{-t} P_{t-s} v(B_s) ≤ e^{-s} v(B_s)` (excessivity).
  refine lintegral_mono fun ω => ?_
  set x := CanonicalWienerSpace.B s ω
  simp only [hfdef]
  rw [lintegral_const_mul _ (f := fun ω' => v (CanonicalWienerSpace.B (t - s) ω'))
      (hvm.comp hBm),
    lintegral_B_eq_heatSemigroup (T := T - s) (sub_pos.2 hlt) h1.2 hvm x]
  have he : Real.exp (-t) = Real.exp (-s) * Real.exp (-(t - s)) := by
    rw [← Real.exp_add]; ring_nf
  rw [he, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  gcongr
  exact hv.2 (t - s) (sub_pos.2 hlt) x

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, E7): optional stopping at a stopping time for the
supermartingale
`e^{-t} v(B_t)` at the dyadic first-entrance time (a stopping time with finitely many values). -/
theorem optional_stopping_dyadicHit (hT : 0 ≤ T) {v : Rd d → ℝ≥0∞} (hv : IsOneExcessive v)
    (n : ℕ) (U : Set (Rd d)) (hU : IsOpen U) (y : Rd d) :
    ∫⁻ ω in dyadicHitEvent d T n U, ENNReal.ofReal (Real.exp (-dyadicHit n U ω)) *
        v (CanonicalWienerSpace.B (dyadicHit n U ω) ω) ∂CanonicalWienerSpace.P
            (T := T) y ≤ v y := by
  set N : ℕ := 2 ^ n with hN
  set tk : ℕ → ℝ := fun k => (k : ℝ) * T / 2 ^ n with htk
  set P := CanonicalWienerSpace.P (T := T) y
  have hPprob := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) y
  have htk_mono : ∀ {j k : ℕ}, j ≤ k → tk j ≤ tk k := fun hjk =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hjk) hT)
      (by positivity)
  have htk_mem : ∀ {k : ℕ}, k ≤ N → tk k ∈ Icc 0 T := by
    intro k hk
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity), mul_comm T]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hT
  -- Step 1: measurability of `B_r` (ambient, and for the natural filtration at `u ≥ r`).
  have hBm : ∀ r, Measurable (CanonicalWienerSpace.B (d := d) (T := T) r) := by
    intro r
    by_cases hr : r ∈ Icc 0 T
    · unfold CanonicalWienerSpace.B
      simp only [hr, dite_true]
      exact ContinuousMap.measurable_eval _
    · unfold CanonicalWienerSpace.B
      simp only [hr, dite_false]
      exact measurable_const
  have hBnat : ∀ {r u : ℝ} (hr : r ∈ Icc 0 T), r ≤ u →
      Measurable[IsItoIntegral.naturalSigma d T u]
        (CanonicalWienerSpace.B (d := d) (T := T) r) := by
    intro r u hr hru
    have : CanonicalWienerSpace.B (d := d) (T := T) r =
        (fun f : ({w : Icc (0 : ℝ) T // (w : ℝ) ≤ u} → Rd d) => f ⟨⟨r, hr⟩, hru⟩) ∘
          (fun ω w => ω w) := by
      funext ω
      simp [CanonicalWienerSpace.B, hr]
    rw [this]
    exact (measurable_pi_apply _).comp (comap_measurable _)
  -- Step 2: `H j` = "some grid point `t_k`, `k < j`, lies in `U`".
  set H : ℕ → Set (CanonicalWienerSpace d T) := fun j =>
    {ω | ∃ k < j, k ≤ N ∧ CanonicalWienerSpace.B (tk k) ω ∈ U} with hHdef
  have hHU : ∀ j, H j = ⋃ k, ⋃ (_ : k < j), ⋃ (_ : k ≤ N),
      CanonicalWienerSpace.B (d := d) (T := T) (tk k) ⁻¹' U := by
    intro j; ext ω
    simp only [hHdef, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, exists_prop]
  have hHm : ∀ j, MeasurableSet (H j) := fun j => by
    rw [hHU]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => hBm _ hU.measurableSet
  have hHnat : ∀ j, j ≤ N → MeasurableSet[IsItoIntegral.naturalSigma d T (tk j)] (H (j + 1))ᶜ := by
    intro j hj
    refine MeasurableSet.compl ?_
    rw [hHU]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
      MeasurableSet.iUnion fun hkN =>
        hBnat (htk_mem hkN) (htk_mono (Nat.lt_succ_iff.1 hk)) hU.measurableSet
  have hHmono : ∀ j, H j ⊆ H (j + 1) := fun j ω ⟨k, hk, hkN, hkU⟩ =>
    ⟨k, Nat.lt_succ_of_lt hk, hkN, hkU⟩
  -- Step 3: on `H (j+1) \ H j` the dyadic first-entrance time is `t_j`.
  have hτ : ∀ j, ∀ ω ∈ H (j + 1) \ H j, dyadicHit n U ω = tk j := by
    rintro j ω ⟨⟨k, hk, hkN, hkU⟩, hnot⟩
    have hkj : k = j := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · exact absurd ⟨k, h, hkN, hkU⟩ hnot
      · exact h
    subst hkj
    refine IsLeast.csInf_eq ⟨⟨k, ⟨hkN, hkU⟩, rfl⟩, ?_⟩
    rintro _ ⟨m, ⟨hmN, hmU⟩, rfl⟩
    refine htk_mono (not_lt.1 fun hmk => hnot ⟨m, hmk, hmN, hmU⟩)
  -- Step 4: the interpolating quantities `G j = ∫_{H j} X_τ + ∫_{(H j)ᶜ} X_{t_j}`.
  set Xτ : CanonicalWienerSpace d T → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (Real.exp (-dyadicHit n U ω)) * v (CanonicalWienerSpace.B (dyadicHit n U ω) ω)
    with hXτ
  set X : ℕ → CanonicalWienerSpace d T → ℝ≥0∞ := fun j ω =>
    ENNReal.ofReal (Real.exp (-tk j)) * v (CanonicalWienerSpace.B (tk j) ω) with hX
  set G : ℕ → ℝ≥0∞ := fun j => (∫⁻ ω in H j, Xτ ω ∂P) + ∫⁻ ω in (H j)ᶜ, X j ω ∂P with hG
  have hK : ∀ j, (∫⁻ ω in H (j + 1), Xτ ω ∂P) + ∫⁻ ω in (H (j + 1))ᶜ, X j ω ∂P = G j := by
    intro j
    have hDm : MeasurableSet (H (j + 1) \ H j) := (hHm _).diff (hHm _)
    have e1 : H (j + 1) = H j ∪ (H (j + 1) \ H j) := (Set.union_sdiff_cancel (hHmono j)).symm
    have e2 : (H j)ᶜ = (H (j + 1) \ H j) ∪ (H (j + 1))ᶜ := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]
      constructor
      · intro h; by_cases h' : ω ∈ H (j + 1)
        · exact Or.inl ⟨h', h⟩
        · exact Or.inr h'
      · rintro (⟨_, h⟩ | h)
        · exact h
        · exact fun h' => h (hHmono j h')
    have e3 : ∫⁻ ω in H (j + 1) \ H j, Xτ ω ∂P = ∫⁻ ω in H (j + 1) \ H j, X j ω ∂P :=
      setLIntegral_congr_fun hDm fun ω hω => by simp only [hXτ, hX, hτ j ω hω]
    rw [hG]
    simp only
    rw [e1, lintegral_union hDm Set.disjoint_sdiff_right, e2,
      lintegral_union (hHm _).compl (Disjoint.mono_left Set.sdiff_subset disjoint_compl_right), e3,
      ← e1]
    ring
  -- Step 5: supermartingale step `G (j+1) ≤ G j` for `j + 1 ≤ N`.
  have hS : ∀ j, j + 1 ≤ N → G (j + 1) ≤ G j := by
    intro j hj
    rw [← hK j]
    simp only [hG]
    gcongr 1
    exact supermartingale_of_isOneExcessive hv (htk_mem (Nat.le_of_succ_le hj)).1
      (htk_mono (Nat.le_succ j)) (htk_mem hj).2 (hHnat j (Nat.le_of_succ_le hj)) y
  have hGN : ∀ j, j ≤ N → G j ≤ G 0 := by
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (hS j hj).trans (ih (Nat.le_of_succ_le hj))
  -- Step 6: `G 0 = ∫ v(B_0) dℙ_y = v(y)`.
  have hG0 : G 0 = v y := by
    have hH0 : H 0 = ∅ := by ext ω; simp [hHdef]
    simp only [hG, hH0, Measure.restrict_empty, lintegral_zero_measure, zero_add, Set.compl_empty,
      Measure.restrict_univ, hX, htk, Nat.cast_zero, zero_mul, zero_div, neg_zero, Real.exp_zero,
      ENNReal.ofReal_one, one_mul]
    rw [lintegral_congr_ae ((ae_B_zero hT y).mono fun ω hω => by rw [hω]), lintegral_const,
      measure_univ, mul_one]
  -- Step 7: assemble.
  have hE : dyadicHitEvent d T n U = H (N + 1) := by
    ext ω
    simp only [dyadicHitEvent, hHdef, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk, hkU⟩; exact ⟨k, Nat.lt_succ_of_le hk, hk, hkU⟩
    · rintro ⟨k, _, hk, hkU⟩; exact ⟨k, hk, hkU⟩
  calc ∫⁻ ω in dyadicHitEvent d T n U, Xτ ω ∂P
      ≤ (∫⁻ ω in H (N + 1), Xτ ω ∂P) + ∫⁻ ω in (H (N + 1))ᶜ, X N ω ∂P := by
        rw [hE]; exact le_self_add
    _ = G N := hK N
    _ ≤ G 0 := hGN N le_rfl
    _ = v y := hG0

/-- **Subgoal** (Thm 4.2.1 route, E8): on the hitting event of an open set the dyadic
first-entrance times eventually exist and converge to `σ_U`. -/
theorem tendsto_dyadicHit (hT : 0 ≤ T) {U : Set (Rd d)} (hU : IsOpen U)
    {ω : CanonicalWienerSpace d T} (hω : ω ∈ hitEvent d T U) :
    (∀ᶠ n in atTop, ω ∈ dyadicHitEvent d T n U) ∧
      Tendsto (fun n => dyadicHit n U ω) atTop (𝓝 (firstHit U ω)) := by
  set H := {t : ℝ | ∃ h : t ∈ Icc (0 : ℝ) T, ω ⟨t, h⟩ ∈ U} with hH
  have hHne : H.Nonempty := by obtain ⟨t0, ht0⟩ := hω; exact ⟨t0, t0.2, ht0⟩
  have hHbdd : BddBelow H := ⟨0, fun t ⟨h, _⟩ => h.1⟩
  have hσ : firstHit U ω = sInf H := rfl
  -- dyadic times in `U`
  have hdy : ∀ (n k : ℕ), k ≤ 2 ^ n → CanonicalWienerSpace.B ((k : ℝ) * T / 2 ^ n) ω ∈ U →
      (k : ℝ) * T / 2 ^ n ∈ H := by
    intro n k hk hkU
    have hmem : (k : ℝ) * T / 2 ^ n ∈ Icc (0 : ℝ) T := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hk
      nlinarith
    refine ⟨hmem, ?_⟩
    simpa [CanonicalWienerSpace.B, hmem] using hkU
  -- key claim
  have hclaim : ∀ ε > 0, ∀ᶠ n in atTop, ∃ k : ℕ, k ≤ 2 ^ n ∧
      CanonicalWienerSpace.B ((k : ℝ) * T / 2 ^ n) ω ∈ U ∧ (k : ℝ) * T / 2 ^ n < sInf H + ε := by
    intro ε hε
    obtain ⟨t, ⟨htI, htU⟩, htlt⟩ := exists_lt_of_csInf_lt hHne (lt_add_of_pos_right (sInf H) hε)
    have hcont : Continuous fun r : ℝ => ω (projIcc 0 T hT r) := ω.continuous.comp
        continuous_projIcc
    have hopen : IsOpen ((fun r : ℝ => ω (projIcc 0 T hT r)) ⁻¹' U) := hU.preimage hcont
    have htmem : t ∈ (fun r : ℝ => ω (projIcc 0 T hT r)) ⁻¹' U := by
      simp only [mem_preimage, projIcc_of_mem hT htI]; exact htU
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen t htmem
    have hsmall : Tendsto (fun n : ℕ => T * (1 / 2) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul T
    filter_upwards [hsmall.eventually (gt_mem_nhds hδ)] with n hn
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have hTn : T / 2 ^ n < δ := by
      rw [one_div, inv_pow, ← div_eq_mul_inv] at hn; exact hn
    rcases hT.eq_or_lt with h0 | hTpos
    · subst h0
      have ht0 : t = 0 := le_antisymm htI.2 htI.1
      refine ⟨0, by simp, ?_, ?_⟩
      · have h00 : (0 : ℝ) ∈ Icc (0:ℝ) 0 := ⟨le_rfl, le_rfl⟩
        subst ht0
        simpa [CanonicalWienerSpace.B, h00] using htU
      · simpa [ht0] using htlt
    · set k := ⌊t * 2 ^ n / T⌋₊ with hk
      have hx0 : 0 ≤ t * 2 ^ n / T := by have := htI.1; positivity
      have hkle : (k : ℝ) ≤ t * 2 ^ n / T := Nat.floor_le hx0
      have hklt : t * 2 ^ n / T < k + 1 := Nat.lt_floor_add_one _
      have hr_le : (k : ℝ) * T / 2 ^ n ≤ t := by
        rw [div_le_iff₀ h2]; rw [le_div_iff₀ hTpos] at hkle; linarith
      have hr_gt : t - T / 2 ^ n < (k : ℝ) * T / 2 ^ n := by
        rw [div_lt_iff₀ hTpos] at hklt
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2]; nlinarith
      have hk2 : k ≤ 2 ^ n := by
        refine Nat.floor_le_of_le ?_
        rw [div_le_iff₀ hTpos]
        push_cast
        have := htI.2; nlinarith
      have hr0 : (0 : ℝ) ≤ (k : ℝ) * T / 2 ^ n := by positivity
      have hrI : (k : ℝ) * T / 2 ^ n ∈ Icc (0 : ℝ) T := ⟨hr0, hr_le.trans htI.2⟩
      have hdist : dist ((k : ℝ) * T / 2 ^ n) t < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith
      have := hball hdist
      simp only [mem_preimage, projIcc_of_mem hT hrI] at this
      exact ⟨k, hk2, by simpa [CanonicalWienerSpace.B, hrI] using this, hr_le.trans_lt htlt⟩
  have hev : ∀ᶠ n in atTop, ω ∈ dyadicHitEvent d T n U := by
    filter_upwards [hclaim 1 one_pos] with n ⟨k, hk, hkU, _⟩
    exact ⟨k, hk, hkU⟩
  -- lower bound
  have hlow : ∀ n, ω ∈ dyadicHitEvent d T n U → sInf H ≤ dyadicHit n U ω := by
    rintro n ⟨k, hk, hkU⟩
    exact le_csInf ⟨_, k, ⟨hk, hkU⟩, rfl⟩ fun r ⟨j, ⟨hj, hjU⟩,
        hjr⟩ => hjr ▸ csInf_le hHbdd (hdy n j hj hjU)
  refine ⟨hev, ?_⟩
  rw [hσ]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [hev] with n hn using ha.trans_le (hlow n hn)
  · filter_upwards [hclaim (a - sInf H) (sub_pos.2 ha)] with n ⟨k, hk, hkU, hlt⟩
    set A := {k : ℕ | k ≤ 2 ^ n ∧ CanonicalWienerSpace.B ((k : ℝ) * T / 2 ^ n) ω ∈ U}
    have hfin : ((fun k : ℕ => (k : ℝ) * T / 2 ^ n) '' A).Finite :=
      ((Set.finite_Iic (2 ^ n)).subset fun k (hk : k ∈ A) => hk.1).image _
    calc dyadicHit n U ω ≤ (k : ℝ) * T / 2 ^ n := csInf_le hfin.bddBelow ⟨k, ⟨hk, hkU⟩, rfl⟩
      _ < a := by linarith

/-- **Subgoal** (Thm 4.2.1 route, E9): at the dyadic first-entrance time the path is in `U`,
so `v(B) ≥ 1` there. -/
theorem one_le_v_dyadicHit {v : Rd d → ℝ≥0∞} {U : Set (Rd d)} (hvU : ∀ x ∈ U, 1 ≤ v x)
    {n : ℕ} {ω : CanonicalWienerSpace d T} (hω : ω ∈ dyadicHitEvent d T n U) :
    1 ≤ v (CanonicalWienerSpace.B (dyadicHit n U ω) ω) := by
  obtain ⟨k, hk, hkU⟩ := hω
  set A := {k : ℕ | k ≤ 2 ^ n ∧ CanonicalWienerSpace.B ((k : ℝ) * T / 2 ^ n) ω ∈ U}
  have hne : ((fun k : ℕ => (k : ℝ) * T / 2 ^ n) '' A).Nonempty := ⟨_, k, ⟨hk, hkU⟩, rfl⟩
  have hfin : ((fun k : ℕ => (k : ℝ) * T / 2 ^ n) '' A).Finite :=
    ((Set.finite_Iic (2 ^ n)).subset fun k (hk : k ∈ A) => hk.1).image _
  obtain ⟨j, hj, hjeq⟩ := hne.csInf_mem hfin
  unfold dyadicHit
  rw [← hjeq]
  exact hvU _ hj.2

/-- **Subgoal** (Thm 4.2.1 route, E10a; the stopped value as a finite sum): for `T ≥ 0`, any
function of `(τ_n, B(τ_n))` on the event `{τ_n ≤ T}` is the sum over grid indices `k ≤ 2^n` of
its value at `t_k = k T / 2^n` on `{B(t_k) ∈ U, B(t_m) ∉ U for m < k}`. Sketch: if some grid
point is in `U`, the least such index `k₀` gives `τ_n = t_{k₀}` and only the `k₀` term survives;
otherwise both sides vanish. (Used for measurability in E10.) -/
theorem dyadicStopped_eq_sum (hT : 0 ≤ T) (n : ℕ) (U : Set (Rd d)) (φ : ℝ → Rd d → ℝ≥0∞)
    (ω : CanonicalWienerSpace d T) :
    (dyadicHitEvent d T n U).indicator
        (fun ω => φ (dyadicHit n U ω) (CanonicalWienerSpace.B (dyadicHit n U ω) ω)) ω =
      ∑ k ∈ Finset.range (2 ^ n + 1),
        {ω : CanonicalWienerSpace d T | CanonicalWienerSpace.B ((k : ℝ) * T / 2 ^ n) ω ∈ U ∧
          ∀ m < k, CanonicalWienerSpace.B ((m : ℝ) * T / 2 ^ n) ω ∉ U}.indicator
          (fun ω =>
            φ ((k : ℝ) * T / 2 ^ n) (CanonicalWienerSpace.B ((k : ℝ) * T / 2 ^ n) ω)) ω := by
  classical
  set tk : ℕ → ℝ := fun k => (k : ℝ) * T / 2 ^ n with htk
  have htk_mono : ∀ {j k : ℕ}, j ≤ k → tk j ≤ tk k := fun hjk =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hjk) hT)
      (by positivity)
  by_cases hE : ∃ k, k ≤ 2 ^ n ∧ CanonicalWienerSpace.B (tk k) ω ∈ U
  · -- Step 1: the first grid index `k₀` with `B(t_{k₀}) ∈ U`; then `τ_n = t_{k₀}`.
    set k0 := Nat.find hE with hk0
    have hk0s : k0 ≤ 2 ^ n ∧ CanonicalWienerSpace.B (tk k0) ω ∈ U := Nat.find_spec hE
    have hk0m : ∀ m < k0, CanonicalWienerSpace.B (tk m) ω ∉ U := fun m hm hmU =>
      Nat.find_min hE hm ⟨hm.le.trans hk0s.1, hmU⟩
    have hτ : dyadicHit n U ω = tk k0 := by
      unfold dyadicHit
      refine IsLeast.csInf_eq ⟨⟨k0, hk0s, rfl⟩, ?_⟩
      rintro _ ⟨m, hm, rfl⟩
      exact htk_mono (Nat.find_min' hE hm)
    have hωE : ω ∈ dyadicHitEvent d T n U := ⟨k0, hk0s⟩
    -- Step 2: only the `k₀` term of the sum survives.
    rw [Set.indicator_of_mem hωE, Finset.sum_eq_single k0]
    · rw [Set.indicator_of_mem (show ω ∈ {ω : CanonicalWienerSpace d T |
        CanonicalWienerSpace.B (tk k0) ω ∈ U ∧ ∀ m < k0, CanonicalWienerSpace.B (tk m) ω ∉ U}
          from ⟨hk0s.2, hk0m⟩), hτ]
    · intro k _ hne
      apply Set.indicator_of_notMem
      rintro ⟨hkU, hkm⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact hk0m k h hkU
      · exact hkm k0 h hk0s.2
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk0s.1)) h
  · -- Step 3: no grid point in `U`: both sides vanish.
    rw [Set.indicator_of_notMem (fun h => hE h)]
    symm
    refine Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem ?_ _
    rintro ⟨hkU, _⟩
    exact hE ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), hkU⟩

/-- **Subgoal** (Thm 4.2.1 route, E10; minimality of the equilibrium potential): every
`1`-excessive `v ≥ 1` on the open set `U` dominates `e_U` (E7, E8, E9 and Fatou). -/
theorem eqPotT_le_of_isOneExcessive (hT : 0 ≤ T) {U : Set (Rd d)} (hU : IsOpen U)
    {v : Rd d → ℝ≥0∞} (hv : IsOneExcessive v) (hvU : ∀ x ∈ U, 1 ≤ v x) (y : Rd d) :
    eqPotT T U y ≤ v y := by
  have hvm : Measurable v := hv.1.measurable
  have hBm : ∀ r, Measurable (CanonicalWienerSpace.B (d := d) (T := T) r) := by
    intro r
    by_cases hr : r ∈ Icc 0 T
    · unfold CanonicalWienerSpace.B
      simp only [hr, dite_true]
      exact ContinuousMap.measurable_eval _
    · unfold CanonicalWienerSpace.B
      simp only [hr, dite_false]
      exact measurable_const
  set F : ℕ → CanonicalWienerSpace d T → ℝ≥0∞ := fun n => (dyadicHitEvent d T n U).indicator
    (fun ω => ENNReal.ofReal (Real.exp (-dyadicHit n U ω)) *
      v (CanonicalWienerSpace.B (dyadicHit n U ω) ω)) with hF
  -- Step 1: the stopped integrands are measurable (E10a: finite sum over grid points).
  have hFm : ∀ n, Measurable (F n) := by
    intro n
    have he : F n = fun ω => _ :=
      funext (dyadicStopped_eq_sum hT n U (fun t x => ENNReal.ofReal (Real.exp (-t)) * v x))
    rw [he]
    refine Finset.measurable_sum _ fun k _ =>
      (measurable_const.mul (hvm.comp (hBm _))).indicator ?_
    have hs : {ω : CanonicalWienerSpace d T | CanonicalWienerSpace.B ((k : ℝ) * T / 2 ^ n) ω ∈ U ∧
        ∀ m < k, CanonicalWienerSpace.B ((m : ℝ) * T / 2 ^ n) ω ∉ U} =
        CanonicalWienerSpace.B ((k : ℝ) * T / 2 ^ n) ⁻¹' U ∩
          ⋂ m : ℕ, ⋂ (_ : m < k), (CanonicalWienerSpace.B ((m : ℝ) * T / 2 ^ n) ⁻¹' U)ᶜ := by
      ext ω; simp
    rw [hs]
    exact (hBm _ hU.measurableSet).inter (MeasurableSet.iInter fun m =>
      MeasurableSet.iInter fun _ => (hBm _ hU.measurableSet).compl)
  have hEm : ∀ n, MeasurableSet (dyadicHitEvent d T n U) := by
    intro n
    have he : dyadicHitEvent d T n U = ⋃ k : ℕ, ⋃ (_ : k ≤ 2 ^ n),
        CanonicalWienerSpace.B ((k : ℝ) * T / 2 ^ n) ⁻¹' U := by
      ext ω; simp [dyadicHitEvent]
    rw [he]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hBm _ hU.measurableSet
  -- Step 2: optional stopping (E7) bounds each `∫ F n` by `v(y)`.
  have hFle : ∀ n, ∫⁻ ω, F n ω ∂CanonicalWienerSpace.P (T := T) y ≤ v y := fun n => by
    rw [hF, lintegral_indicator (hEm n)]
    exact optional_stopping_dyadicHit hT hv n U hU y
  -- Step 3: pointwise `1_{σ_U ≤ T} e^{-σ_U} ≤ liminf F n` (E8, E9).
  have hpt : ∀ ω, (hitEvent d T U).indicator (fun ω => ENNReal.ofReal (Real.exp (-firstHit U ω)))
      ω ≤ liminf (fun n => F n ω) atTop := by
    intro ω
    by_cases hω : ω ∈ hitEvent d T U
    · rw [Set.indicator_of_mem hω]
      obtain ⟨hev, hlim⟩ := tendsto_dyadicHit hT hU hω
      have ht : Tendsto (fun n => ENNReal.ofReal (Real.exp (-dyadicHit n U ω))) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (-firstHit U ω)))) :=
        ((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).tendsto
          _).comp hlim
      rw [← ht.liminf_eq]
      refine liminf_le_liminf (hev.mono fun n hn => ?_)
      simp only [hF, Set.indicator_of_mem hn]
      exact le_mul_of_one_le_right' (one_le_v_dyadicHit hvU hn)
    · rw [Set.indicator_of_notMem hω]
      exact bot_le
  -- Step 4: Fatou.
  calc eqPotT T U y
      = ∫⁻ ω, (hitEvent d T U).indicator (fun ω => ENNReal.ofReal (Real.exp (-firstHit U ω))) ω
          ∂CanonicalWienerSpace.P (T := T) y := by
        rw [eqPotT, lintegral_indicator (measurableSet_hitEvent hU)]
    _ ≤ ∫⁻ ω, liminf (fun n => F n ω) atTop ∂CanonicalWienerSpace.P (T := T) y :=
        lintegral_mono hpt
    _ ≤ liminf (fun n => ∫⁻ ω, F n ω ∂CanonicalWienerSpace.P (T := T) y) atTop :=
        lintegral_liminf_le hFm
    _ ≤ v y := liminf_le_of_frequently_le' (Frequently.of_forall hFle)

/-! ### O: the obstacle problem gives a `1`-excessive majorant of small `L²` norm -/

/-- **Subgoal** (O1.1; weak gradients are a.e. classes): if `G` is a weak gradient of `u`, `u' = u`
a.e. and `G' = G` a.e., then `G'` is a weak gradient of `u'`. Sketch: the defining integrals and
local integrability only see a.e. classes. -/
theorem isWeakGradient_congr_ae {u u' : Rd d → ℝ} {G G' : Rd d → Rd d} (hG : IsWeakGradient u G)
    (hu : u' =ᵐ[volume] u) (hGe : G' =ᵐ[volume] G) : IsWeakGradient u' G' := by
  intro i
  have h := theorem_2_6.isWeakDerivative_congr_ae_left (hG i) hu
  obtain ⟨hf, hg, hi⟩ := h
  have hge : (fun x => Rd.coord i (G' x)) =ᵐ[volume] fun x => Rd.coord i (G x) :=
    hGe.mono fun x hx => by simp only [hx]
  refine ⟨hf, hg.congr hge.symm, fun φ hφ hφc => ?_⟩
  rw [hi φ hφ hφc]
  congr 1
  exact integral_congr_ae (hge.mono fun x hx => by simp only [hx])

/-- **Subgoal** (O1.2; linearity): weak gradients add. Sketch: coordinatewise, via
`theorem_2_6.isWeakDerivative_add`, since `⟪G + H, e_i⟫ = ⟪G, e_i⟫ + ⟪H, e_i⟫`. -/
theorem isWeakGradient_add {u v : Rd d → ℝ} {G H : Rd d → Rd d} (hG : IsWeakGradient u G)
    (hH : IsWeakGradient v H) : IsWeakGradient (fun x => u x + v x) (fun x => G x + H x) := by
  intro i
  have h := theorem_2_6.isWeakDerivative_add (hG i) (hH i)
  have e : (fun x => Rd.coord i (G x + H x)) =
      (fun x => Rd.coord i (G x)) + fun x => Rd.coord i (H x) := by
    funext x; simp [Rd.coord, inner_add_left]
  rw [e]
  exact h

/-- **Subgoal** (O1.3; closedness of the graph of `∇` in `L² × L²`): if `u_n → w` and
`G_n → W` in `L²` with `G_n` a weak gradient of `u_n`, then `W` is a weak gradient of `w`.
Sketch: coordinates are `1`-Lipschitz, so `⟪G_n, e_i⟫ → ⟪W, e_i⟫` in `L²`; then pass to the limit
in the integration-by-parts identity (`theorem_2_6.isWeakDerivative_of_tendsto`). -/
theorem isWeakGradient_of_tendsto {u : ℕ → Rd d → ℝ} {G : ℕ → Rd d → Rd d} {w : Rd d → ℝ}
    {W : Rd d → Rd d}
    (hG : ∀ n, IsWeakGradient (u n) (G n)) (hw : MemLp w 2 volume) (hW : MemLp W 2 volume)
    (hu : Tendsto (fun n => eLpNorm (u n - w) 2 volume) atTop (𝓝 0))
    (hGl : Tendsto (fun n => eLpNorm (G n - W) 2 volume) atTop (𝓝 0)) :
    IsWeakGradient w W := by
  have hp2 : ENNReal.ofReal 2 = 2 := by norm_num
  intro i
  -- Step 1: coordinates are `1`-Lipschitz, so `G^i_n → W^i` in `L²`.
  have hc : ∀ v : Rd d, ‖Rd.coord i v‖ ≤ ‖v‖ := fun v => by
    unfold Rd.coord
    calc ‖⟪v, Rd.basisVec i⟫‖ ≤ ‖v‖ * ‖Rd.basisVec i‖ := norm_inner_le_norm _ _
      _ = ‖v‖ := by simp [Rd.basisVec]
  have hWi : MemLp (fun x => Rd.coord i (W x)) 2 volume := hW.inner_const _
  have hGi : Tendsto (fun n => eLpNorm ((fun x => Rd.coord i (G n x)) -
      fun x => Rd.coord i (W x)) 2 volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGl
      (fun n => bot_le) fun n => eLpNorm_mono
        ((hG n i).2.1.aestronglyMeasurable.sub hWi.aestronglyMeasurable) fun x => ?_
    simp only [Pi.sub_apply]
    rw [show Rd.coord i (G n x) - Rd.coord i (W x) = Rd.coord i (G n x - W x) by
      simp [Rd.coord, inner_sub_left]]
    exact hc _
  -- Step 2: weak derivatives pass to `L²` limits (T4.3).
  exact theorem_2_6.isWeakDerivative_of_tendsto one_le_two (fun n => hG n i)
    (by rw [hp2]; exact hw) (by rw [hp2]; exact hWi) (by rw [hp2]; exact hu)
    (by rw [hp2]; exact hGi)

/-- **Subgoal** (O1.4; closedness of the obstacle constraint): if `f_n → g` in `L²` and
`f_n ≥ 1` a.e. on `U`, then `g ≥ 1` a.e. on `U`. Sketch: `L²` convergence gives convergence in
measure, hence an a.e. convergent subsequence, and `≥ 1` passes to a.e. limits. -/
theorem ae_restrict_one_le_of_tendsto {U : Set (Rd d)} {f : ℕ → Rd d → ℝ} {g : Rd d → ℝ}
    (hfU : ∀ n, ∀ᵐ x ∂volume.restrict U, 1 ≤ f n x)
    (hl : Tendsto (fun n => eLpNorm (f n - g) 2 volume) atTop (𝓝 0)) :
    ∀ᵐ x ∂volume.restrict U, 1 ≤ g x := by
  -- Step 1: `L²` convergence gives convergence in measure, hence an a.e. convergent subsequence.
  have hm : TendstoInMeasure volume f atTop g :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hl
  obtain ⟨ns, -, hns⟩ := hm.exists_seq_tendsto_ae
  -- Step 2: the bound `≥ 1` passes to the a.e. limit.
  filter_upwards [ae_restrict_of_ae hns, ae_all_iff.2 fun n => hfU (ns n)] with x hx hxU
  exact ge_of_tendsto' hx fun n => hxU n

/-- **Subgoal** (O1.5): for `f ∈ L²`, `∫ |f|² = ‖f‖²_{L²}` (as `ℝ≥0∞`). -/
theorem lintegral_Lp_two_sq {E : Type*} [NormedAddCommGroup E]
    (f : Lp E 2 (volume : Measure (Rd d))) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [← eLpNorm_two_sq (Lp.aestronglyMeasurable f), ← Lp.enorm_def, ← ofReal_norm,
    ENNReal.ofReal_pow (norm_nonneg _)]

/-- **Subgoal** (O1.6): a pair `(w, W)` with `W` a weak gradient of `w` and finite
`𝓔_1(w,w)` lies in `L² × L²`. Sketch: both integrals in `𝓔_1` are finite; measurability of `w`
and `W` comes from the (locally integrable) coordinates of `W`. -/
theorem memLp_two_pair_of_energyOne {w : Rd d → ℝ} {W : Rd d → Rd d} (hW : IsWeakGradient w W)
    (hE : energyOne w W < ⊤) : MemLp w 2 volume ∧ MemLp W 2 volume := by
  have hE' : 2⁻¹ * (∫⁻ x, ‖W x‖ₑ ^ 2) + ∫⁻ x, ‖w x‖ₑ ^ 2 < ⊤ := hE
  obtain ⟨h1, h2⟩ := ENNReal.add_lt_top.1 hE'
  have h1' : ∫⁻ x, ‖W x‖ₑ ^ 2 < ⊤ := by
    have := ENNReal.mul_lt_top (by norm_num : (2 : ℝ≥0∞) < ⊤) h1
    rwa [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul] at this
  -- Step 1: measurability, from the coordinates (locally integrable weak derivatives).
  have hwm : AEStronglyMeasurable w volume := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact AEStronglyMeasurable.of_subsingleton_dom
    · exact (hW ⟨0, hd⟩).1.aestronglyMeasurable
  have hWm : AEStronglyMeasurable W volume := by
    have he : W = fun x => ∑ i, Rd.coord i (W x) • Rd.basisVec i := by
      funext x
      ext j
      simp [Rd.coord, Rd.basisVec, EuclideanSpace.inner_single_right, Pi.single_apply]
    rw [he]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (hW i).2.1.aestronglyMeasurable.smul_const _
  -- Step 2: finite `L²` integrals.
  have key : ∀ {E : Type} [NormedAddCommGroup E] {f : Rd d → E},
      AEStronglyMeasurable f volume → ∫⁻ x, ‖f x‖ₑ ^ 2 < ⊤ → MemLp f 2 volume := by
    intro E _ f hf hfi
    have : eLpNorm f 2 volume ^ 2 < ⊤ := by rw [eLpNorm_two_sq hf]; exact hfi
    exact lt_top_iff_ne_top.2 fun ht => by rw [ht] at this; simp at this
  exact ⟨key hwm h2, key hWm h1'⟩

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O1; projection onto a closed convex set of `H¹`): the
obstacle problem `min {𝓔_1(w,w) : w ≥ 1 a.e. on U}` has a minimizer. -/
theorem exists_energy_minimizer {U : Set (Rd d)} {u : Rd d → ℝ} {G : Rd d → Rd d}
    (hG : IsWeakGradient u G) (hu : ∀ᵐ x ∂volume.restrict U, 1 ≤ u x)
    (hE : energyOne u G < ⊤) :
    ∃ w W, IsWeakGradient w W ∧ (∀ᵐ x ∂volume.restrict U, 1 ≤ w x) ∧
      ∀ w' W', IsWeakGradient w' W' → (∀ᵐ x ∂volume.restrict U, 1 ≤ w' x) →
        energyOne w W ≤ energyOne w' W' := by
  set c : ℝ := Real.sqrt 2 with hcdef
  have hc0 : 0 < c := Real.sqrt_pos.2 (by norm_num)
  have hcc : c ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- Step 1: the Hilbert space `L² × L²(ℝ^d)` with `‖(w, V)‖² = ‖w‖² + ‖V‖²`; the pair
  -- `(w, V)` stands for `(w, √2 V)`, so the squared norm is the energy.
  let H := WithLp 2 (Lp ℝ 2 (volume : Measure (Rd d)) × Lp (Rd d) 2 (volume : Measure (Rd d)))
  let K : Set H := {p | IsWeakGradient (fun x => p.fst x) (fun x => c • p.snd x) ∧
    ∀ᵐ x ∂volume.restrict U, 1 ≤ p.fst x}
  have hEn : ∀ p : H, energyOne (fun x => p.fst x) (fun x => c • p.snd x) =
      ENNReal.ofReal (‖p‖ ^ 2) := by
    intro p
    have e1 : ∫⁻ x, ‖c • p.snd x‖ₑ ^ 2 = 2 * ENNReal.ofReal (‖p.snd‖ ^ 2) := by
      rw [← lintegral_Lp_two_sq p.snd, ← lintegral_const_mul' _ _ (by norm_num)]
      congr 1 with x
      rw [enorm_smul, mul_pow, Real.enorm_eq_ofReal hc0.le, ← ENNReal.ofReal_pow hc0.le, hcc]
      norm_num
    unfold energyOne
    rw [e1, lintegral_Lp_two_sq p.fst, WithLp.prod_norm_sq_eq_of_L2, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), add_comm]
  -- Step 2: a feasible pair of finite energy gives a point of `K` with the same energy (O1.6).
  have hemb : ∀ w' W', IsWeakGradient w' W' → (∀ᵐ x ∂volume.restrict U, 1 ≤ w' x) →
      energyOne w' W' < ⊤ → ∃ q ∈ K, energyOne w' W' = ENNReal.ofReal (‖q‖ ^ 2) := by
    intro w' W' hW' hw'U hE'
    obtain ⟨hw2, hW2⟩ := memLp_two_pair_of_energyOne hW' hE'
    refine ⟨WithLp.toLp 2 (hw2.toLp w', c⁻¹ • hW2.toLp W'), ?_, ?_⟩
    · have h1 : (fun x => (hw2.toLp w' : Rd d → ℝ) x) =ᵐ[volume] w' := hw2.coeFn_toLp
      have h2 : (fun x => c • ((c⁻¹ • hW2.toLp W' : Lp (Rd d) 2 volume) : Rd d → Rd d) x)
          =ᵐ[volume] W' := by
        filter_upwards [Lp.coeFn_smul c⁻¹ (hW2.toLp W'), hW2.coeFn_toLp] with x hx hx'
        rw [hx, Pi.smul_apply, hx', smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
      refine ⟨isWeakGradient_congr_ae hW' h1 h2, ?_⟩
      filter_upwards [hw'U, ae_restrict_of_ae h1] with x hx hx'
      simp only [WithLp.toLp_fst]
      rw [hx']; exact hx
    · rw [← hEn]
      have h1 : (fun x => (hw2.toLp w' : Rd d → ℝ) x) =ᵐ[volume] w' := hw2.coeFn_toLp
      have h2 : (fun x => c • ((c⁻¹ • hW2.toLp W' : Lp (Rd d) 2 volume) : Rd d → Rd d) x)
          =ᵐ[volume] W' := by
        filter_upwards [Lp.coeFn_smul c⁻¹ (hW2.toLp W'), hW2.coeFn_toLp] with x hx hx'
        rw [hx, Pi.smul_apply, hx', smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
      have e1 : ∫⁻ x, ‖W' x‖ₑ ^ 2 =
          ∫⁻ x, ‖c • ((c⁻¹ • hW2.toLp W' : Lp (Rd d) 2 volume) : Rd d → Rd d) x‖ₑ ^ 2 :=
        lintegral_congr_ae (h2.mono fun x hx => by beta_reduce; rw [← hx])
      have e2 : ∫⁻ x, ‖w' x‖ₑ ^ 2 = ∫⁻ x, ‖(hw2.toLp w' : Rd d → ℝ) x‖ₑ ^ 2 :=
        lintegral_congr_ae (h1.mono fun x hx => by beta_reduce; rw [← hx])
      unfold energyOne
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      rw [e1, e2]
  -- Step 3: `K` is nonempty, convex and closed (O1.1–O1.4).
  obtain ⟨q0, hq0, -⟩ := hemb u G hG hu hE
  have hconv : Convex ℝ K := by
    intro p hp q hq a b ha hb hab
    have hf : (fun x => (a • p + b • q).fst x) =ᵐ[volume] fun x => a * p.fst x + b * q.fst x := by
      rw [show (a • p + b • q).fst = a • p.fst + b • q.fst from rfl]
      filter_upwards [Lp.coeFn_add (a • p.fst) (b • q.fst), Lp.coeFn_smul a p.fst,
        Lp.coeFn_smul b q.fst] with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3]; rfl
    have hs : (fun x => c • (a • p + b • q).snd x) =ᵐ[volume]
        fun x => a • (c • p.snd x) + b • (c • q.snd x) := by
      rw [show (a • p + b • q).snd = a • p.snd + b • q.snd from rfl]
      filter_upwards [Lp.coeFn_add (a • p.snd) (b • q.snd), Lp.coeFn_smul a p.snd,
        Lp.coeFn_smul b q.snd] with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_add, smul_comm c a,
        smul_comm c b]
    refine ⟨isWeakGradient_congr_ae (isWeakGradient_add (isWeakGradient_const_smul hp.1 a)
      (isWeakGradient_const_smul hq.1 b)) hf hs,
      ?_⟩
    filter_upwards [hp.2, hq.2, ae_restrict_of_ae hf] with x h1 h2 h3
    rw [h3]
    nlinarith
  have hclosed : IsClosed K := by
    refine IsSeqClosed.isClosed fun p r hp hpr => ?_
    have h1 : Tendsto (fun n => (p n).fst) atTop (𝓝 r.fst) :=
      ((WithLp.continuous_fst ..).tendsto r).comp hpr
    have h2 : Tendsto (fun n => c • (p n).snd) atTop (𝓝 (c • r.snd)) :=
      ((((WithLp.continuous_snd ..).tendsto r).comp hpr)).const_smul c
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h1 h2
    have h2' : Tendsto (fun n => eLpNorm ((fun x => c • (p n).snd x) - fun x => c • r.snd x) 2
        volume) atTop (𝓝 0) := by
      refine h2.congr fun n => eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c (p n).snd, Lp.coeFn_smul c r.snd] with x hx hx'
      simp only [Pi.sub_apply, hx, hx', Pi.smul_apply]
    exact ⟨isWeakGradient_of_tendsto (fun n => (hp n).1) (Lp.memLp r.fst)
      ((Lp.memLp r.snd).const_smul c) h1 h2',
      ae_restrict_one_le_of_tendsto (fun n => (hp n).2) h1⟩
  -- Step 4: the Hilbert projection of `0` onto `K` minimizes the energy.
  obtain ⟨v, hvK, hv⟩ := exists_norm_eq_iInf_of_complete_convex ⟨q0, hq0⟩
    hclosed.isComplete hconv (0 : H)
  have hmin : ∀ q ∈ K, ‖v‖ ≤ ‖q‖ := by
    intro q hq
    have hbdd : BddBelow (Set.range fun w : K => ‖(0 : H) - w‖) :=
      ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
    have := ciInf_le hbdd (⟨q, hq⟩ : K)
    rw [← hv] at this
    simpa using this
  refine ⟨fun x => v.fst x, fun x => c • v.snd x, hvK.1, hvK.2, fun w' W' hW' hw'U => ?_⟩
  by_cases hE' : energyOne w' W' = ⊤
  · rw [hE']; exact le_top
  obtain ⟨q, hqK, hq⟩ := hemb w' W' hW' hw'U (lt_top_iff_ne_top.2 hE')
  rw [hEn, hq]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hmin q hqK) 2)

/-- **Subgoal** (O2.1a, bookkeeping): for `f ∈ L²`, `∫⁻ ‖f‖ₑ² = ofReal (∫ ‖f‖²)`. -/
theorem lintegral_enorm_sq_eq_ofReal {E : Type*} [NormedAddCommGroup E] {f : Rd d → E}
    (hf : MemLp f 2 volume) : ∫⁻ x, ‖f x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by positivity)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Subgoal** (O2.1b, bookkeeping): for `u, G ∈ L²` the energy `𝓔_1(u,u)` is the real number
`½ ∫ ‖G‖² + ∫ u²`. -/
theorem energyOne_eq_ofReal {u : Rd d → ℝ} {G : Rd d → Rd d} (hu : MemLp u 2 volume)
    (hG : MemLp G 2 volume) :
    energyOne u G = ENNReal.ofReal (2⁻¹ * (∫ x, ‖G x‖ ^ 2) + ∫ x, ‖u x‖ ^ 2) := by
  unfold energyOne
  rw [lintegral_enorm_sq_eq_ofReal hu, lintegral_enorm_sq_eq_ofReal hG,
    ENNReal.ofReal_add (by positivity) (integral_nonneg fun x => by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.1; variational inequality): if `w` minimizes
`𝓔_1` among `w' ≥ 1` a.e. on `U`, then `𝓔_1(w, v) = ½ ∫ ⟪W, V⟫ + ∫ w v ≥ 0` for every
`v ≥ 0` in `W^{1,2}`.

Sketch: `w + εv` is admissible for `ε > 0`, and
`𝓔_1(w + εv) = 𝓔_1(w) + 2ε 𝓔_1(w, v) + ε² 𝓔_1(v)`; minimality gives
`0 ≤ 2 𝓔_1(w, v) + ε 𝓔_1(v)`, and `ε → 0` (here: a small explicit `ε`) concludes. -/
theorem minimizer_variational {U : Set (Rd d)} {w : Rd d → ℝ} {W : Rd d → Rd d}
    (hW : IsWeakGradient w W) (hw : ∀ᵐ x ∂volume.restrict U, 1 ≤ w x)
    (hmin : ∀ w' W', IsWeakGradient w' W' → (∀ᵐ x ∂volume.restrict U, 1 ≤ w' x) →
      energyOne w W ≤ energyOne w' W') (hE : energyOne w W < ⊤)
    {v : Rd d → ℝ} {V : Rd d → Rd d} (hV : IsWeakGradient v V) (hv2 : MemLp v 2 volume)
    (hV2 : MemLp V 2 volume) (hv : 0 ≤ᵐ[volume] v) :
    0 ≤ 2⁻¹ * (∫ x, ⟪W x, V x⟫) + ∫ x, w x * v x := by
  obtain ⟨hw2, hW2⟩ := memLp_two_pair_of_energyOne hW hE
  set B := 2⁻¹ * (∫ x, ⟪W x, V x⟫) + ∫ x, w x * v x
  set e0 := 2⁻¹ * (∫ x, ‖W x‖ ^ 2) + ∫ x, ‖w x‖ ^ 2
  set e1 := 2⁻¹ * (∫ x, ‖V x‖ ^ 2) + ∫ x, ‖v x‖ ^ 2
  have hiW := (memLp_two_iff_integrable_sq_norm hW2.aestronglyMeasurable).1 hW2
  have hiw := (memLp_two_iff_integrable_sq_norm hw2.aestronglyMeasurable).1 hw2
  have hiV := (memLp_two_iff_integrable_sq_norm hV2.aestronglyMeasurable).1 hV2
  have hiv := (memLp_two_iff_integrable_sq_norm hv2.aestronglyMeasurable).1 hv2
  have hWV : Integrable (fun x => ⟪W x, V x⟫) volume :=
    L2.integrable_inner (𝕜 := ℝ) (hW2.toLp W) (hV2.toLp V) |>.congr <| by
      filter_upwards [hW2.coeFn_toLp, hV2.coeFn_toLp] with x h1 h2; rw [h1, h2]
  have hwv : Integrable (fun x => w x * v x) volume := hw2.integrable_mul hv2
  -- the expansion `E(w + εv) = e0 + 2εB + ε²e1`
  have key : ∀ ε : ℝ, 0 < ε → e0 ≤ e0 + 2 * ε * B + ε ^ 2 * e1 := by
    intro ε hε
    have hg := isWeakGradient_add hW (isWeakGradient_const_smul hV ε)
    have hf : ∀ᵐ x ∂volume.restrict U, 1 ≤ w x + ε * v x := by
      filter_upwards [hw, ae_restrict_of_ae hv] with x h1 h2
      have : 0 ≤ ε * v x := mul_nonneg hε.le h2
      linarith
    have hle := hmin _ _ hg hf
    have hf2 : MemLp (fun x => w x + ε * v x) 2 volume := hw2.add (hv2.const_mul ε)
    have hg2 : MemLp (fun x => W x + ε • V x) 2 volume := hW2.add (hV2.const_smul ε)
    rw [energyOne_eq_ofReal hw2 hW2, energyOne_eq_ofReal hf2 hg2,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    have e2 : ∫ x, ‖W x + ε • V x‖ ^ 2 =
        (∫ x, ‖W x‖ ^ 2) + 2 * ε * (∫ x, ⟪W x, V x⟫) + ε ^ 2 * ∫ x, ‖V x‖ ^ 2 := by
      have : ∀ x, ‖W x + ε • V x‖ ^ 2 =
          ‖W x‖ ^ 2 + 2 * ε * ⟪W x, V x⟫ + ε ^ 2 * ‖V x‖ ^ 2 := by
        intro x
        rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        ring
      simp_rw [this]
      rw [integral_add, integral_add, integral_const_mul, integral_const_mul]
      exacts [hiW, hWV.const_mul _, hiW.add (hWV.const_mul _), hiV.const_mul _]
    have e3 : ∫ x, ‖w x + ε * v x‖ ^ 2 =
        (∫ x, ‖w x‖ ^ 2) + 2 * ε * (∫ x, w x * v x) + ε ^ 2 * ∫ x, ‖v x‖ ^ 2 := by
      have : ∀ x, ‖w x + ε * v x‖ ^ 2 =
          ‖w x‖ ^ 2 + 2 * ε * (w x * v x) + ε ^ 2 * ‖v x‖ ^ 2 := by
        intro x
        simp only [Real.norm_eq_abs, sq_abs]
        ring
      simp_rw [this]
      rw [integral_add, integral_add, integral_const_mul, integral_const_mul]
      exacts [hiw, hwv.const_mul _, hiw.add (hwv.const_mul _), hiv.const_mul _]
    simp only [e0, e1, B]
    rw [e2, e3] at hle
    nlinarith
  -- divide by `ε` and let `ε → 0`
  by_contra hB
  replace hB := not_le.1 hB
  have he1 : 0 ≤ e1 := by positivity
  set ε := -B / (e1 + 1) with hεdef
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  have := key ε hε
  have h2 : 2 * B + ε * e1 < 0 := by
    have : ε * e1 ≤ -B := by
      rw [hεdef, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  nlinarith

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.2; our own argument): the weak-derivative identity
`∫ u ∂_j ψ = -∫ g ψ` extends from compactly supported test functions to smooth `ψ` with
`ψ, ∂_j ψ ∈ L²`, when `u, g ∈ L²`.

Sketch: apply the definition to `η_n ψ` with the cutoffs `η_n` of `exists_cutoff_seq`;
`∂_j(η_n ψ) = η_n ∂_j ψ + ψ ∂_j η_n`, and dominated convergence (`|η_n| ≤ 1`,
`|∂_j η_n| ≤ C/(n+1)`, `u ∂_j ψ, u ψ, g ψ ∈ L¹`) passes to the limit. -/
theorem integral_mul_fderiv_of_isWeakDerivative {j : Fin d} {u g : Rd d → ℝ}
    (h : IsWeakDerivative (Pi.single j 1) u g) (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    {ψ : Rd d → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψ2 : MemLp ψ 2 volume)
    (hψd : MemLp (fun x => fderiv ℝ ψ x (Rd.basisVec j)) 2 volume) :
    ∫ x, u x * fderiv ℝ ψ x (Rd.basisVec j) = -∫ x, g x * ψ x := by
  obtain ⟨η, hηs, hηc, hη01, hη1, C, hC⟩ := theorem_2_6.exists_cutoff_seq (d := d)
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hord : IsWeakDerivative.order (Pi.single j 1 : Fin d → ℕ) = 1 := by
    simp [IsWeakDerivative.order]
  have hb : ‖Rd.basisVec (d := d) j‖ ≤ 1 := by
    simp [Rd.basisVec]
  -- Step 1: the weak identity for the compactly supported test functions `η_n ψ`.
  have hn : ∀ n, (∫ x, u x * (η n x * fderiv ℝ ψ x (Rd.basisVec j))) +
      ∫ x, u x * (ψ x * fderiv ℝ (η n) x (Rd.basisVec j)) = -∫ x, g x * (η n x * ψ x) := by
    intro n
    have hη1' : ContDiff ℝ 1 (η n) := (hηs n).of_le (by exact_mod_cast le_top)
    have hw := h.2.2 _ ((hηs n).mul hψ) (hηc n).mul_right
    rw [hord, pow_one, neg_one_mul] at hw
    simp only [theorem_2_1_first.testDeriv_single] at hw
    have hder : ∀ x, fderiv ℝ (fun x => η n x * ψ x) x (Rd.basisVec j) =
        η n x * fderiv ℝ ψ x (Rd.basisVec j) + ψ x * fderiv ℝ (η n) x (Rd.basisVec j) := by
      intro x
      rw [fderiv_fun_mul (hη1'.differentiable one_ne_zero x) (hψ1.differentiable one_ne_zero x)]
      simp only [add_apply, smul_apply, smul_eq_mul]

    simp only [hder, mul_add] at hw
    have hηd : Continuous fun x => fderiv ℝ (η n) x (Rd.basisVec j) :=
      (hη1'.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hψd' : Continuous fun x => fderiv ℝ ψ x (Rd.basisVec j) :=
      (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hηdc : HasCompactSupport fun x => fderiv ℝ (η n) x (Rd.basisVec j) :=
      ((hηc n).fderiv (𝕜 := ℝ)).comp_left (g := fun L : Rd d →L[ℝ] ℝ => L (Rd.basisVec j))
        (by simp)
    rw [integral_add] at hw
    · exact hw
    · exact theorem_2_6.integrable_mul_of_hasCompactSupport h.1
        ((hηs n).continuous.mul hψd') (hηc n).mul_right
    · exact theorem_2_6.integrable_mul_of_hasCompactSupport h.1
        (hψ.continuous.mul hηd) hηdc.mul_left
  -- Step 2: pass to the limit `n → ∞` (dominated convergence; `|∇η_n| ≤ C/(n+1)`).
  have iud : Integrable (fun x => u x * fderiv ℝ ψ x (Rd.basisVec j)) := hu.integrable_mul hψd
  have iuψ : Integrable (fun x => u x * ψ x) := hu.integrable_mul hψ2
  have igψ : Integrable (fun x => g x * ψ x) := hg.integrable_mul hψ2
  have t1 : Tendsto (fun n => ∫ x, u x * (η n x * fderiv ℝ ψ x (Rd.basisVec j))) atTop
      (𝓝 (∫ x, u x * fderiv ℝ ψ x (Rd.basisVec j))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) iud.norm
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · exact hu.aestronglyMeasurable.mul (((hηs n).continuous.aestronglyMeasurable).mul
        hψd.aestronglyMeasurable)
    · rw [norm_mul, norm_mul, norm_mul]
      have := hη01 n x
      gcongr
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]
      nlinarith [norm_nonneg (fderiv ℝ ψ x (Rd.basisVec j))]
    · exact tendsto_const_nhds.congr' <| by
        filter_upwards [hη1 x] with n hn; rw [hn, one_mul]
  have t3 : Tendsto (fun n => ∫ x, g x * (η n x * ψ x)) atTop (𝓝 (∫ x, g x * ψ x)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) igψ.norm
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · exact hg.aestronglyMeasurable.mul (((hηs n).continuous.aestronglyMeasurable).mul
        hψ2.aestronglyMeasurable)
    · rw [norm_mul, norm_mul, norm_mul]
      have := hη01 n x
      gcongr
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]
      nlinarith [norm_nonneg (ψ x)]
    · exact tendsto_const_nhds.congr' <| by
        filter_upwards [hη1 x] with n hn; rw [hn, one_mul]
  have t2 : Tendsto (fun n => ∫ x, u x * (ψ x * fderiv ℝ (η n) x (Rd.basisVec j))) atTop
      (𝓝 0) := by
    have hbd : ∀ n, ‖∫ x, u x * (ψ x * fderiv ℝ (η n) x (Rd.basisVec j))‖ ≤
        C / ((n : ℝ) + 1) * ∫ x, ‖u x * ψ x‖ := by
      intro n
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (iuψ.norm.const_mul _)
        (Eventually.of_forall fun x => ?_)
      have := hC n x _ hb
      rw [← mul_assoc, norm_mul, mul_comm (C / _)]
      gcongr
      rw [Real.norm_eq_abs]; exact this
    have hlim : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1) * ∫ x, ‖u x * ψ x‖) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1
          tendsto_natCast_atTop_atTop)
      simpa using this.mul_const (∫ x, ‖u x * ψ x‖)
    exact squeeze_zero_norm hbd hlim
  have := tendsto_nhds_unique ((t1.add t2).congr fun n => hn n) t3.neg
  simpa using this

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.3; our own argument): an `L²` function with
`∫ f φ ≥ 0` for every smooth compactly supported `φ ≥ 0` is `≥ 0` a.e.

Sketch: the mollifications `f ⋆ ψ_n` are `≥ 0` pointwise (test with `ψ_n(x - ·)`), converge to
`f` in `L²` (T5.1e.14), hence a subsequence converges a.e. -/
theorem ae_nonneg_of_integral_mul_nonneg {f : Rd d → ℝ} (hf : MemLp f 2 volume)
    (h : ∀ φ : Rd d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x, f x * φ x) :
    0 ≤ᵐ[volume] f := by
  obtain ⟨ψ, hψs, hψc, hψ0, hψ1, hψsupp⟩ := theorem_2_1_first.exists_mollifier (d := d)
  have hf2 : MemLp f (ENNReal.ofReal 2) volume := by simpa using hf
  have hlim := theorem_2_6.tendsto_eLpNorm_mollify (p := 2) (by norm_num) hf2 hψ0
    (fun n => (hψs n).continuous) hψc hψ1 hψsupp
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by simp) hlim).exists_seq_tendsto_ae
  filter_upwards [hns] with x hx
  refine ge_of_tendsto' hx fun n => h _ ?_ ?_ fun y => hψ0 _ _
  · exact (hψs (ns n)).comp (contDiff_const.sub contDiff_id)
  · exact (hψc (ns n)).comp_homeomorph ((Homeomorph.neg (Rd d)).trans (Homeomorph.addLeft x))

/-- **Subgoal** (O2.4a, bookkeeping): the inverse Fourier integral as an explicit exponential
integral, `𝓕⁻ g(ξ) = ∫ e^{2πi⟪x,ξ⟫} g(x) dx`. -/
theorem fourierInv_eq_integral_exp (g : Rd d → ℂ) (ξ : Rd d) :
    𝓕⁻ g ξ = ∫ x, Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * g x := by
  rw [Real.fourierInv_eq']
  congr 1 with x

/-- **Subgoal** (O2.4b, our own argument): for integrable `h` and Schwartz `φ`,
`∫ conj(φ) 𝓕 h = ∫ conj(𝓕⁻ φ) h` (Fubini; mirror of T2.5e). -/
theorem integral_conj_mul_fourier {h : Rd d → ℂ} (hh : Integrable h)
    (φ : SchwartzMap (Rd d) ℂ) :
    ∫ x, (starRingEnd ℂ) (φ x) * 𝓕 h x = ∫ ξ, (starRingEnd ℂ) (𝓕⁻ (φ : Rd d → ℂ) ξ) * h ξ := by
  set G : Rd d → Rd d → ℂ := fun x ξ => (starRingEnd ℂ) (φ x) *
    (Complex.exp (-(2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) * h ξ) with hGdef
  have hGi : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine Integrable.mono' (φ.integrable.norm.mul_prod hh.norm) ?_
      (Eventually.of_forall fun p => ?_)
    · refine AEStronglyMeasurable.mul ?_ ?_
      · exact (φ.continuous.star.comp continuous_fst).aestronglyMeasurable
      · refine AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)) ?_
        exact hh.aestronglyMeasurable.comp_snd
    · obtain ⟨x, ξ⟩ := p
      have : ‖Complex.exp (-(2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I)‖ = 1 := by
        rw [neg_mul, ← neg_mul, ← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _
      simp only [Function.uncurry, hGdef, norm_mul, Complex.norm_conj, this, one_mul, le_refl]
  calc ∫ x, (starRingEnd ℂ) (φ x) * 𝓕 h x = ∫ x, ∫ ξ, G x ξ := by
        congr 1 with x
        rw [theorem_2_6.fourier_eq_integral_exp, ← integral_const_mul]
    _ = ∫ ξ, ∫ x, G x ξ := integral_integral_swap hGi
    _ = _ := by
        congr 1 with ξ
        rw [fourierInv_eq_integral_exp, ← integral_conj, ← integral_mul_const]
        congr 1 with x
        simp only [hGdef, map_mul]
        rw [← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        rw [real_inner_comm x ξ]
        ring_nf

/-- **Subgoal** (O2.4c, our own argument): for `h ∈ L²` and Schwartz `φ`,
`∫ conj(φ) 𝓕 h = ∫ conj(𝓕⁻ φ) h` with the `L²` Fourier transform (Plancherel; mirror of T2.5f).
-/
theorem integral_conj_mul_fourier_L2 {h : Rd d → ℂ} (hh : MemLp h 2)
    (φ : SchwartzMap (Rd d) ℂ) :
    ∫ x, (starRingEnd ℂ) (φ x) * (𝓕 (hh.toLp h) : Lp ℂ 2 (volume : Measure (Rd d))) x =
      ∫ ξ, (starRingEnd ℂ) (𝓕⁻ (φ : Rd d → ℂ) ξ) * h ξ := by
  have h1 : ∫ x, (starRingEnd ℂ) (φ x) * (𝓕 (hh.toLp h) : Lp ℂ 2 (volume : Measure (Rd d))) x =
      @inner ℂ _ _ (φ.toLp 2 (volume : Measure (Rd d))) (𝓕 (hh.toLp h)) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp 2 (volume : Measure (Rd d))] with x hx
    rw [hx, RCLike.inner_apply, mul_comm]
  have h2 : @inner ℂ _ _ ((𝓕⁻ φ : SchwartzMap (Rd d) ℂ).toLp 2 (volume : Measure (Rd d)))
      (hh.toLp h) = ∫ ξ, (starRingEnd ℂ) (𝓕⁻ (φ : Rd d → ℂ) ξ) * h ξ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(𝓕⁻ φ : SchwartzMap (Rd d) ℂ).coeFn_toLp 2 (volume : Measure (Rd d)),
      hh.coeFn_toLp] with x hx hx'
    rw [hx, hx', RCLike.inner_apply, mul_comm, SchwartzMap.fourierInv_coe]
  rw [h1, ← h2, ← SchwartzMap.toLp_fourierInv_eq]
  have e : (φ.toLp 2 (volume : Measure (Rd d)) : Lp ℂ 2 (volume : Measure (Rd d))) =
      𝓕 (𝓕⁻ (φ.toLp 2 (volume : Measure (Rd d))) : Lp ℂ 2 (volume : Measure (Rd d))) :=
    (FourierTransform.fourier_fourierInv_eq _).symm
  rw [e, Lp.inner_fourier_eq, ← e]

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.4; our own argument): for `h ∈ L¹ ∩ L²` the Fourier
integral agrees a.e. with the `L²` Fourier transform (test against smooth compactly supported
functions, O2.4b, O2.4c; mirror of T2.5g). -/
theorem fourier_ae_eq_L2 {h : Rd d → ℂ} (hh : Integrable h) (hh2 : MemLp h 2) :
    𝓕 h =ᵐ[volume] ((𝓕 (hh2.toLp h) : Lp ℂ 2 (volume : Measure (Rd d))) : Rd d → ℂ) := by
  have hc : Continuous (𝓕 h) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hh
  refine ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num)) fun g hg hgs => ?_
  let φ : SchwartzMap (Rd d) ℂ :=
    (hgs.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg)
  have hφ : ∀ x, (starRingEnd ℂ) (φ x) = (g x : ℂ) := fun x => by
    show (starRingEnd ℂ) (g x : ℂ) = _
    rw [Complex.conj_ofReal]
  have e1 := integral_conj_mul_fourier hh φ
  have e2 := integral_conj_mul_fourier_L2 hh2 φ
  simp only [hφ] at e1 e2
  simp only [Complex.real_smul]
  rw [e1, e2]

/-- **Subgoal** (O2.5a, our own argument): O2.2 for complex Schwartz test functions,
`∫ u conj(∂_j ψ) = -∫ g conj(ψ)` (apply O2.2 to `Re ψ` and `Im ψ`). -/
theorem integral_mul_conj_fderiv_of_isWeakDerivative {j : Fin d} {u g : Rd d → ℝ}
    (h : IsWeakDerivative (Pi.single j 1) u g) (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (ψ : SchwartzMap (Rd d) ℂ) :
    ∫ x, (u x : ℂ) * (starRingEnd ℂ) (fderiv ℝ (ψ : Rd d → ℂ) x (Rd.basisVec j)) =
      -∫ x, (g x : ℂ) * (starRingEnd ℂ) (ψ x) := by
  have hD : ∀ (L : ℂ →L[ℝ] ℝ) x, fderiv ℝ (fun y => L (ψ y)) x (Rd.basisVec j) =
      L (fderiv ℝ (ψ : Rd d → ℂ) x (Rd.basisVec j)) := by
    intro L x
    have hc : HasFDerivAt (fun y => L (ψ y)) (L.comp (fderiv ℝ (ψ : Rd d → ℂ) x)) x :=
      L.hasFDerivAt.comp x ψ.differentiableAt.hasFDerivAt
    rw [hc.fderiv]
    rfl
  have hDψ : MemLp (fun x => fderiv ℝ (ψ : Rd d → ℂ) x (Rd.basisVec j)) 2 volume := by
    have : (fun x => fderiv ℝ (ψ : Rd d → ℂ) x (Rd.basisVec j)) =
        ⇑(LineDeriv.lineDerivOp (Rd.basisVec j) ψ) :=
      funext fun x => (SchwartzMap.lineDerivOp_apply_eq_fderiv ..).symm
    rw [this]
    exact (LineDeriv.lineDerivOp (Rd.basisVec j) ψ).memLp 2
  have key : ∀ (L : ℂ →L[ℝ] ℝ), ∫ x, u x * L (fderiv ℝ (ψ : Rd d → ℂ) x (Rd.basisVec j)) =
      -∫ x, g x * L (ψ x) := by
    intro L
    have := integral_mul_fderiv_of_isWeakDerivative h hu hg (ψ := fun y => L (ψ y))
      (L.contDiff.comp ψ.smooth') (L.comp_memLp' (ψ.memLp 2))
      (by simp_rw [hD]; exact L.comp_memLp' hDψ)
    simpa only [hD] using this
  have hu' := hu.ofReal (K := ℂ)
  have hg' := hg.ofReal (K := ℂ)
  have i1 : Integrable (fun x => (u x : ℂ) *
      (starRingEnd ℂ) (fderiv ℝ (ψ : Rd d → ℂ) x (Rd.basisVec j))) :=
    hu'.integrable_mul (q := 2) (by exact hDψ.star)
  have i2 : Integrable (fun x => (g x : ℂ) * (starRingEnd ℂ) (ψ x)) :=
    hg'.integrable_mul (q := 2) (by exact (ψ.memLp 2).star)
  apply Complex.ext
  · have e1 := (Complex.reCLM.integral_comp_comm i1).symm
    have e2 := (Complex.reCLM.integral_comp_comm i2).symm
    simp only [Complex.reCLM_apply] at e1 e2
    rw [Complex.neg_re, e1, e2]
    simpa [Complex.mul_re] using key Complex.reCLM
  · have e1 := (Complex.imCLM.integral_comp_comm i1).symm
    have e2 := (Complex.imCLM.integral_comp_comm i2).symm
    simp only [Complex.imCLM_apply] at e1 e2
    rw [Complex.neg_im, e1, e2]
    have := key Complex.imCLM
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_im,
      Complex.conj_re, zero_mul, add_zero, mul_neg, integral_neg, neg_neg]
    simp only [Complex.imCLM_apply] at this
    linarith

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.5; our own argument): for `u, g ∈ L²` with
`g = ∂_j u` weakly, the `L²` Fourier transforms satisfy `ĝ(ξ) = 2πi ξ_j û(ξ)` a.e.

Sketch: test against real smooth compactly supported `θ`; with `ψ = 𝓕⁻ θ` (Schwartz) and
`𝓕⁻(2πi ξ_j θ) = ∂_j ψ`, Plancherel (O2.4c) turns both sides into `-∫ u conj(∂_j ψ)`
(O2.5a), and smooth tests separate locally integrable functions. -/
theorem fourier_isWeakDerivative {j : Fin d} {u g : Rd d → ℝ}
    (h : IsWeakDerivative (Pi.single j 1) u g) (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) :
    ((𝓕 ((hg.ofReal (K := ℂ)).toLp _) : Lp ℂ 2 (volume : Measure (Rd d))) : Rd d → ℂ)
      =ᵐ[volume] fun ξ => 2 * Real.pi * Complex.I * (Rd.coord j ξ : ℂ) *
        (𝓕 ((hu.ofReal (K := ℂ)).toLp _) : Lp ℂ 2 (volume : Measure (Rd d))) ξ := by
  set U : Lp ℂ 2 (volume : Measure (Rd d)) := 𝓕 ((hu.ofReal (K := ℂ)).toLp _)
  set G : Lp ℂ 2 (volume : Measure (Rd d)) := 𝓕 ((hg.ofReal (K := ℂ)).toLp _)
  have hcont : Continuous fun ξ : Rd d => 2 * Real.pi * Complex.I * (Rd.coord j ξ : ℂ) := by
    unfold Rd.coord; fun_prop
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp G).locallyIntegrable (by norm_num))
    (((Lp.memLp U).locallyIntegrable (by norm_num)).continuous_mul hcont)
    fun θ hθ hθs => ?_
  let θc : SchwartzMap (Rd d) ℂ :=
    (hθs.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hθ)
  have hθc : ∀ x, θc x = (θ x : ℂ) := fun x => rfl
  have ht : (fun x : Rd d => inner ℝ x (Rd.basisVec j)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (Rd.basisVec j)).hasTemperateGrowth
  set η : SchwartzMap (Rd d) ℂ := (2 * Real.pi * Complex.I) •
    SchwartzMap.smulLeftCLM ℂ (fun x : Rd d => inner ℝ x (Rd.basisVec j)) θc with hηdef
  have hη : ∀ ξ, η ξ = 2 * Real.pi * Complex.I * (Rd.coord j ξ : ℂ) * θ ξ := by
    intro ξ
    rw [hηdef, smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht, hθc]
    simp only [Rd.coord, smul_eq_mul, Complex.real_smul]
    ring
  set ψ : SchwartzMap (Rd d) ℂ := 𝓕⁻ θc
  have hψ : 𝓕⁻ η = LineDeriv.lineDerivOp (Rd.basisVec j) ψ :=
    (SchwartzMap.lineDerivOp_fourierInv_eq θc (Rd.basisVec j)).symm
  have key := integral_mul_conj_fderiv_of_isWeakDerivative h hu hg ψ
  -- left side
  have eL : ∫ ξ, θ ξ • G ξ = -∫ x, (u x : ℂ) * (starRingEnd ℂ)
      (fderiv ℝ (ψ : Rd d → ℂ) x (Rd.basisVec j)) := by
    have := integral_conj_mul_fourier_L2 (hg.ofReal (K := ℂ)) θc
    rw [key, neg_neg]
    calc ∫ ξ, θ ξ • G ξ = ∫ x, (starRingEnd ℂ) (θc x) * G x := by
          congr 1 with x; rw [hθc, Complex.conj_ofReal, Complex.real_smul]
      _ = ∫ ξ, (starRingEnd ℂ) (𝓕⁻ (θc : Rd d → ℂ) ξ) * (g ξ : ℂ) := this
      _ = _ := by
          congr 1 with x
          rw [mul_comm, ← SchwartzMap.fourierInv_coe]
  -- right side
  have eR : ∫ ξ, θ ξ • (2 * Real.pi * Complex.I * (Rd.coord j ξ : ℂ) * U ξ) =
      -∫ x, (u x : ℂ) * (starRingEnd ℂ) (fderiv ℝ (ψ : Rd d → ℂ) x (Rd.basisVec j)) := by
    have := integral_conj_mul_fourier_L2 (hu.ofReal (K := ℂ)) η
    calc ∫ ξ, θ ξ • (2 * Real.pi * Complex.I * (Rd.coord j ξ : ℂ) * U ξ)
        = -∫ x, (starRingEnd ℂ) (η x) * U x := by
          rw [← integral_neg]
          congr 1 with x
          rw [hη, Complex.real_smul]
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
          ring
      _ = -∫ ξ, (starRingEnd ℂ) (𝓕⁻ (η : Rd d → ℂ) ξ) * (u ξ : ℂ) := congrArg Neg.neg this
      _ = _ := by
          congr 1; congr 1 with x
          rw [mul_comm, ← SchwartzMap.fourierInv_coe, hψ,
            SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [eL, eR]

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.6; our own argument): converse of O2.5. If
`u, g ∈ L²` and `ĝ(ξ) = 2πi ξ_j û(ξ)` a.e., then `g = ∂_j u` weakly.

Sketch: for a real test function `φ`, Plancherel (O2.4c applied to `𝓕 φ` and `𝓕 ∂_j φ`) and
`𝓕(∂_j φ) = 2πi ξ_j 𝓕 φ` give `∫ φ g = -∫ ∂_j φ u`. -/
theorem isWeakDerivative_of_fourier {j : Fin d} {u g : Rd d → ℝ} (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume)
    (h : ((𝓕 ((hg.ofReal (K := ℂ)).toLp _) : Lp ℂ 2 (volume : Measure (Rd d))) : Rd d → ℂ)
      =ᵐ[volume] fun ξ => 2 * Real.pi * Complex.I * (Rd.coord j ξ : ℂ) *
        (𝓕 ((hu.ofReal (K := ℂ)).toLp _) : Lp ℂ 2 (volume : Measure (Rd d))) ξ) :
    IsWeakDerivative (Pi.single j 1) u g := by
  refine ⟨hu.locallyIntegrable (by norm_num), hg.locallyIntegrable (by norm_num),
    fun φ hφ hφc => ?_⟩
  have hord : IsWeakDerivative.order (Pi.single j 1 : Fin d → ℕ) = 1 := by
    simp [IsWeakDerivative.order]
  rw [hord, pow_one, neg_one_mul]
  simp only [theorem_2_1_first.testDeriv_single]
  let φc : SchwartzMap (Rd d) ℂ :=
    (hφc.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hφ)
  have hφcx : ∀ x, φc x = (φ x : ℂ) := fun x => rfl
  set Dφ : SchwartzMap (Rd d) ℂ := LineDeriv.lineDerivOp (Rd.basisVec j) φc
  have hDφ : ∀ x, Dφ x = (fderiv ℝ φ x (Rd.basisVec j) : ℂ) := by
    intro x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have : HasFDerivAt (φc : Rd d → ℂ) (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x
        ((hφ.differentiable (by simp)) x).hasFDerivAt
    rw [this.fderiv]; rfl
  have ht : (fun x : Rd d => inner ℝ x (Rd.basisVec j)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (Rd.basisVec j)).hasTemperateGrowth
  have hFD : ∀ ξ, 𝓕 Dφ ξ = 2 * Real.pi * Complex.I * (Rd.coord j ξ : ℂ) * 𝓕 φc ξ := by
    intro ξ
    rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply ht]
    simp only [Rd.coord, smul_eq_mul, Complex.real_smul]
    ring
  -- `∫ conj(φ) g = ∫ conj(𝓕φ) ĝ` and `∫ conj(Dφ) u = ∫ conj(𝓕 Dφ) û` (Plancherel, O2.4c)
  have e1 := integral_conj_mul_fourier_L2 (hg.ofReal (K := ℂ)) (𝓕 φc)
  have e2 := integral_conj_mul_fourier_L2 (hu.ofReal (K := ℂ)) (𝓕 Dφ)
  rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq] at e1 e2
  have key : ∫ x, ((g x * φ x : ℝ) : ℂ) =
      -∫ x, ((u x * fderiv ℝ φ x (Rd.basisVec j) : ℝ) : ℂ) := by
    calc ∫ x, ((g x * φ x : ℝ) : ℂ) = ∫ x, (starRingEnd ℂ) (φc x) * (g x : ℂ) := by
          congr 1 with x; rw [hφcx, Complex.conj_ofReal]; push_cast; ring
      _ = ∫ ξ, (starRingEnd ℂ) (𝓕 φc ξ) *
          (𝓕 ((hg.ofReal (K := ℂ)).toLp _) : Lp ℂ 2 (volume : Measure (Rd d))) ξ := by
          rw [e1]; rfl
      _ = -∫ ξ, (starRingEnd ℂ) (𝓕 Dφ ξ) *
          (𝓕 ((hu.ofReal (K := ℂ)).toLp _) : Lp ℂ 2 (volume : Measure (Rd d))) ξ := by
          rw [← integral_neg]
          refine integral_congr_ae ?_
          filter_upwards [h] with ξ hξ
          rw [hξ, hFD, SchwartzMap.fourier_coe]
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
          ring
      _ = -∫ x, (starRingEnd ℂ) (Dφ x) * (u x : ℂ) := by
          rw [e2]; rfl
      _ = _ := by
          congr 1; congr 1 with x; rw [hDφ, Complex.conj_ofReal]; push_cast; ring
  rw [integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_neg] at key
  have := Complex.ofReal_injective key
  rw [this]
  simp only [neg_neg]

/-- **Subgoal** (O2.7a, bookkeeping): the heat kernel as a complex Gaussian,
`p_s(x) = (2πs)^{-d/2} exp(-(2s)⁻¹ ‖x‖²)`. -/
theorem heatKernel_eq_cexp {s : ℝ} (x : Rd d) :
    ((heatKernel d s x : ℝ) : ℂ) = ((2 * Real.pi * s) ^ (-(d : ℝ) / 2) : ℝ) *
      Complex.exp (-((2 * s)⁻¹ : ℂ) * ‖x‖ ^ 2) := by
  unfold heatKernel
  push_cast
  congr 2
  field_simp

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.7b; standard): the Fourier transform of the heat
kernel, `p̂_s(ξ) = exp(-2π² s ‖ξ‖²)` (Mathlib's Gaussian Fourier transform). -/
theorem fourier_heatKernel {s : ℝ} (hs : 0 < s) (ξ : Rd d) :
    𝓕 (fun x => ((heatKernel d s x : ℝ) : ℂ)) ξ =
      Complex.exp (-(2 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2 : ℝ)) := by
  have hb : 0 < ((2 * s)⁻¹ : ℂ).re := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_re]
    positivity
  simp_rw [heatKernel_eq_cexp]
  set c : ℂ := (((2 * Real.pi * s) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)
  have hlin : 𝓕 (fun x : Rd d => c * Complex.exp (-((2 * s)⁻¹ : ℂ) * ‖x‖ ^ 2)) ξ =
      c * 𝓕 (fun x : Rd d => Complex.exp (-((2 * s)⁻¹ : ℂ) * ‖x‖ ^ 2)) ξ := by
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
    congr 1 with x
    simp only [smul_eq_mul]
    ring
  rw [hlin, fourier_gaussian_innerProductSpace hb ξ, finrank_euclideanSpace, Fintype.card_fin]
  have hne : ((2 * Real.pi * s : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi * s) ≠ 0 by positivity)
  have h2 : (Real.pi : ℂ) / (2 * (s : ℂ))⁻¹ = ((2 * Real.pi * s : ℝ) : ℂ) := by
    push_cast; field_simp
  have hc : c * ((2 * Real.pi * s : ℝ) : ℂ) ^ ((d : ℂ) / 2) = 1 := by
    simp only [c]
    rw [Complex.ofReal_cpow (by positivity), ← Complex.cpow_add _ _ hne]
    push_cast
    ring_nf
    exact Complex.cpow_zero _
  rw [h2, ← mul_assoc, hc, one_mul]
  congr 1
  push_cast
  field_simp

/-- **Subgoal** (O2.7c, bookkeeping): `p_s(x - y) = p_s(y - x)`. -/
theorem heatKernel_sub_comm (s : ℝ) (x y : Rd d) :
    heatKernel d s (x - y) = heatKernel d s (y - x) := by
  unfold heatKernel; rw [norm_sub_rev]

/-- **Subgoal** (O2.7d, bookkeeping): the heat kernel is integrable (complex form). -/
theorem integrable_heatKernel_complex {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : Rd d => ((heatKernel d s x : ℝ) : ℂ)) := by
  have hb : 0 < ((2 * s)⁻¹ : ℂ).re := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_re]
    positivity
  have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : Rd d)).const_mul
    (((2 * Real.pi * s) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)
  simp only [zero_mul, add_zero] at this
  simp_rw [heatKernel_eq_cexp]
  exact this

/-- **Subgoal** (O2.7e, bookkeeping): the heat kernel is integrable. -/
theorem integrable_heatKernel {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : Rd d => heatKernel d s x) := by
  simpa using (integrable_heatKernel_complex (d := d) hs).re

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.7f): for integrable `f`, the Fourier transform of
`P_s f = ∫ p_s(z - ·) f(z) dz` is `exp(-2π² s ‖ξ‖²) f̂(ξ)` (convolution theorem). -/
theorem fourier_heatConv {s : ℝ} (hs : 0 < s) {f : Rd d → ℝ} (hf : Integrable f) (ξ : Rd d) :
    𝓕 (fun y => ((∫ z, heatKernel d s (z - y) * f z : ℝ) : ℂ)) ξ =
      Complex.exp (-(2 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2 : ℝ)) * 𝓕 (fun x => (f x : ℂ)) ξ := by
  have hfc : Integrable (fun x => (f x : ℂ)) := hf.ofReal
  have hconv : (fun y => ((∫ z, heatKernel d s (z - y) * f z : ℝ) : ℂ)) =
      convolution (fun x => (f x : ℂ)) (fun x => ((heatKernel d s x : ℝ) : ℂ))
        (ContinuousLinearMap.mul ℂ ℂ) volume := by
    funext y
    rw [convolution_def, ← integral_complex_ofReal]
    congr 1 with z
    rw [heatKernel_sub_comm]
    simp only [ContinuousLinearMap.mul_apply']
    push_cast; ring
  rw [hconv, Real.fourier_mul_convolution_eq hfc (integrable_heatKernel_complex hs),
    fourier_heatKernel hs, mul_comm]

/-- **Subgoal** (O2.7g, bookkeeping): `∫ p_s = 1` (O2.7b at `ξ = 0`). -/
theorem integral_heatKernel {s : ℝ} (hs : 0 < s) : ∫ x : Rd d, heatKernel d s x = 1 := by
  have h := fourier_heatKernel (d := d) hs 0
  rw [Real.fourier_eq'] at h
  simp only [inner_zero_right, norm_zero] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Complex.ofReal_zero, neg_zero, Complex.exp_zero, zero_mul, one_smul] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- **Subgoal** (O2.7h, bookkeeping): `p_s ≥ 0`. -/
theorem heatKernel_nonneg (s : ℝ) (hs : 0 < s) (x : Rd d) : 0 ≤ heatKernel d s x := by
  unfold heatKernel; positivity

/-- **Subgoal** (O2.7i): `P_s f` is integrable for integrable `f` (Young, `L¹ ⋆ L¹`). -/
theorem integrable_heatConv {s : ℝ} (hs : 0 < s) {f : Rd d → ℝ} (hf : Integrable f) :
    Integrable (fun y => ∫ z, heatKernel d s (z - y) * f z) := by
  have := hf.integrable_convolution (L := ContinuousLinearMap.mul ℝ ℝ) (integrable_heatKernel hs)
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  congr 1 with z
  rw [heatKernel_sub_comm, mul_comm]

/-- **Subgoal** (O2.7j): `|P_s f| ≤ C` when `|f| ≤ C` (`∫ p_s = 1`). -/
theorem abs_heatConv_le {s : ℝ} (hs : 0 < s) {f : Rd d → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (y : Rd d) : |∫ z, heatKernel d s (z - y) * f z| ≤ C := by
  have hpi : Integrable (fun z => heatKernel d s (z - y)) :=
    (integrable_heatKernel hs).comp_sub_right y
  calc |∫ z, heatKernel d s (z - y) * f z| ≤ ∫ z, heatKernel d s (z - y) * C := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hpi.mul_const C) (Eventually.of_forall fun z => ?_)
        rw [norm_mul, Real.norm_of_nonneg (heatKernel_nonneg s hs _), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC z) (heatKernel_nonneg s hs _)
    _ = C := by
        rw [integral_mul_const, integral_sub_right_eq_self (fun z => heatKernel d s z),
          integral_heatKernel hs, one_mul]

/-- **Subgoal** (O2.7k): `P_s f ∈ L²` for bounded integrable `f` (`L¹ ∩ L^∞ ⊆ L²`). -/
theorem memLp_two_heatConv {s : ℝ} (hs : 0 < s) {f : Rd d → ℝ} (hf : Integrable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : MemLp (fun y => ∫ z, heatKernel d s (z - y) * f z) 2 volume := by
  have hi := integrable_heatConv hs hf
  rw [memLp_two_iff_integrable_sq hi.aestronglyMeasurable]
  refine (hi.norm.const_mul C).mono' (hi.aestronglyMeasurable.pow 2)
    (Eventually.of_forall fun y => ?_)
  have h1 := abs_heatConv_le hs hC y
  rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs, sq]
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.7; our own argument): for bounded integrable `f`
the `L²` Fourier transform of `P_s f` is `exp(-2π² s ‖ξ‖²) f̂(ξ)` a.e. (O2.7f and O2.4). -/
theorem fourier_L2_heatConv {s : ℝ} (hs : 0 < s) {f : Rd d → ℝ} (hf : Integrable f)
    (hg : MemLp (fun y => ∫ z, heatKernel d s (z - y) * f z) 2 volume) :
    ((𝓕 ((hg.ofReal (K := ℂ)).toLp _) : Lp ℂ 2 (volume : Measure (Rd d))) : Rd d → ℂ)
      =ᵐ[volume] fun ξ => Complex.exp (-(2 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2 : ℝ)) *
        𝓕 (fun x => (f x : ℂ)) ξ := by
  have := fourier_ae_eq_L2 (integrable_heatConv hs hf).ofReal (hg.ofReal (K := ℂ))
  filter_upwards [this] with ξ hξ
  exact hξ.symm.trans (fourier_heatConv hs hf ξ)

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.8; Plancherel): for real `f, g ∈ L²`,
`∫ conj(f̂) ĝ = ∫ f g` with the `L²` Fourier transform. -/
theorem integral_conj_fourier_mul_fourier {f g : Rd d → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    ∫ ξ, (starRingEnd ℂ) ((𝓕 ((hf.ofReal (K := ℂ)).toLp _) : Lp ℂ 2 (volume : Measure (Rd d))) ξ)
      * (𝓕 ((hg.ofReal (K := ℂ)).toLp _) : Lp ℂ 2 (volume : Measure (Rd d))) ξ =
      ((∫ x, f x * g x : ℝ) : ℂ) := by
  have h1 := Lp.inner_fourier_eq ((hf.ofReal (K := ℂ)).toLp _) ((hg.ofReal (K := ℂ)).toLp _)
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at h1
  simp only [RCLike.inner_apply] at h1
  have e1 : ∫ ξ, (starRingEnd ℂ) ((𝓕 ((hf.ofReal (K := ℂ)).toLp _) :
      Lp ℂ 2 (volume : Measure (Rd d))) ξ) *
      (𝓕 ((hg.ofReal (K := ℂ)).toLp _) : Lp ℂ 2 (volume : Measure (Rd d))) ξ =
      ∫ ξ, (𝓕 ((hg.ofReal (K := ℂ)).toLp _) : Lp ℂ 2 (volume : Measure (Rd d))) ξ *
      (starRingEnd ℂ) ((𝓕 ((hf.ofReal (K := ℂ)).toLp _) : Lp ℂ 2 (volume : Measure (Rd d))) ξ) :=
    integral_congr_ae (Eventually.of_forall fun ξ => mul_comm _ _)
  rw [e1, h1, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [(hf.ofReal (K := ℂ)).coeFn_toLp, (hg.ofReal (K := ℂ)).coeFn_toLp] with x h1 h2
  rw [h1, h2]
  simp only [RCLike.conj_ofReal]
  push_cast
  exact mul_comm _ _

/-- **Subgoal** (O2.9a, bookkeeping): `conj(F) G ∈ L¹` for `F, G ∈ L²`. -/
theorem integrable_conj_mul_L2 (F G : Lp ℂ 2 (volume : Measure (Rd d))) :
    Integrable (fun ξ => (starRingEnd ℂ) (F ξ) * G ξ) := by
  refine (L2.integrable_inner (𝕜 := ℂ) F G).congr (Eventually.of_forall fun ξ => ?_)
  simp only [RCLike.inner_apply]
  ring

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.9; our own argument): the Fourier form of the
Dirichlet form, `½ ∫ ⟪W, V⟫ + ∫ w v = ∫ (1 + 2π² ‖ξ‖²) conj(ŵ) v̂` for `w, v ∈ W^{1,2}`.

Sketch: `∫ ⟪W, V⟫ = Σ_i ∫ W_i V_i`; by Plancherel (O2.8) and O2.5,
`∫ W_i V_i = ∫ conj(2πi ξ_i ŵ) 2πi ξ_i v̂ = ∫ 4π² ξ_i² conj(ŵ) v̂`; sum over `i`. -/
theorem energy_pair_fourier {w v : Rd d → ℝ} {W V : Rd d → Rd d} (hW : IsWeakGradient w W)
    (hV : IsWeakGradient v V) (hw : MemLp w 2 volume) (hW2 : MemLp W 2 volume)
    (hv : MemLp v 2 volume) (hV2 : MemLp V 2 volume) :
    (((2⁻¹ * ∫ x, ⟪W x, V x⟫) + ∫ x, w x * v x : ℝ) : ℂ) =
      ∫ ξ, ((1 + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
        ((starRingEnd ℂ) ((𝓕 ((hw.ofReal (K := ℂ)).toLp _) :
          Lp ℂ 2 (volume : Measure (Rd d))) ξ) *
          (𝓕 ((hv.ofReal (K := ℂ)).toLp _) : Lp ℂ 2 (volume : Measure (Rd d))) ξ) := by
  set wh : Lp ℂ 2 (volume : Measure (Rd d)) := 𝓕 ((hw.ofReal (K := ℂ)).toLp _)
  set vh : Lp ℂ 2 (volume : Measure (Rd d)) := 𝓕 ((hv.ofReal (K := ℂ)).toLp _)
  set A : Rd d → ℂ := fun ξ => (starRingEnd ℂ) (wh ξ) * vh ξ with hA
  have hAi : Integrable A := integrable_conj_mul_L2 wh vh
  have hWi : ∀ i, MemLp (fun x => Rd.coord i (W x)) 2 volume := fun i =>
    hW2.inner_const (Rd.basisVec i)
  have hVi : ∀ i, MemLp (fun x => Rd.coord i (V x)) 2 volume := fun i =>
    hV2.inner_const (Rd.basisVec i)
  -- each coordinate: `∫ W_i V_i = ∫ 4π² ξ_i² conj(wh) vh`
  have hcoord : ∀ i, (∫ ξ, ((4 * Real.pi ^ 2 * Rd.coord i ξ ^ 2 : ℝ) : ℂ) * A ξ) =
      ((∫ x, Rd.coord i (W x) * Rd.coord i (V x) : ℝ) : ℂ) ∧
      Integrable (fun ξ => ((4 * Real.pi ^ 2 * Rd.coord i ξ ^ 2 : ℝ) : ℂ) * A ξ) := by
    intro i
    have h1 := fourier_isWeakDerivative (hW i) hw (hWi i)
    have h2 := fourier_isWeakDerivative (hV i) hv (hVi i)
    have hae : (fun ξ => (starRingEnd ℂ) ((𝓕 (((hWi i).ofReal (K := ℂ)).toLp _) :
        Lp ℂ 2 (volume : Measure (Rd d))) ξ) * (𝓕 (((hVi i).ofReal (K := ℂ)).toLp _) :
        Lp ℂ 2 (volume : Measure (Rd d))) ξ) =ᵐ[volume]
        fun ξ => ((4 * Real.pi ^ 2 * Rd.coord i ξ ^ 2 : ℝ) : ℂ) * A ξ := by
      filter_upwards [h1, h2] with ξ e1 e2
      rw [e1, e2, hA]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    refine ⟨?_, (integrable_conj_mul_L2 _ _).congr hae⟩
    rw [← integral_conj_fourier_mul_fourier (hWi i) (hVi i)]
    exact (integral_congr_ae hae).symm
  -- `∫ ⟪W, V⟫ = Σ_i ∫ W_i V_i`
  have hsum : ∫ x, ⟪W x, V x⟫ = ∑ i, ∫ x, Rd.coord i (W x) * Rd.coord i (V x) := by
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        Integrable (fun x => Rd.coord i (W x) * Rd.coord i (V x)) volume :=
      fun i _ => (hWi i).integrable_mul (hVi i)
    rw [← integral_finsetSum _ hint]
    congr 1 with x
    simp [Rd.coord, Rd.basisVec, PiLp.inner_apply, mul_comm]
  have hwv := integral_conj_fourier_mul_fourier hw hv
  -- assemble
  have hnorm : ∀ ξ : Rd d, ‖ξ‖ ^ 2 = ∑ i, Rd.coord i ξ ^ 2 := fun ξ => by
    simp [EuclideanSpace.norm_sq_eq, Rd.coord, Rd.basisVec, EuclideanSpace.inner_single_right]
  have hR : (fun ξ => ((1 + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * A ξ) =
      fun ξ => A ξ + 2⁻¹ * ∑ i, ((4 * Real.pi ^ 2 * Rd.coord i ξ ^ 2 : ℝ) : ℂ) * A ξ := by
    funext ξ
    rw [hnorm ξ, ← Finset.sum_mul, ← Complex.ofReal_sum]
    rw [← Finset.mul_sum]
    push_cast
    ring
  rw [hR, integral_add hAi ((integrable_finsetSum _ fun i _ => (hcoord i).2).const_mul _),
    integral_const_mul, integral_finsetSum _ fun i _ => (hcoord i).2, hsum]
  simp only [fun i => (hcoord i).1]
  push_cast
  rw [hwv]
  ring

/-- **Subgoal** (O2.10a, bookkeeping): for continuous compactly supported `f`, `f ∈ L¹` and
`P_s f ∈ L²` (O2.7k). -/
theorem heatConv_facts_of_compact {s : ℝ} (hs : 0 < s) {f : Rd d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    Integrable f ∧ MemLp (fun y => ∫ z, heatKernel d s (z - y) * f z) 2 volume := by
  have hi := hf.integrable_of_hasCompactSupport (μ := volume) hfc
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  exact ⟨hi, memLp_two_heatConv hs hi (C := C) fun x => by simpa using hC x⟩

/-- **Subgoal** (O2.10b, bookkeeping): `(Σ_j c_j e_j)_i = c_i`. -/
theorem coord_sum_smul_basisVec (c : Fin d → ℝ) (i : Fin d) :
    Rd.coord i (∑ j, c j • Rd.basisVec j) = c i := by
  simp [Rd.coord, Rd.basisVec, sum_inner, inner_smul_left, EuclideanSpace.inner_single_right]

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.10; our own argument): for smooth compactly
supported `φ`, `P_s φ` has weak gradient `P_s ∇φ`.

Sketch: in Fourier variables (O2.7) `(P_s ∂_i φ)^ = e^{-2π² s|ξ|²} 2πi ξ_i φ̂ = 2πi ξ_i (P_s φ)^`,
so O2.6 applies. -/
theorem isWeakGradient_heatConv {s : ℝ} (hs : 0 < s) {φ : Rd d → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    IsWeakGradient (fun y => ∫ z, heatKernel d s (z - y) * φ z)
      (fun y => ∑ i, (∫ z, heatKernel d s (z - y) * fderiv ℝ φ z (Rd.basisVec i)) •
        Rd.basisVec i) := by
  intro i
  simp only [coord_sum_smul_basisVec]
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hdc : Continuous fun z => fderiv ℝ φ z (Rd.basisVec i) :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdcs : HasCompactSupport fun z => fderiv ℝ φ z (Rd.basisVec i) :=
    (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Rd d →L[ℝ] ℝ => L (Rd.basisVec i)) (by simp)
  obtain ⟨hi0, hm0⟩ := heatConv_facts_of_compact hs hφ.continuous hφc
  obtain ⟨hi1, hm1⟩ := heatConv_facts_of_compact hs hdc hdcs
  refine isWeakDerivative_of_fourier hm0 hm1 ?_
  have e0 := fourier_L2_heatConv hs hi0 hm0
  have e1 := fourier_L2_heatConv hs hi1 hm1
  filter_upwards [e0, e1] with ξ h0 h1
  rw [h0, h1]
  have hS := theorem_2_6.fourier_fderiv_basisVec i (hφc.toSchwartzMap hφ) ξ
  have hcoe : ((hφc.toSchwartzMap hφ : SchwartzMap (Rd d) ℝ) : Rd d → ℝ) = φ := rfl
  rw [hcoe] at hS
  rw [hS]
  ring

/-- **Subgoal** (O2.11a): for smooth compactly supported `φ` and `F ∈ L²`,
`(1 + 2π²|ξ|²) conj(F) φ̂ ∈ L¹` (the weighted `φ̂` is Schwartz). -/
theorem integrable_weight_conj_mul_fourier {φ : Rd d → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ)
    (F : Lp ℂ 2 (volume : Measure (Rd d))) :
    Integrable (fun ξ => ((1 + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
      ((starRingEnd ℂ) (F ξ) * 𝓕 (fun x => (φ x : ℂ)) ξ)) := by
  let φc : SchwartzMap (Rd d) ℂ :=
    (hφc.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hφ)
  have hcoe : (φc : Rd d → ℂ) = fun x => (φ x : ℂ) := rfl
  have ht : (fun ξ : Rd d => (1 + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)).HasTemperateGrowth := by
    fun_prop
  set ψ : SchwartzMap (Rd d) ℂ := SchwartzMap.smulLeftCLM ℂ
    (fun ξ : Rd d => (1 + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) (𝓕 φc)
  have hψ : ∀ ξ, ψ ξ = ((1 + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 (fun x => (φ x : ℂ)) ξ := by
    intro ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply ht, SchwartzMap.fourier_coe, hcoe,
      Complex.real_smul]
  refine (integrable_conj_mul_L2 F (ψ.toLp 2)).congr ?_
  filter_upwards [ψ.coeFn_toLp 2 (volume : Measure (Rd d))] with ξ h
  rw [h, hψ]
  ring

/-- **Subgoal** (O2.11b): `∫ w φ = ∫ conj(ŵ) φ̂` for `w ∈ L²` and continuous compactly supported
`φ` (O2.8, O2.4). -/
theorem integral_mul_eq_fourier_of_compact {w : Rd d → ℝ} (hw : MemLp w 2 volume)
    {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ((∫ x, w x * φ x : ℝ) : ℂ) = ∫ ξ, (starRingEnd ℂ) ((𝓕 ((hw.ofReal (K := ℂ)).toLp _) :
      Lp ℂ 2 (volume : Measure (Rd d))) ξ) * 𝓕 (fun x => (φ x : ℂ)) ξ := by
  have hi := hφ.integrable_of_hasCompactSupport (μ := volume) hφc
  have h2 : MemLp φ 2 volume := hφ.memLp_of_hasCompactSupport hφc
  rw [← integral_conj_fourier_mul_fourier hw h2]
  refine integral_congr_ae ?_
  filter_upwards [fourier_ae_eq_L2 hi.ofReal (h2.ofReal (K := ℂ))] with ξ h
  rw [← h]
  rfl

/-- **Subgoal** (O2.11c): `∫ w P_s φ = ∫ e^{-2π² s|ξ|²} conj(ŵ) φ̂` (O2.8, O2.7). -/
theorem integral_mul_heatConv_eq_fourier {w : Rd d → ℝ} (hw : MemLp w 2 volume) {s : ℝ}
    (hs : 0 < s) {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ((∫ x, w x * ∫ z, heatKernel d s (z - x) * φ z : ℝ) : ℂ) =
      ∫ ξ, ((Real.exp (-(2 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2)) : ℝ) : ℂ) *
        ((starRingEnd ℂ) ((𝓕 ((hw.ofReal (K := ℂ)).toLp _) :
          Lp ℂ 2 (volume : Measure (Rd d))) ξ) * 𝓕 (fun x => (φ x : ℂ)) ξ) := by
  obtain ⟨hi, hm⟩ := heatConv_facts_of_compact hs hφ hφc
  rw [← integral_conj_fourier_mul_fourier hw hm]
  refine integral_congr_ae ?_
  filter_upwards [fourier_L2_heatConv hs hi hm] with ξ h
  rw [h, Complex.ofReal_exp]
  push_cast
  ring

/-- **Subgoal** (O2.11d, calculus): `∫_0^t a e^{-s a} ds = 1 - e^{-t a}`. -/
theorem integral_Ioc_mul_exp_neg {a t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Ioc 0 t, a * Real.exp (-(s * a)) = 1 - Real.exp (-(t * a)) := by
  rw [← intervalIntegral.integral_of_le ht]
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => -Real.exp (-(s * a)))
      (a * Real.exp (-(s * a))) s := by
    intro s _
    have h1 : HasDerivAt (fun s => -(s * a)) (-a) s := by
      simpa using ((hasDerivAt_id' s).mul_const a).fun_neg
    have h2 := h1.exp.neg
    convert h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [zero_mul, neg_zero, Real.exp_zero]
  ring

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.11; our own argument): for the obstacle minimizer
`w` and smooth compactly supported `φ ≥ 0`, `∫ w (φ - e^{-t} P_t φ) ≥ 0`.

Sketch (with `a(ξ) = 1 + 2π²|ξ|²`, `B = conj(ŵ) φ̂`): for `s > 0`, O2.1 applied to
`v = P_s φ ≥ 0` (weak gradient `P_s ∇φ`, O2.10) gives `E(s) = 𝓔_1(w, P_s φ) ≥ 0`, and
`E(s) = ∫ a e^{-2π² s|ξ|²} B` (O2.9, O2.7). The left side is `∫ (1 - e^{-t a}) B`
(O2.11b, O2.11c) `= ∫_ξ ∫_0^t a e^{-s a} B ds` (O2.11d) `= ∫_0^t e^{-s} E(s) ds ≥ 0` (Fubini,
dominated by `a |B| ∈ L¹`, O2.11a). -/
theorem minimizer_integral_sub_heatConv_nonneg {U : Set (Rd d)} {w : Rd d → ℝ}
    {W : Rd d → Rd d} (hW : IsWeakGradient w W) (hw : ∀ᵐ x ∂volume.restrict U, 1 ≤ w x)
    (hmin : ∀ w' W', IsWeakGradient w' W' → (∀ᵐ x ∂volume.restrict U, 1 ≤ w' x) →
      energyOne w W ≤ energyOne w' W') (hE : energyOne w W < ⊤) {t : ℝ} (ht : 0 < t)
    {φ : Rd d → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ x, 0 ≤ φ x) :
    0 ≤ ∫ x, w x * (φ x - Real.exp (-t) * ∫ z, heatKernel d t (z - x) * φ z) := by
  obtain ⟨hw2, hW2⟩ := memLp_two_pair_of_energyOne hW hE
  set wh : Lp ℂ 2 (volume : Measure (Rd d)) := 𝓕 ((hw2.ofReal (K := ℂ)).toLp _)
  set a : Rd d → ℝ := fun ξ => 1 + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 with ha
  set B : Rd d → ℂ := fun ξ => (starRingEnd ℂ) (wh ξ) * 𝓕 (fun x => (φ x : ℂ)) ξ with hB
  have hBi : Integrable B := by
    obtain ⟨hi, -⟩ := heatConv_facts_of_compact zero_lt_one hφ.continuous hφc
    have h2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
    refine (integrable_conj_mul_L2 wh (𝓕 ((h2.ofReal (K := ℂ)).toLp _))).congr ?_
    filter_upwards [fourier_ae_eq_L2 hi.ofReal (h2.ofReal (K := ℂ))] with ξ h
    rw [hB]
    simp only
    rw [← h]
    rfl
  have haBi : Integrable (fun ξ => ((a ξ : ℝ) : ℂ) * B ξ) :=
    integrable_weight_conj_mul_fourier hφ hφc wh
  have ha0 : ∀ ξ, 0 ≤ a ξ := fun ξ => by positivity
  -- Step 1: for `s > 0`, `E(s) = 𝓔_1(w, P_s φ) ≥ 0` (O2.1, O2.10).
  set G : ℝ → Rd d → Rd d := fun s y => ∑ i,
    (∫ z, heatKernel d s (z - y) * fderiv ℝ φ z (Rd.basisVec i)) • Rd.basisVec i
  set E : ℝ → ℝ := fun s => 2⁻¹ * (∫ x, ⟪W x, G s x⟫) +
    ∫ x, w x * ∫ z, heatKernel d s (z - x) * φ z
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hG2 : ∀ s, 0 < s → MemLp (G s) 2 volume := by
    intro s hs
    refine memLp_finsetSum (Finset.univ) (f := fun i y =>
      (∫ z, heatKernel d s (z - y) * fderiv ℝ φ z (Rd.basisVec i)) • Rd.basisVec i)
      fun i _ => ?_
    have hdc : Continuous fun z => fderiv ℝ φ z (Rd.basisVec i) :=
      (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdcs : HasCompactSupport fun z => fderiv ℝ φ z (Rd.basisVec i) :=
      (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Rd d →L[ℝ] ℝ => L (Rd.basisVec i))
        (by simp)
    have hm : MemLp (fun y => ∫ z, heatKernel d s (z - y) * fderiv ℝ φ z (Rd.basisVec i)) 2
        volume := (heatConv_facts_of_compact hs hdc hdcs).2
    exact (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Rd.basisVec i)).comp_memLp' hm
  have hE0 : ∀ s, 0 < s → 0 ≤ E s := by
    intro s hs
    refine minimizer_variational hW hw hmin hE (isWeakGradient_heatConv hs hφ hφc)
      (heatConv_facts_of_compact hs hφ.continuous hφc).2 (hG2 s hs)
      (Eventually.of_forall fun y => integral_nonneg fun z =>
        mul_nonneg (heatKernel_nonneg s hs _) (hφ0 z))
  -- Step 2: `E(s) = ∫ a e^{-2π² s |ξ|²} B` (O2.9, O2.7).
  have hEf : ∀ s, 0 < s → ((E s : ℝ) : ℂ) =
      ∫ ξ, ((a ξ * Real.exp (-(2 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * B ξ := by
    intro s hs
    obtain ⟨hi, hm⟩ := heatConv_facts_of_compact hs hφ.continuous hφc
    rw [energy_pair_fourier hW (isWeakGradient_heatConv hs hφ hφc) hw2 hW2 hm (hG2 s hs)]
    refine integral_congr_ae ?_
    filter_upwards [fourier_L2_heatConv hs hi hm] with ξ h
    rw [h]
    simp only [hB, ha, Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast
    ring
  -- the identity `e^{-s} e^{-2π² s |ξ|²} = e^{-s a(ξ)}`
  have hexp : ∀ s ξ, Real.exp (-(s * a ξ)) =
      Real.exp (-s) * Real.exp (-(2 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2)) := by
    intro s ξ
    rw [← Real.exp_add]
    congr 1
    simp only [ha]
    ring
  -- Step 3: the left side in Fourier variables, `∫ (1 - e^{-t a}) B`.
  obtain ⟨-, hmt⟩ := heatConv_facts_of_compact ht hφ.continuous hφc
  have h2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hLHS : ((∫ x, w x * (φ x - Real.exp (-t) * ∫ z, heatKernel d t (z - x) * φ z) : ℝ) :
      ℂ) = ∫ ξ, ((1 - Real.exp (-(t * a ξ)) : ℝ) : ℂ) * B ξ := by
    have i1 : Integrable (fun x => w x * φ x) := hw2.integrable_mul h2
    have i2 : Integrable (fun x => w x * ∫ z, heatKernel d t (z - x) * φ z) :=
      hw2.integrable_mul hmt
    have e : (fun x => w x * (φ x - Real.exp (-t) * ∫ z, heatKernel d t (z - x) * φ z)) =
        fun x => w x * φ x - Real.exp (-t) * (w x * ∫ z, heatKernel d t (z - x) * φ z) := by
      funext x; ring
    have i3 : Integrable (fun ξ => ((Real.exp (-(2 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) *
        B ξ) := by
      refine hBi.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun ξ => ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have : 0 ≤ 2 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 := by positivity
      linarith
    rw [e, integral_sub i1 (i2.const_mul _), integral_const_mul]
    push_cast
    rw [integral_mul_eq_fourier_of_compact hw2 hφ.continuous hφc,
      integral_mul_heatConv_eq_fourier hw2 ht hφ.continuous hφc, ← integral_const_mul,
      ← integral_sub hBi (i3.const_mul _)]
    congr 1 with ξ
    have hc := congrArg (fun r : ℝ => (r : ℂ)) (hexp t ξ)
    push_cast at hc ⊢
    rw [hc]
    ring
  -- Step 4: Fubini in `(ξ, s) ∈ ℝ^d × (0, t]`.
  set f : Rd d → ℝ → ℂ := fun ξ s => ((a ξ * Real.exp (-(s * a ξ)) : ℝ) : ℂ) * B ξ with hf
  have hfi : Integrable (Function.uncurry f) (volume.prod (volume.restrict (Ioc 0 t))) := by
    have hc : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc 0 t)) :=
      integrable_const _
    refine Integrable.mono' (haBi.norm.mul_prod hc) ?_ ?_
    · refine AEStronglyMeasurable.mul ?_ hBi.aestronglyMeasurable.comp_fst
      refine Continuous.aestronglyMeasurable ?_
      simp only [ha]
      fun_prop
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (μ := volume) measurableSet_Ioc)] with p hp
      obtain ⟨ξ, s⟩ := p
      simp only [Function.uncurry, hf, norm_mul, Complex.norm_real, mul_one]
      gcongr
      rw [Real.norm_of_nonneg (ha0 ξ), Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_of_le_one_right (ha0 ξ) ?_
      rw [Real.exp_le_one_iff]
      have : 0 ≤ s * a ξ := mul_nonneg hp.1.le (ha0 ξ)
      linarith
  have hin : ∀ ξ, ∫ s in Ioc 0 t, f ξ s = ((1 - Real.exp (-(t * a ξ)) : ℝ) : ℂ) * B ξ := by
    intro ξ
    simp only [hf]
    rw [integral_mul_const, integral_complex_ofReal, integral_Ioc_mul_exp_neg ht.le]
  have hout : ∀ s ∈ Ioc 0 t, ∫ ξ, f ξ s = ((Real.exp (-s) * E s : ℝ) : ℂ) := by
    intro s hs
    rw [Complex.ofReal_mul, hEf s hs.1, ← integral_const_mul]
    congr 1 with ξ
    simp only [hf]
    rw [hexp s ξ]
    push_cast
    ring
  have key : ((∫ x, w x * (φ x - Real.exp (-t) * ∫ z, heatKernel d t (z - x) * φ z) : ℝ) :
      ℂ) = ((∫ s in Ioc 0 t, Real.exp (-s) * E s : ℝ) : ℂ) := by
    rw [hLHS, ← integral_complex_ofReal,
      integral_congr_ae (Eventually.of_forall fun ξ => (hin ξ).symm),
      integral_integral_swap hfi]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => hout s hs
  rw [Complex.ofReal_injective key]
  exact setIntegral_nonneg measurableSet_Ioc fun s hs =>
    mul_nonneg (Real.exp_pos _).le (hE0 s hs.1)

/-- **Subgoal** (O2.12a): `P_s` is an `L²` contraction on continuous compactly supported
functions (Plancherel, O2.7, `|e^{-2π² s|ξ|²}| ≤ 1`). -/
theorem norm_toLp_heatConv_le {s : ℝ} (hs : 0 < s) {φ : Rd d → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ)
    (hm : MemLp (fun y => ∫ z, heatKernel d s (z - y) * φ z) 2 volume) (h2 : MemLp φ 2 volume) :
    ‖(hm.ofReal (K := ℂ)).toLp _‖ ≤ ‖(h2.ofReal (K := ℂ)).toLp _‖ := by
  have hi := hφ.integrable_of_hasCompactSupport (μ := volume) hφc
  rw [← Lp.norm_fourier_eq, ← Lp.norm_fourier_eq ((h2.ofReal (K := ℂ)).toLp _)]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [fourier_L2_heatConv hs hi hm, fourier_ae_eq_L2 hi.ofReal (h2.ofReal (K := ℂ))]
    with ξ e1 e2
  rw [e1, ← e2, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have : 0 ≤ 2 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2 := by positivity
  linarith

/-- **Subgoal** (O2.12b): Cauchy–Schwarz, `|∫ f g| ≤ ‖f‖₂ ‖g‖₂`. -/
theorem abs_integral_mul_le_norm_toLp {f g : Rd d → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    |∫ x, f x * g x| ≤ ‖(hf.ofReal (K := ℂ)).toLp _‖ * ‖(hg.ofReal (K := ℂ)).toLp _‖ := by
  have h1 : @inner ℂ _ _ ((hf.ofReal (K := ℂ)).toLp _) ((hg.ofReal (K := ℂ)).toLp _) =
      ((∫ x, f x * g x : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [(hf.ofReal (K := ℂ)).coeFn_toLp, (hg.ofReal (K := ℂ)).coeFn_toLp]
      with x h1 h2
    rw [h1, h2, RCLike.inner_apply]
    simp only [RCLike.conj_ofReal]
    push_cast
    exact mul_comm _ _
  have := norm_inner_le_norm (𝕜 := ℂ) ((hf.ofReal (K := ℂ)).toLp _)
    ((hg.ofReal (K := ℂ)).toLp _)
  rwa [h1, Complex.norm_real, Real.norm_eq_abs] at this

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.12; our own argument): the obstacle minimizer is
`≥ 0` a.e.

Sketch: by O2.11, `∫ w φ ≥ e^{-t} ∫ w P_t φ ≥ -e^{-t} ‖w‖₂ ‖φ‖₂` (O2.12a, O2.12b) for every
`t > 0`; let `t → ∞` and apply O2.3. -/
theorem minimizer_ae_nonneg {U : Set (Rd d)} {w : Rd d → ℝ} {W : Rd d → Rd d}
    (hW : IsWeakGradient w W) (hw : ∀ᵐ x ∂volume.restrict U, 1 ≤ w x)
    (hmin : ∀ w' W', IsWeakGradient w' W' → (∀ᵐ x ∂volume.restrict U, 1 ≤ w' x) →
      energyOne w W ≤ energyOne w' W') (hE : energyOne w W < ⊤) :
    0 ≤ᵐ[volume] w := by
  obtain ⟨hw2, -⟩ := memLp_two_pair_of_energyOne hW hE
  refine ae_nonneg_of_integral_mul_nonneg hw2 fun φ hφ hφc hφ0 => ?_
  have h2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  set M := ‖(hw2.ofReal (K := ℂ)).toLp _‖ * ‖(h2.ofReal (K := ℂ)).toLp _‖
  -- `∫ w φ ≥ e^{-t} ∫ w P_t φ ≥ -e^{-t} M` for every `t > 0`
  have hlow : ∀ t : ℝ, 0 < t → -(Real.exp (-t) * M) ≤ ∫ x, w x * φ x := by
    intro t ht
    obtain ⟨-, hm⟩ := heatConv_facts_of_compact ht hφ.continuous hφc
    have hkey := minimizer_integral_sub_heatConv_nonneg hW hw hmin hE ht hφ hφc hφ0
    have i1 : Integrable (fun x => w x * φ x) := hw2.integrable_mul h2
    have i2 : Integrable (fun x => w x * ∫ z, heatKernel d t (z - x) * φ z) :=
      hw2.integrable_mul hm
    have e : ∫ x, w x * (φ x - Real.exp (-t) * ∫ z, heatKernel d t (z - x) * φ z) =
        (∫ x, w x * φ x) - Real.exp (-t) * ∫ x, w x * ∫ z, heatKernel d t (z - x) * φ z := by
      rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
      congr 1 with x; ring
    have hb := (abs_integral_mul_le_norm_toLp hw2 hm).trans
      (mul_le_mul_of_nonneg_left (norm_toLp_heatConv_le ht hφ.continuous hφc hm h2)
        (norm_nonneg _))
    rw [e] at hkey
    have := neg_abs_le (∫ x, w x * ∫ z, heatKernel d t (z - x) * φ z)
    have hpos := Real.exp_pos (-t)
    nlinarith
  -- let `t → ∞`
  have hlim : Tendsto (fun t : ℝ => -(Real.exp (-t) * M)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const M).neg
    simpa using this
  exact le_of_tendsto hlim ((eventually_gt_atTop (0 : ℝ)).mono hlow)

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.13a): the heat kernel is in `L²`
(bounded by `(2πs)^{-d/2}` and integrable, O2.7e). -/
theorem memLp_two_heatKernel {s : ℝ} (hs : 0 < s) :
    MemLp (fun x : Rd d => heatKernel d s x) 2 volume := by
  have hi := integrable_heatKernel (d := d) hs
  have hc : Continuous (fun x : Rd d => heatKernel d s x) := by
    unfold heatKernel; fun_prop
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  refine (hi.const_mul ((2 * Real.pi * s) ^ (-(d : ℝ) / 2))).mono'
    (hc.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have h0 := heatKernel_nonneg (d := d) s hs x
  have hle : heatKernel d s x ≤ (2 * Real.pi * s) ^ (-(d : ℝ) / 2) := by
    unfold heatKernel
    have : Real.exp (-‖x‖ ^ 2 / (2 * s)) ≤ 1 := Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖x‖]) (by linarith))
    have : 0 ≤ (2 * Real.pi * s) ^ (-(d : ℝ) / 2) := by positivity
    nlinarith
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.13b): for `w ∈ L²`, `z ↦ p_s(z - y) w(z)` is
integrable (Cauchy–Schwarz with O2.13a translated by `y`). -/
theorem integrable_heatKernel_mul_of_memLp {s : ℝ} (hs : 0 < s) {w : Rd d → ℝ}
    (hw : MemLp w 2 volume) (y : Rd d) :
    Integrable (fun z => heatKernel d s (z - y) * w z) := by
  have hk : MemLp (fun z : Rd d => heatKernel d s (z - y)) 2 volume :=
    (memLp_two_heatKernel (d := d) hs).comp_measurePreserving
      (measurePreserving_sub_right volume y)
  exact hk.integrable_mul hw

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.13c): `P_s` maps `L²` into `L²` (Young's inequality
`‖p_s ⋆ w‖₂ ≤ ‖p_s‖₁ ‖w‖₂`, `lintegral_rpow_conv_le` with `q = 2`, `∫ p_s = 1`). -/
theorem memLp_two_heatConv_of_memLp {s : ℝ} (hs : 0 < s) {w : Rd d → ℝ}
    (hw : MemLp w 2 volume) :
    MemLp (fun y => ∫ z, heatKernel d s (z - y) * w z) 2 volume := by
  have hkint := integrable_heatKernel (d := d) hs
  have heq : (fun y => ∫ z, heatKernel d s (z - y) * w z) =
      MeasureTheory.convolution w (fun x => heatKernel d s x)
        (ContinuousLinearMap.mul ℝ ℝ).flip volume := by
    funext y
    simp only [convolution_def, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
    congr 1 with z
    rw [heatKernel_sub_comm]
  have hm : AEStronglyMeasurable (fun y => ∫ z, heatKernel d s (z - y) * w z) volume := by
    rw [heq]; exact hw.aestronglyMeasurable.convolution _ hkint.aestronglyMeasurable
  set K : Rd d → ℝ≥0∞ := fun z => ‖heatKernel d s z‖ₑ with hKdef
  set F : Rd d → ℝ≥0∞ := fun y => ‖w y‖ₑ with hFdef
  have hKm : AEMeasurable K := hkint.aestronglyMeasurable.enorm
  have hFm : AEMeasurable F := hw.aestronglyMeasurable.enorm
  have hpt : ∀ y, ‖∫ z, heatKernel d s (z - y) * w z‖ₑ ≤ ∫⁻ z, K (y - z) * F z := by
    intro y
    refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun z => ?_)
    rw [enorm_mul, heatKernel_sub_comm]
  have hK : ∫⁻ z, K z < ⊤ := hkint.hasFiniteIntegral
  have hF : ∫⁻ y, F y ^ (2 : ℝ) < ⊤ := by
    simpa using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num)
      (by norm_num) hw.eLpNorm_lt_top
  have hY := BesselSpace.young.lintegral_rpow_conv_le (d := d) (q := 2) (by norm_num) hKm hFm
  rw [memLp_iff]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lt_of_le_of_lt ?_ (lt_of_le_of_lt hY
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK.ne) hF))).ne
  simp only [ENNReal.toReal_ofNat]
  exact lintegral_mono fun y => ENNReal.rpow_le_rpow (hpt y) (by norm_num)

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.13d): integrability on `ℝ^d × ℝ^d` of
`(x, z) ↦ w(x) p_s(z - x) φ(z)` for `w ∈ L²` and continuous compactly supported `φ`
(Tonelli: the iterated integral of the absolute value is `∫ |w| P_s|φ| ≤ ‖w‖₂ ‖P_s|φ|‖₂`). -/
theorem integrable_prod_heatKernel {s : ℝ} (hs : 0 < s) {w : Rd d → ℝ}
    (hw : MemLp w 2 volume) {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun q : Rd d × Rd d => w q.1 * (heatKernel d s (q.2 - q.1) * φ q.2))
      (volume.prod volume) := by
  have hkc : Continuous (fun x : Rd d => heatKernel d s x) := by
    unfold heatKernel; fun_prop
  have hmeas : AEStronglyMeasurable
      (fun q : Rd d × Rd d => w q.1 * (heatKernel d s (q.2 - q.1) * φ q.2))
      (volume.prod volume) :=
    (hw.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume))).mul
      (Continuous.aestronglyMeasurable (by fun_prop :
        Continuous fun q : Rd d × Rd d => heatKernel d s (q.2 - q.1) * φ q.2))
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  have hint : ∀ x : Rd d, Integrable (fun z => heatKernel d s (z - x) * φ z) := fun x =>
    ((integrable_heatKernel (d := d) hs).comp_sub_right x).mul_bdd
      hφ.aestronglyMeasurable (Eventually.of_forall hC)
  rw [integrable_prod_iff hmeas]
  refine ⟨Eventually.of_forall fun x => (hint x).const_mul (w x), ?_⟩
  obtain ⟨-, hP⟩ := heatConv_facts_of_compact (d := d) hs (f := fun z => |φ z|)
    hφ.abs hφc.abs
  refine (hw.integrable_mul hP).norm.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
  have h1 : (∫ z, heatKernel d s (z - x) * |φ z|) = ∫ z, |heatKernel d s (z - x)| * |φ z| :=
    integral_congr_ae (Eventually.of_forall fun z => by
      simp [abs_of_nonneg (heatKernel_nonneg s hs (z - x))])
  rw [h1, abs_of_nonneg (integral_nonneg fun z => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
  exact (integral_const_mul _ _).symm

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.13; symmetry of `P_s`): for `w ∈ L²` and
continuous compactly supported `φ`, `∫ w P_s φ = ∫ (P_s w) φ` (Fubini, O2.13d, and
`p_s(z - x) = p_s(x - z)`, O2.7c). -/
theorem integral_mul_heatConv_comm {s : ℝ} (hs : 0 < s) {w : Rd d → ℝ}
    (hw : MemLp w 2 volume) {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∫ x, w x * ∫ z, heatKernel d s (z - x) * φ z =
      ∫ y, (∫ z, heatKernel d s (z - y) * w z) * φ y := by
  have hI := integrable_prod_heatKernel hs hw hφ hφc
  calc ∫ x, w x * ∫ z, heatKernel d s (z - x) * φ z
      = ∫ x, ∫ z, w x * (heatKernel d s (z - x) * φ z) := by
        congr 1 with x; rw [integral_const_mul]
    _ = ∫ z, ∫ x, w x * (heatKernel d s (z - x) * φ z) := integral_integral_swap hI
    _ = ∫ y, (∫ z, heatKernel d s (z - y) * w z) * φ y := by
        congr 1 with y
        rw [← integral_mul_const]
        congr 1 with z
        rw [heatKernel_sub_comm]; ring

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.14; real supermedian inequality): the obstacle
minimizer satisfies `e^{-t} P_t w ≤ w` a.e.

Sketch: `f = w - e^{-t} P_t w ∈ L²` (O2.13c); for smooth compactly supported `φ ≥ 0`,
`∫ f φ = ∫ w (φ - e^{-t} P_t φ) ≥ 0` (O2.13, O2.11); conclude by O2.3. -/
theorem minimizer_heatConv_le {U : Set (Rd d)} {w : Rd d → ℝ} {W : Rd d → Rd d}
    (hW : IsWeakGradient w W) (hw : ∀ᵐ x ∂volume.restrict U, 1 ≤ w x)
    (hmin : ∀ w' W', IsWeakGradient w' W' → (∀ᵐ x ∂volume.restrict U, 1 ≤ w' x) →
      energyOne w W ≤ energyOne w' W') (hE : energyOne w W < ⊤) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ y, Real.exp (-t) * (∫ z, heatKernel d t (z - y) * w z) ≤ w y := by
  obtain ⟨hw2, -⟩ := memLp_two_pair_of_energyOne hW hE
  have hP := memLp_two_heatConv_of_memLp ht hw2
  set Pw : Rd d → ℝ := fun y => ∫ z, heatKernel d t (z - y) * w z with hPw
  have hf : MemLp (fun y => w y - Real.exp (-t) * Pw y) 2 volume :=
    hw2.sub (hP.const_mul _)
  have key := ae_nonneg_of_integral_mul_nonneg hf fun φ hφ hφc hφ0 => by
    have hφ2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
    obtain ⟨-, hPφ⟩ := heatConv_facts_of_compact (d := d) ht hφ.continuous hφc
    have h1 := hw2.integrable_mul hφ2
    have h2 := hP.integrable_mul hφ2
    have h3 := hw2.integrable_mul hPφ
    have hsym := integral_mul_heatConv_comm ht hw2 hφ.continuous hφc
    have hmain := minimizer_integral_sub_heatConv_nonneg hW hw hmin hE ht hφ hφc hφ0
    have e1 : ∫ x, (w x - Real.exp (-t) * Pw x) * φ x =
        (∫ x, w x * φ x) - Real.exp (-t) * ∫ x, Pw x * φ x := by
      have h := integral_sub h1 (h2.const_mul (Real.exp (-t)))
      simp only [Pi.mul_apply] at h
      rw [integral_const_mul] at h
      refine Eq.trans ?_ h
      congr 1 with x; ring
    have e2 : ∫ x, w x * (φ x - Real.exp (-t) * ∫ z, heatKernel d t (z - x) * φ z) =
        (∫ x, w x * φ x) - Real.exp (-t) * ∫ x, w x * ∫ z, heatKernel d t (z - x) * φ z := by
      have h := integral_sub h1 (h3.const_mul (Real.exp (-t)))
      simp only [Pi.mul_apply] at h
      rw [integral_const_mul] at h
      refine Eq.trans ?_ h
      congr 1 with x; ring
    rw [e1, hPw, ← hsym, ← e2]
    exact hmain
  filter_upwards [key] with y hy
  simp only [Pi.zero_apply] at hy
  linarith

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2.15; bookkeeping): for `w ∈ L²` with `w ≥ 0` a.e.,
the `[0, ∞]`-valued semigroup of `ofReal ∘ w` is `ofReal` of the real one,
`P_t (ofReal ∘ w)(y) = ofReal (∫ p_t(z - y) w(z) dz)` (`ofReal_integral_eq_lintegral_ofReal`,
O2.13b). -/
theorem heatSemigroup_ofReal_eq {t : ℝ} (ht : 0 < t) {w : Rd d → ℝ} (hw : MemLp w 2 volume)
    (hw0 : 0 ≤ᵐ[volume] w) (y : Rd d) :
    heatSemigroup d t (fun x => ENNReal.ofReal (w x)) y =
      ENNReal.ofReal (∫ z, heatKernel d t (z - y) * w z) := by
  have hint := integrable_heatKernel_mul_of_memLp ht hw y
  have hnn : 0 ≤ᵐ[volume] fun z => heatKernel d t (z - y) * w z :=
    hw0.mono fun z hz => mul_nonneg (heatKernel_nonneg t ht _) hz
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn, heatSemigroup]
  refine lintegral_congr_ae (hw0.mono fun z hz => ?_)
  simp only [ENNReal.ofReal_mul (heatKernel_nonneg t ht _)]

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O2; Markovian contraction): the obstacle minimizer is
a.e. `1`-supermedian, `e^{-t} P_t w ≤ w` a.e. -/
theorem minimizer_supermedian {U : Set (Rd d)} {w : Rd d → ℝ} {W : Rd d → Rd d}
    (hW : IsWeakGradient w W) (hw : ∀ᵐ x ∂volume.restrict U, 1 ≤ w x)
    (hmin : ∀ w' W', IsWeakGradient w' W' → (∀ᵐ x ∂volume.restrict U, 1 ≤ w' x) →
      energyOne w W ≤ energyOne w' W') (hE : energyOne w W < ⊤) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ y, ENNReal.ofReal (Real.exp (-t)) *
      heatSemigroup d t (fun x => ENNReal.ofReal (w x)) y ≤ ENNReal.ofReal (w y) := by
  -- Assembly: `w ≥ 0` a.e. (O2.12), the real inequality (O2.14), and the `[0, ∞]` form (O2.15).
  obtain ⟨hw2, -⟩ := memLp_two_pair_of_energyOne hW hE
  have hw0 := minimizer_ae_nonneg hW hw hmin hE
  filter_upwards [minimizer_heatConv_le hW hw hmin hE ht] with y hy
  rw [heatSemigroup_ofReal_eq ht hw2 hw0 y, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal hy

/-- **Subgoal** (Thm 4.2.1 route, O3.1): `P_t f` is lower semicontinuous for `t > 0`
(Fatou, continuity of `p_t`). -/
theorem lowerSemicontinuous_heatSemigroup {t : ℝ} (ht : 0 < t) {f : Rd d → ℝ≥0∞}
    (hf : AEMeasurable f) :
    LowerSemicontinuous (heatSemigroup d t f) := by
  have hk : Continuous fun x : Rd d => heatKernel d t x := by
    unfold heatKernel
    exact continuous_const.mul (((continuous_norm.pow 2).neg.div_const _).rexp)
  have hpos : ∀ x : Rd d, 0 < heatKernel d t x := fun x => by
    unfold heatKernel; exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  intro y c hc
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨ys, hys, hle⟩ := exists_seq_forall_of_frequently hcon
  simp only [not_lt] at hle
  have hpt : ∀ z, ENNReal.ofReal (heatKernel d t (z - y)) * f z =
      liminf (fun n => ENNReal.ofReal (heatKernel d t (z - ys n)) * f z) atTop := by
    intro z
    have : Tendsto (fun n => ENNReal.ofReal (heatKernel d t (z - ys n)) * f z) atTop
        (𝓝 (ENNReal.ofReal (heatKernel d t (z - y)) * f z)) :=
      ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.comp hk).continuousAt.tendsto.comp
        (tendsto_const_nhds.sub hys)) (Or.inl (ENNReal.ofReal_pos.2 (hpos _)).ne')
    exact this.liminf_eq.symm
  have hmeas : ∀ n, AEMeasurable (fun z => ENNReal.ofReal (heatKernel d t (z - ys n)) * f z) :=
    fun n => ((ENNReal.continuous_ofReal.comp hk).measurable.comp
      (measurable_id.sub_const _)).aemeasurable.mul hf
  have h1 : heatSemigroup d t f y ≤ liminf (fun n => heatSemigroup d t f (ys n)) atTop := by
    unfold heatSemigroup
    simp_rw [hpt]
    exact lintegral_liminf_le' hmeas
  have h2 : liminf (fun n => heatSemigroup d t f (ys n)) atTop ≤ c :=
    Filter.liminf_le_of_frequently_le' (Frequently.of_forall hle)
  exact absurd (h1.trans h2) (not_le.2 hc)

/-- **Subgoal** (Thm 4.2.1 route, O3.2a): `∫ e^{-c|a-m|²} da = (π/c)^{d/2}`. -/
theorem lintegral_gaussian_sub {c : ℝ} (hc : 0 < c) (m : Rd d) :
    ∫⁻ a : Rd d, ENNReal.ofReal (Real.exp (-c * ‖a - m‖ ^ 2)) =
      ENNReal.ofReal ((Real.pi / c) ^ ((d : ℝ) / 2)) := by
  rw [lintegral_sub_right_eq_self (fun a : Rd d => ENNReal.ofReal (Real.exp (-c * ‖a‖ ^ 2))) m]
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Rd d) hc
  rw [finrank_euclideanSpace, Fintype.card_fin] at h
  have hint : Integrable (fun a : Rd d => Real.exp (-c * ‖a‖ ^ 2)) :=
    Integrable.of_integral_ne_zero (by rw [h]; positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le), h]

/-- **Subgoal** (Thm 4.2.1 route, O3.2b; completing the square):
`p_s(a) p_t(b-a) = K(b) e^{-((s+t)/(2st))|a - (s/(s+t)) b|²}`. -/
theorem heatKernel_mul_eq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (a b : Rd d) :
    heatKernel d s a * heatKernel d t (b - a) =
      ((2 * Real.pi * s) ^ (-(d : ℝ) / 2) * (2 * Real.pi * t) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖b‖ ^ 2 / (2 * (s + t)))) *
        Real.exp (-((s + t) / (2 * s * t)) * ‖a - (s / (s + t)) • b‖ ^ 2) := by
  unfold heatKernel
  have hexp : -‖a‖ ^ 2 / (2 * s) + -‖b - a‖ ^ 2 / (2 * t) =
      -‖b‖ ^ 2 / (2 * (s + t)) + -((s + t) / (2 * s * t)) * ‖a - (s / (s + t)) • b‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs,
      abs_of_pos (div_pos hs (add_pos hs ht)), real_inner_comm b a]
    field_simp
    ring
  calc (2 * Real.pi * s) ^ (-(d : ℝ) / 2) * Real.exp (-‖a‖ ^ 2 / (2 * s)) *
        ((2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖b - a‖ ^ 2 / (2 * t)))
      = (2 * Real.pi * s) ^ (-(d : ℝ) / 2) * (2 * Real.pi * t) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖a‖ ^ 2 / (2 * s) + -‖b - a‖ ^ 2 / (2 * t)) := by
        rw [Real.exp_add]; ring
    _ = _ := by rw [hexp, Real.exp_add]; ring

/-- **Subgoal** (Thm 4.2.1 route, O3.2c; Chapman–Kolmogorov):
`∫ p_s(z-y) p_t(w-z) dz = p_{s+t}(w-y)`. -/
theorem lintegral_heatKernel_mul_heatKernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (y w : Rd d) :
    ∫⁻ z, ENNReal.ofReal (heatKernel d s (z - y)) * ENNReal.ofReal (heatKernel d t (w - z)) =
      ENNReal.ofReal (heatKernel d (s + t) (w - y)) := by
  set b := w - y
  have htr : ∫⁻ z, ENNReal.ofReal (heatKernel d s (z - y)) * ENNReal.ofReal (heatKernel d t
      (w - z)) =
      ∫⁻ a, ENNReal.ofReal (heatKernel d s a) * ENNReal.ofReal (heatKernel d t (b - a)) := by
    rw [← lintegral_add_left_eq_self _ y]
    congr 1; funext a
    simp only [b, add_sub_cancel_left]
    congr 3; abel
  have hst : 0 < s + t := add_pos hs ht
  have hc : 0 < (s + t) / (2 * s * t) := by positivity
  set K := (2 * Real.pi * s) ^ (-(d : ℝ) / 2) * (2 * Real.pi * t) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖b‖ ^ 2 / (2 * (s + t))) with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ a : Rd d, ENNReal.ofReal (heatKernel d s a) * ENNReal.ofReal (heatKernel d t
      (b - a)) =
      ENNReal.ofReal K * ENNReal.ofReal (Real.exp (-((s + t) / (2 * s * t)) * ‖a - (s /
          (s + t)) • b‖ ^ 2)) := by
    intro a
    rw [← ENNReal.ofReal_mul (by unfold heatKernel; positivity), heatKernel_mul_eq hs ht,
        ENNReal.ofReal_mul hK0]
  rw [htr, lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_gaussian_sub hc,
    ← ENNReal.ofReal_mul hK0]
  congr 1
  unfold heatKernel
  rw [hK, mul_comm _ (Real.exp _), mul_assoc, mul_comm (Real.exp _)]
  congr 1
  have hpc : Real.pi / ((s + t) / (2 * s * t)) = ((2 * Real.pi * (s + t)) / ((2 * Real.pi * s) *
      (2 * Real.pi * t)))⁻¹ := by
    field_simp
  rw [hpc, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_div,
    ← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity)
        (by positivity)]
  congr 1
  field_simp

/-- **Subgoal** (Thm 4.2.1 route, O3.2): semigroup property `P_s P_t = P_{s+t}`. -/
theorem heatSemigroup_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {f : Rd d → ℝ≥0∞}
    (hf : Measurable f) : heatSemigroup d s (heatSemigroup d t f) = heatSemigroup d (s + t) f := by
  have hk : ∀ r : ℝ, Measurable fun x : Rd d => ENNReal.ofReal (heatKernel d r x) := fun r => by
    unfold heatKernel
    exact (ENNReal.continuous_ofReal.comp
      (continuous_const.mul ((continuous_norm.pow 2).neg.div_const _).rexp)).measurable
  funext y
  unfold heatSemigroup
  have hprod : AEMeasurable (Function.uncurry fun (z w : Rd d) =>
      ENNReal.ofReal (heatKernel d s (z - y)) * (ENNReal.ofReal (heatKernel d t (w - z)) * f w))
      (volume.prod volume) :=
    (((hk s).comp (measurable_fst.sub_const y)).mul
      (((hk t).comp (measurable_snd.sub measurable_fst)).mul (hf.comp measurable_snd))).aemeasurable
  calc ∫⁻ z, ENNReal.ofReal (heatKernel d s (z - y)) *
        ∫⁻ w, ENNReal.ofReal (heatKernel d t (w - z)) * f w
      = ∫⁻ z, ∫⁻ w, ENNReal.ofReal (heatKernel d s (z - y)) *
          (ENNReal.ofReal (heatKernel d t (w - z)) * f w) :=
        lintegral_congr fun z => (lintegral_const_mul _
          (((hk t).comp (measurable_id.sub_const z)).mul hf)).symm
    _ = ∫⁻ w, ∫⁻ z, ENNReal.ofReal (heatKernel d s (z - y)) *
          (ENNReal.ofReal (heatKernel d t (w - z)) * f w) := lintegral_lintegral_swap hprod
    _ = ∫⁻ w, (∫⁻ z, ENNReal.ofReal (heatKernel d s (z - y)) *
          ENNReal.ofReal (heatKernel d t (w - z))) * f w := by
        refine lintegral_congr fun w => ?_
        have hm : Measurable fun z : Rd d => ENNReal.ofReal (heatKernel d s (z - y)) *
            ENNReal.ofReal (heatKernel d t (w - z)) :=
          ((hk s).comp (measurable_id.sub_const y)).mul ((hk t).comp
              (measurable_const.sub measurable_id))
        rw [← lintegral_mul_const _ hm]
        exact lintegral_congr fun z => by ring
    _ = ∫⁻ w, ENNReal.ofReal (heatKernel d (s + t) (w - y)) * f w := by
        simp_rw [lintegral_heatKernel_mul_heatKernel hs ht]

/-- **Subgoal** (Thm 4.2.1 route, O3.3a): the Gaussian `p_1` has total mass `1`. -/
theorem lintegral_heatKernel_one : ∫⁻ v : Rd d, ENNReal.ofReal (heatKernel d 1 v) = 1 := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Rd d) (b := 1 / 2) (by norm_num)
  have h' : (fun v : Rd d => heatKernel d 1 v) =
      fun v => (2 * Real.pi * 1) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2) * ‖v‖ ^ 2) := by
    funext v; unfold heatKernel; congr 2; ring
  have hpos : (0 : ℝ) < (Real.pi / (1 / 2)) ^ (Module.finrank ℝ (Rd d) / 2 : ℝ) := by positivity
  have hint0 : Integrable (fun v : Rd d => Real.exp (-(1 / 2) * ‖v‖ ^ 2)) :=
    Integrable.of_integral_ne_zero (by rw [h]; exact hpos.ne')
  have hint : Integrable (fun v : Rd d => heatKernel d 1 v) := by
    rw [h']; exact hint0.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun v => by
    unfold heatKernel; positivity), h', integral_const_mul, h, finrank_euclideanSpace,
    Fintype.card_fin, show Real.pi / (1 / 2) = 2 * Real.pi * 1 by ring,
    ← Real.rpow_add (by positivity), show -(d : ℝ) / 2 + d / 2 = 0 by ring, Real.rpow_zero,
    ENNReal.ofReal_one]

/-- **Subgoal** (Thm 4.2.1 route, O3.3b; translation and Brownian scaling `z = y + √t v`):
`P_t g(y) = ∫ p_1(v) g(y + √t v) dv`. -/
theorem heatSemigroup_eq_lintegral_scaled {t : ℝ} (ht : 0 < t) (g : Rd d → ℝ≥0∞) (x : Rd d) :
    heatSemigroup d t g x = ∫⁻ v, ENNReal.ofReal (heatKernel d 1 v) * g (x + Real.sqrt t • v) := by
  set r := Real.sqrt t with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 ht
  set F : Rd d → ℝ≥0∞ := fun w => ENNReal.ofReal (heatKernel d t w) * g (x + w) with hF
  have ha : heatSemigroup d t g x = ∫⁻ w, F w := by
    unfold heatSemigroup
    rw [← lintegral_add_left_eq_self _ x]
    simp only [hF, add_sub_cancel_left]
  have hb : ∫⁻ w, F w = ENNReal.ofReal (r ^ d) * ∫⁻ v, F (r • v) := by
    have hmap := Measure.map_addHaar_smul (volume : Measure (Rd d)) hr0.ne'
    have : ∫⁻ v, F (r • v) = ∫⁻ w, F w ∂(Measure.map (r • ·) volume) :=
      (lintegral_map_equiv F (MeasurableEquiv.smul₀ r hr0.ne')).symm
    rw [this, hmap, lintegral_smul_measure, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul,
        ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  have hc : ∀ v : Rd d, ENNReal.ofReal (r ^ d) * F (r • v) =
      ENNReal.ofReal (heatKernel d 1 v) * g (x + r • v) := by
    intro v
    simp only [hF, ← mul_assoc]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 2
    unfold heatKernel
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, mul_pow, hr, Real.sq_sqrt ht.le]
    rw [show -(t * ‖v‖ ^ 2) / (2 * t) = -‖v‖ ^ 2 / (2 * 1) by field_simp]
    rw [← mul_assoc]
    congr 1
    rw [show 2 * Real.pi * t = (2 * Real.pi * 1) * t by ring,
      Real.mul_rpow (by positivity) ht.le, ← mul_assoc, mul_comm _ ((2 * Real.pi * 1) ^ _),
      mul_assoc]
    rw [show Real.sqrt t ^ d = t ^ ((d : ℝ) / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]; ring_nf]
    rw [← Real.rpow_add ht, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one]
  rw [ha, hb, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun v => hc v

/-- **Subgoal** (Thm 4.2.1 route, O3.3): `P_t 1_U(x) → 1` as `t ↓ 0` for `x` in the open
set `U`. -/
theorem tendsto_heatSemigroup_indicator {U : Set (Rd d)} (hU : IsOpen U) {x : Rd d}
    (hx : x ∈ U) :
    Tendsto (fun t => heatSemigroup d t (U.indicator 1) x) (𝓝[>] 0) (𝓝 1) := by
  have hk : Continuous fun v : Rd d => heatKernel d 1 v := by
    unfold heatKernel
    exact continuous_const.mul (((continuous_norm.pow 2).neg.div_const _).rexp)
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), heatSemigroup d t (U.indicator 1) x =
      ∫⁻ v, ENNReal.ofReal (heatKernel d 1 v) * U.indicator 1 (x + Real.sqrt t • v) :=
    eventually_mem_nhdsWithin.mono fun t ht => heatSemigroup_eq_lintegral_scaled ht _ x
  rw [tendsto_congr' heq, ← lintegral_heatKernel_one (d := d)]
  have hlim : ∀ v : Rd d, Tendsto (fun t => ENNReal.ofReal (heatKernel d 1 v) *
      U.indicator 1 (x + Real.sqrt t • v)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (heatKernel d 1 v))) := by
    intro v
    have hc : Tendsto (fun t : ℝ => x + Real.sqrt t • v) (𝓝[>] 0) (𝓝 x) := by
      have : Tendsto (fun t : ℝ => x + Real.sqrt t • v) (𝓝 0) (𝓝 (x + Real.sqrt 0 • v)) :=
        (tendsto_const_nhds.add ((Real.continuous_sqrt.tendsto 0).smul_const v))
      rw [Real.sqrt_zero, zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + Real.sqrt t • v ∈ U := hc (hU.mem_nhds hx)
    refine tendsto_const_nhds.congr' (hev.mono fun t ht => ?_)
    simp [indicator_of_mem ht]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun v => ENNReal.ofReal
      (heatKernel d 1 v))
    (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ae_of_all _ fun v => ?_)
    (by rw [lintegral_heatKernel_one]; exact ENNReal.one_ne_top) (ae_of_all _ hlim)
  · exact ((ENNReal.continuous_ofReal.comp hk).measurable).mul
      ((measurable_one.indicator hU.measurableSet).comp (measurable_const.add
          (measurable_const_smul (Real.sqrt t))))
  · calc ENNReal.ofReal (heatKernel d 1 v) * U.indicator 1 (x + Real.sqrt t • v)
        ≤ ENNReal.ofReal (heatKernel d 1 v) * 1 := by
          gcongr; exact indicator_le_self' (fun _ _ => zero_le_one) _
      _ = _ := mul_one _

/-- **Subgoal** (Thm 4.2.1 route, O3.4a): `P_t φ → φ` pointwise as `t ↓ 0` for continuous
compactly supported `φ` (Brownian scaling and dominated convergence). -/
theorem tendsto_heatSemigroup_of_continuous {f : Rd d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (x : Rd d) :
    Tendsto (fun t => heatSemigroup d t (fun z => ENNReal.ofReal (f z)) x) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (f x))) := by
  have hk : Continuous fun v : Rd d => heatKernel d 1 v := by
    unfold heatKernel
    exact continuous_const.mul (((continuous_norm.pow 2).neg.div_const _).rexp)
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), heatSemigroup d t (fun z => ENNReal.ofReal (f z)) x =
      ∫⁻ v, ENNReal.ofReal (heatKernel d 1 v) * ENNReal.ofReal (f (x + Real.sqrt t • v)) :=
    eventually_mem_nhdsWithin.mono fun t ht => heatSemigroup_eq_lintegral_scaled ht _ x
  have hlimval : ∫⁻ v : Rd d, ENNReal.ofReal (heatKernel d 1 v) * ENNReal.ofReal (f x) =
      ENNReal.ofReal (f x) := by
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_heatKernel_one, one_mul]
  rw [tendsto_congr' heq, ← hlimval]
  have hlim : ∀ v : Rd d, Tendsto (fun t => ENNReal.ofReal (heatKernel d 1 v) *
      ENNReal.ofReal (f (x + Real.sqrt t • v))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (heatKernel d 1 v) * ENNReal.ofReal (f x))) := by
    intro v
    have hc : Tendsto (fun t : ℝ => x + Real.sqrt t • v) (𝓝[>] 0) (𝓝 x) := by
      have : Tendsto (fun t : ℝ => x + Real.sqrt t • v) (𝓝 0) (𝓝 (x + Real.sqrt 0 • v)) :=
        (tendsto_const_nhds.add ((Real.continuous_sqrt.tendsto 0).smul_const v))
      rw [Real.sqrt_zero, zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_ofReal.tendsto _).comp ((hf.tendsto x).comp hc))
      (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun v => ENNReal.ofReal (heatKernel d 1 v) * ENNReal.ofReal C)
    (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ae_of_all _ fun v => ?_)
    ?_ (ae_of_all _ hlim)
  · exact ((ENNReal.continuous_ofReal.comp hk).measurable).mul
      ((ENNReal.continuous_ofReal.comp hf).measurable.comp
        (measurable_const.add (measurable_const_smul (Real.sqrt t))))
  · gcongr
    exact (le_abs_self _).trans (hC _)
  · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_heatKernel_one, one_mul]
    exact ENNReal.ofReal_ne_top

/-- **Subgoal** (Thm 4.2.1 route, O3.4b.1; the heat kernel is radially decreasing): every superlevel
set `{w | s < p_t(w)}`, `s > 0`, is a ball centred at `0`. -/
theorem setOf_lt_heatKernel_eq_ball {t : ℝ} (ht : 0 < t) {s : ℝ} (hs : 0 < s) :
    ∃ ρ : ℝ, {w : Rd d | s < heatKernel d t w} = Metric.ball 0 ρ := by
  set c : ℝ := (2 * Real.pi * t) ^ (-(d : ℝ) / 2) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨Real.sqrt (2 * t * Real.log (c / s)), Set.ext fun w => ?_⟩
  simp only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
  unfold heatKernel
  rw [← hc]
  have h1 : s < c * Real.exp (-‖w‖ ^ 2 / (2 * t)) ↔ ‖w‖ ^ 2 / (2 * t) < Real.log (c / s) := by
    rw [← Real.log_lt_log_iff hs (by positivity), Real.log_mul hc0.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_div hc0.ne' hs.ne']
    constructor <;> intro h <;> linarith [neg_div (2 * t) (‖w‖ ^ 2)]
  rw [h1]
  constructor
  · intro h
    rw [Real.lt_sqrt (norm_nonneg _)]
    rw [div_lt_iff₀ (by positivity)] at h
    linarith
  · intro h
    rw [Real.lt_sqrt (norm_nonneg _)] at h
    rw [div_lt_iff₀ (by positivity)]
    linarith

/-- **Subgoal** (Thm 4.2.1 route, O3.4b.2): `∫_{B(x,r)} g ≤ |B(x,r)| · M g(x)` for the centred
maximal function `M`. -/
theorem lintegral_ball_le_maximal (g : Rd d → ℝ≥0∞) (x : Rd d) (r : ℝ) :
    ∫⁻ z in Metric.ball x r, g z ≤ volume (Metric.ball x r) * ⨆ r : ℝ, ⨆ (_ : 0 < r),
        (volume (Metric.ball x r))⁻¹ * ∫⁻ z in Metric.ball x r, g z := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.2 hr]
  have h0 : volume (Metric.ball x r) ≠ 0 := (Metric.measure_ball_pos volume x hr).ne'
  have ht : volume (Metric.ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  calc ∫⁻ z in Metric.ball x r, g z
      = volume (Metric.ball x r) * ((volume (Metric.ball x r))⁻¹ *
          ∫⁻ z in Metric.ball x r, g z) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]
    _ ≤ _ := by gcongr; exact le_iSup₂_of_le r hr le_rfl

/-- **Subgoal** (Thm 4.2.1 route, O3.4b; radially decreasing integrable kernel): the heat
semigroup is dominated by the centred maximal function, `P_t g ≤ C · M g`. -/
theorem heatSemigroup_le_maximal : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t : ℝ, 0 < t →
    ∀ g : Rd d → ℝ≥0∞, Measurable g → ∀ x,
      heatSemigroup d t g x ≤ C * ⨆ r : ℝ, ⨆ (_ : 0 < r),
        (volume (Metric.ball x r))⁻¹ * ∫⁻ z in Metric.ball x r, g z := by
  refine ⟨1, ENNReal.one_ne_top, fun t ht g hg x => ?_⟩
  have hbd := fun ρ => lintegral_ball_le_maximal g x ρ
  generalize (⨆ r : ℝ, ⨆ (_ : 0 < r),
    (volume (Metric.ball x r))⁻¹ * ∫⁻ z in Metric.ball x r, g z) = M at hbd ⊢
  obtain ⟨K, hK⟩ : ∃ K : Rd d → ℝ, K = fun w => heatKernel d t w := ⟨_, rfl⟩
  have hKc : Continuous K := by
    rw [hK]; unfold heatKernel; fun_prop
  have hPt : heatSemigroup d t g x = ∫⁻ z, ENNReal.ofReal (K (z - x)) * g z := by
    simp only [heatSemigroup, hK]
  have hlc : ∀ a : ℝ, ENNReal.ofReal a = ∫⁻ s, (Ioo 0 a).indicator 1 s := fun a => by
    rw [lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo, sub_zero]
  obtain ⟨I, hI⟩ : ∃ I : Rd d → ℝ → ℝ≥0∞, I = fun z s => (Ioo 0 (K (z - x))).indicator 1 s :=
    ⟨_, rfl⟩
  have hIm : Measurable (Function.uncurry I) := by
    have hset : MeasurableSet {q : Rd d × ℝ | q.2 ∈ Ioo 0 (K (q.1 - x))} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (hKc.measurable.comp (measurable_fst.sub_const x)))
    have : Function.uncurry I = {q : Rd d × ℝ | q.2 ∈ Ioo 0 (K (q.1 - x))}.indicator 1 := by
      funext q; rcases q with ⟨z, s⟩
      simp only [hI, Function.uncurry_apply_pair, indicator, mem_ofPred_eq, Pi.one_apply]
    rw [this]; exact measurable_const.indicator hset
  have hper : ∀ s, ∫⁻ z, I z s * g z ≤ ∫⁻ z, I z s * M := by
    intro s
    rcases le_or_gt s 0 with hs | hs
    · have : ∀ z, I z s = 0 := fun z => by
        simp only [hI]; exact indicator_of_notMem (fun h => by linarith [h.1]) _
      simp [this]
    obtain ⟨ρ, hρ⟩ := setOf_lt_heatKernel_eq_ball (d := d) ht hs
    have hIb : ∀ z, I z s = (Metric.ball x ρ).indicator 1 z := by
      intro z
      have hiff : s ∈ Ioo 0 (K (z - x)) ↔ z ∈ Metric.ball x ρ := by
        have := congrArg (fun S : Set (Rd d) => z - x ∈ S) hρ
        simp only [mem_ofPred_eq, eq_iff_iff] at this
        rw [Metric.mem_ball, dist_eq_norm, ← dist_zero_right, ← Metric.mem_ball, ← this]
        simp [hK, hs]
      by_cases hz : z ∈ Metric.ball x ρ
      · simp [hI, indicator_of_mem (hiff.2 hz), indicator_of_mem hz]
      · simp [hI, indicator_of_notMem (mt hiff.1 hz), indicator_of_notMem hz]
    simp only [hIb]
    have e1 : ∀ z, (Metric.ball x ρ).indicator (1 : Rd d → ℝ≥0∞) z * g z =
        (Metric.ball x ρ).indicator g z := fun z => by
      by_cases hz : z ∈ Metric.ball x ρ <;> simp [hz]
    have e2 : ∀ z, (Metric.ball x ρ).indicator (1 : Rd d → ℝ≥0∞) z * M =
        (Metric.ball x ρ).indicator (fun _ => M) z := fun z => by
      by_cases hz : z ∈ Metric.ball x ρ <;> simp [hz]
    simp only [e1, e2]
    rw [lintegral_indicator Metric.isOpen_ball.measurableSet,
      lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const, mul_comm]
    exact hbd ρ
  have hone : ∫⁻ z, ENNReal.ofReal (K (z - x)) = 1 := by
    have := heatSemigroup_eq_lintegral_scaled (d := d) ht (fun _ => 1) x
    simp only [heatSemigroup, mul_one] at this
    rw [hK]; simp only
    rw [this, lintegral_heatKernel_one]
  rw [hPt]
  calc ∫⁻ z, ENNReal.ofReal (K (z - x)) * g z = ∫⁻ z, ∫⁻ s, I z s * g z := by
        refine lintegral_congr fun z => ?_
        simp only [hI]
        rw [hlc (K (z - x))]
        exact (lintegral_mul_const _ (measurable_one.indicator measurableSet_Ioo)).symm
    _ = ∫⁻ s, ∫⁻ z, I z s * g z :=
        lintegral_lintegral_swap ((hIm.mul (hg.comp measurable_fst)).aemeasurable)
    _ ≤ ∫⁻ s, ∫⁻ z, I z s * M := lintegral_mono fun s => hper s
    _ = ∫⁻ z, ∫⁻ s, I z s * M :=
        (lintegral_lintegral_swap ((hIm.mul measurable_const).aemeasurable)).symm
    _ = ∫⁻ z, ENNReal.ofReal (K (z - x)) * M := by
        refine lintegral_congr fun z => ?_
        simp only [hI]
        rw [hlc (K (z - x))]
        exact lintegral_mul_const _ (measurable_one.indicator measurableSet_Ioo)
    _ = 1 * M := by
        rw [lintegral_mul_const M (f := fun z => ENNReal.ofReal (K (z - x)))
          (hKc.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal, hone]

/-- **Subgoal** (Thm 4.2.1 route, O3.4c; Hardy–Littlewood maximal inequality in `L²`, weak form):
`|{M g > c}| ≤ C ‖g‖²_{L²} / c²`. -/
theorem meas_maximal_gt_le : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : Rd d → ℝ≥0∞, Measurable g →
    ∀ c : ℝ≥0∞, c ≠ 0 →
      volume {x | c < ⨆ r : ℝ, ⨆ (_ : 0 < r),
        (volume (Metric.ball x r))⁻¹ * ∫⁻ z in Metric.ball x r, g z} ≤
        C * (∫⁻ z, g z ^ 2) / c ^ 2 := by
  set K : ℝ≥0 := CMB ((2 : ℝ≥0) ^ Module.finrank ℝ (Rd d)) 2 with hKdef
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by
    rw [hKdef, CMB_eq_of_one_lt_q one_lt_two, ENNReal.coe_ne_zero]
    exact (mul_pos two_pos (NNReal.rpow_pos (mul_pos (div_pos two_pos (by norm_num))
      (by positivity)))).ne'
  refine ⟨(K : ℝ≥0∞) ^ 2, ENNReal.pow_ne_top ENNReal.coe_ne_top, fun g hg c hc => ?_⟩
  set Mf : Rd d → ℝ≥0∞ := globalMaximalFunction volume 1 g with hMf
  have hle : ∀ x, (⨆ r : ℝ, ⨆ (_ : 0 < r),
      (volume (Metric.ball x r))⁻¹ * ∫⁻ z in Metric.ball x r, g z) ≤ Mf x := by
    intro x
    refine iSup₂_le fun r hr => ?_
    have h := laverage_le_globalMaximalFunction (μ := volume) (u := g) (x := x) (z := x)
      (r := r) (by rw [dist_self]; exact hr)
    simp only [enorm_eq_self] at h
    rwa [setLAverage_eq, div_eq_mul_inv, mul_comm] at h
  rcases eq_or_ne c ⊤ with rfl | hct
  · simp
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hc2t : c ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hct
  have hMm : Measurable fun x => Mf x ^ 2 := measurable_maximalFunction.pow_const 2
  calc volume {x | c < ⨆ r : ℝ, ⨆ (_ : 0 < r),
        (volume (Metric.ball x r))⁻¹ * ∫⁻ z in Metric.ball x r, g z}
      ≤ volume {x | c ^ 2 ≤ Mf x ^ 2} := by
        refine measure_mono fun x hx => ?_
        exact pow_le_pow_left₀ zero_le ((le_of_lt hx).trans (hle x)) 2
    _ ≤ (∫⁻ x, Mf x ^ 2) / c ^ 2 := meas_ge_le_lintegral_div hMm.aemeasurable hc2 hc2t
    _ ≤ (K : ℝ≥0∞) ^ 2 * (∫⁻ z, g z ^ 2) / c ^ 2 := by
        gcongr
        by_cases hfin : ∫⁻ z, g z ^ 2 = ⊤
        · rw [hfin, ENNReal.mul_top (pow_ne_zero 2 hK0)]
          exact le_top
        have hmem : MemLp g 2 volume := by
          rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            hg.aestronglyMeasurable]
          simp only [enorm_eq_self, ENNReal.toReal_ofNat, ENNReal.rpow_two]
          exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin
        have h := (hasStrongType_maximalFunction_one (μ := volume)
          (𝓑 := (Set.univ : Set (Rd d × ℝ))) (c := Prod.fst) (r := Prod.snd) (ε' := ℝ≥0∞)
          one_lt_two g (by exact_mod_cast hmem)).2
        simp only [ENNReal.coe_ofNat] at h
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            measurable_maximalFunction.aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            hg.aestronglyMeasurable] at h
        simp only [enorm_eq_self, ENNReal.toReal_ofNat, ENNReal.rpow_two] at h
        have h' := pow_le_pow_left₀ zero_le h 2
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ (1 / 2 : ℝ)),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h'
        norm_num at h'
        simpa only [hKdef, hMf, globalMaximalFunction, finrank_euclideanSpace_fin] using h'

/-- **Subgoal** (Thm 4.2.1 route, O3.4d; pointwise approximation): if `g ≤ ψ_k + D_k` and
`ψ_k ≤ g + D_k` everywhere, `P_t ψ_k(x) → ψ_k(x)` as `t ↓ 0`, and eventually in `k` both
`D_k(x)` and `sup_{t>0} P_t D_k(x)` are `≤ e_k → 0`, then `P_t g(x) → g(x)`. Sketch:
`limsup P_t g(x) ≤ ψ_k(x) + e_k ≤ g(x) + 2e_k` and `g(x) ≤ ψ_k(x) + e_k ≤ liminf P_t g(x) + 2e_k`
(the heat semigroup is additive and monotone); let `k → ∞`. -/
theorem tendsto_heatSemigroup_of_approx {g : Rd d → ℝ≥0∞} (x : Rd d) {ψ D : ℕ → Rd d → ℝ≥0∞}
    (hψ : ∀ k, Measurable (ψ k)) (hgm : Measurable g)
    (h1 : ∀ k z, g z ≤ ψ k z + D k z) (h2 : ∀ k z, ψ k z ≤ g z + D k z)
    (hψt : ∀ k, Tendsto (fun t => heatSemigroup d t (ψ k) x) (𝓝[>] 0) (𝓝 (ψ k x)))
    {e : ℕ → ℝ≥0∞} (he : Tendsto e atTop (𝓝 0))
    (hDx : ∀ᶠ k in atTop, D k x ≤ e k ∧ ∀ t, 0 < t → heatSemigroup d t (D k) x ≤ e k) :
    Tendsto (fun t => heatSemigroup d t g x) (𝓝[>] 0) (𝓝 (g x)) := by
  have hK : ∀ t, Measurable fun z : Rd d => ENNReal.ofReal (heatKernel d t (z - x)) := by
    intro t
    refine ENNReal.measurable_ofReal.comp ?_
    have : Continuous fun z : Rd d => heatKernel d t (z - x) := by unfold heatKernel; fun_prop
    exact this.measurable
  have hle : ∀ t (u v w : Rd d → ℝ≥0∞), Measurable u → (∀ z, w z ≤ u z + v z) →
      heatSemigroup d t w x ≤ heatSemigroup d t u x + heatSemigroup d t v x := by
    intro t u v w hu hw
    unfold heatSemigroup
    rw [← lintegral_add_left (f := fun z => ENNReal.ofReal (heatKernel d t (z - x)) * u z)
      ((hK t).mul hu)]
    refine lintegral_mono fun z => ?_
    rw [← mul_add]
    gcongr; exact hw z
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  have h2e : Tendsto (fun k => e k + e k) atTop (𝓝 0) := by simpa using he.add he
  -- upper bound
  have hsup : limsup (fun t => heatSemigroup d t g x) (𝓝[>] 0) ≤ g x := by
    have hgt : Tendsto (fun k => g x + (e k + e k)) atTop (𝓝 (g x)) := by
      simpa using (tendsto_const_nhds (x := g x)).add h2e
    refine ge_of_tendsto hgt ?_
    filter_upwards [hDx] with k hk
    calc limsup (fun t => heatSemigroup d t g x) (𝓝[>] 0)
        ≤ limsup (fun t => heatSemigroup d t (ψ k) x + e k) (𝓝[>] 0) := by
          refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
          filter_upwards [hpos] with t ht
          exact (hle t _ _ _ (hψ k) (h1 k)).trans (add_le_add_right (hk.2 t ht) _)
      _ = ψ k x + e k := ((hψt k).add tendsto_const_nhds).limsup_eq
      _ ≤ g x + D k x + e k := by gcongr; exact h2 k x
      _ ≤ g x + (e k + e k) := by rw [add_assoc]; gcongr; exact hk.1
  -- lower bound
  have hinf : g x ≤ liminf (fun t => heatSemigroup d t g x) (𝓝[>] 0) := by
    have hgt : Tendsto (fun k => liminf (fun t => heatSemigroup d t g x) (𝓝[>] 0) + (e k + e k))
        atTop (𝓝 (liminf (fun t => heatSemigroup d t g x) (𝓝[>] 0))) := by
      simpa using tendsto_const_nhds.add h2e
    refine ge_of_tendsto hgt ?_
    filter_upwards [hDx] with k hk
    have hl : ψ k x ≤ liminf (fun t => heatSemigroup d t g x) (𝓝[>] 0) + e k := by
      rw [← liminf_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault),
        ← (hψt k).liminf_eq]
      refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
      filter_upwards [hpos] with t ht
      exact (hle t _ _ _ hgm (h2 k)).trans (add_le_add_right (hk.2 t ht) _)
    calc g x ≤ ψ k x + D k x := h1 k x
      _ ≤ liminf (fun t => heatSemigroup d t g x) (𝓝[>] 0) + e k + e k := by
          gcongr
          exact hk.1
      _ = _ := by rw [add_assoc]
  exact tendsto_of_le_liminf_of_limsup_le hinf hsup

/-- **Subgoal** (Thm 4.2.1 route, O3.4e; Borel–Cantelli with the maximal bound O3.4c): if
`∫ D_k² ≤ 16^{-k}`, then for a.e. `x`, eventually in `k`, both `D_k(x)` and the centred maximal
function `M D_k(x)` are `≤ 2^{-k}`. Sketch: Chebyshev and O3.4c bound the measure of the
exceptional set by `(1 + C) 4^{-k}`, which is summable. -/
theorem ae_eventually_small_maximal {D : ℕ → Rd d → ℝ≥0∞} (hD : ∀ k, Measurable (D k))
    (h2 : ∀ k, ∫⁻ z, D k z ^ 2 ≤ ENNReal.ofReal ((1 / 16 : ℝ) ^ k)) :
    ∀ᵐ x, ∀ᶠ k in atTop, D k x ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ∧
      (⨆ r : ℝ, ⨆ (_ : 0 < r), (volume (Metric.ball x r))⁻¹ *
        ∫⁻ z in Metric.ball x r, D k z) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
  obtain ⟨C, hC, hmax⟩ := meas_maximal_gt_le (d := d)
  set a : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((1 / 2 : ℝ) ^ k) with hadef
  have ha0 : ∀ k, a k ≠ 0 := fun k => (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have ha2 : ∀ k, a k ^ 2 = ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := fun k => by
    rw [hadef, ← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm, pow_mul]
    norm_num
  have hq : ∀ k, (∫⁻ z, D k z ^ 2) / a k ^ 2 ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := fun k => by
    rw [ha2, ENNReal.div_le_iff (by rw [← ha2]; exact pow_ne_zero 2 (ha0 k))
      ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      show (1 / 4 : ℝ) * (1 / 4) = 1 / 16 by norm_num]
    exact h2 k
  set s : ℕ → Set (Rd d) := fun k => {x | a k < D k x} ∪ {x | a k < ⨆ r : ℝ, ⨆ (_ : 0 < r),
    (volume (Metric.ball x r))⁻¹ * ∫⁻ z in Metric.ball x r, D k z} with hsdef
  have hs : ∀ k, volume (s k) ≤ (1 + C) * ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
    intro k
    have hc1 : volume {x | a k < D k x} ≤ (∫⁻ z, D k z ^ 2) / a k ^ 2 := by
      have hsub : {x | a k < D k x} ⊆ {x | a k ^ 2 ≤ D k x ^ 2} := fun x hx =>
        show a k ^ 2 ≤ D k x ^ 2 from
          pow_le_pow_left₀ zero_le (le_of_lt (show a k < D k x from hx)) 2
      exact (measure_mono hsub).trans
        (meas_ge_le_lintegral_div ((hD k).pow_const 2).aemeasurable
          (pow_ne_zero 2 (ha0 k)) (by rw [ha2]; exact ENNReal.ofReal_ne_top))
    have hc2 := hmax (D k) (hD k) (a k) (ha0 k)
    rw [mul_div_assoc] at hc2
    calc volume (s k) ≤ volume {x | a k < D k x} + volume {x | a k < ⨆ r : ℝ, ⨆ (_ : 0 < r),
          (volume (Metric.ball x r))⁻¹ * ∫⁻ z in Metric.ball x r, D k z} := measure_union_le _ _
      _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ k) + C * ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
          gcongr
          · exact hc1.trans (hq k)
          · exact hc2.trans (by gcongr; exact hq k)
      _ = (1 + C) * ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by ring
  have hsum : ∑' k, volume (s k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs)
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hC⟩) ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with x hx
  filter_upwards [hx] with k hk
  simp only [hsdef, mem_union, mem_ofPred_eq, not_or, not_lt] at hk
  exact hk

/-- **Subgoal** (Thm 4.2.1 route, O3.4; approximate identity): `P_t f → f` a.e. as
`t ↓ 0` for `f ∈ L²` (true for continuous compactly supported `φ` (O3.4a); density of such `φ`
in `L²` with the maximal bounds O3.4b, O3.4c controls `limsup |P_t f - f|`). -/
theorem tendsto_heatSemigroup_ae {f : Rd d → ℝ} (hf : MemLp f 2 volume) :
    ∀ᵐ x, Tendsto (fun t => heatSemigroup d t (fun z => ENNReal.ofReal (f z)) x) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (f x))) := by
  obtain ⟨C, hC, hPM⟩ := heatSemigroup_le_maximal (d := d)
  set f' : Rd d → ℝ := hf.aestronglyMeasurable.mk f with hf'def
  have hf'm : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hff' : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hε : ∀ k : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ k) ≠ 0 := fun k =>
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  choose φ hφc hφε hφcont _ using fun k : ℕ =>
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hε k)
  set D : ℕ → Rd d → ℝ≥0∞ := fun k z => ENNReal.ofReal |f' z - φ k z| with hDdef
  have hDm : ∀ k, Measurable (D k) := fun k =>
    ENNReal.measurable_ofReal.comp ((hf'm.sub (hφcont k).measurable).abs)
  have hD2 : ∀ k, ∫⁻ z, D k z ^ 2 ≤ ENNReal.ofReal ((1 / 16 : ℝ) ^ k) := by
    intro k
    have h := hφε k
    rw [eLpNorm_congr_ae (hff'.sub (EventuallyEq.refl _ (φ k))),
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (hf'm.sub (hφcont k).measurable).aestronglyMeasurable] at h
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, Pi.sub_apply] at h
    have h' := pow_le_pow_left₀ zero_le h 2
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h'
    norm_num at h'
    refine (le_of_eq (lintegral_congr fun z => ?_)).trans (h'.trans (le_of_eq ?_))
    · simp only [hDdef, Real.enorm_eq_ofReal_abs]
    · rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 16), ← pow_mul, mul_comm k 2, pow_mul,
        ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      norm_num
  have hsmall := ae_eventually_small_maximal hDm hD2
  set e : ℕ → ℝ≥0∞ := fun k => (1 + C) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) with hedef
  have he : Tendsto e atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    have h1 := ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.add_ne_top.2
      ⟨ENNReal.one_ne_top, hC⟩))
    rw [mul_zero] at h1
    exact h1
  filter_upwards [hsmall, hff'] with x hx hfx
  have key : Tendsto (fun t => heatSemigroup d t (fun z => ENNReal.ofReal (f' z)) x)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (f' x))) := by
    refine tendsto_heatSemigroup_of_approx (g := fun z => ENNReal.ofReal (f' z)) x
      (ψ := fun k z => ENNReal.ofReal (φ k z)) (D := D)
      (fun k => ENNReal.measurable_ofReal.comp (hφcont k).measurable)
      (ENNReal.measurable_ofReal.comp hf'm) (fun k z => ?_) (fun k z => ?_)
      (fun k => tendsto_heatSemigroup_of_continuous (hφcont k) (hφc k) x) he ?_
    · refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      linarith [le_abs_self (f' z - φ k z)]
    · refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      linarith [neg_abs_le (f' z - φ k z)]
    · filter_upwards [hx] with k hk
      refine ⟨hk.1.trans (le_mul_of_one_le_left zero_le le_self_add), fun t ht => ?_⟩
      refine (hPM t ht (D k) (hDm k) x).trans ?_
      calc C * _ ≤ C * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by gcongr; exact hk.2
        _ ≤ e k := by
          show C * _ ≤ (1 + C) * _
          gcongr
          exact le_add_self
  have hP : ∀ t, heatSemigroup d t (fun z => ENNReal.ofReal (f z)) x =
      heatSemigroup d t (fun z => ENNReal.ofReal (f' z)) x := fun t =>
    lintegral_congr_ae (hff'.mono fun z hz => by simp only [hz])
  simp only [hP, hfx]
  exact key

/-- **Subgoal** (Thm 4.2.1 route, O3.5; supermedian functions decay along the semigroup): if
`e^{-r} P_r g ≤ g` a.e. for every `r > 0`, then `t ↦ e^{-t} P_t g(y)` is antitone on `(0, ∞)` at
every point `y`. Sketch: for `t' = t + r`, `e^{-t'} P_{t'} g = e^{-t} P_t (e^{-r} P_r g)` (O3.2),
and `P_t` integrates against a density, so the a.e. bound is enough. -/
theorem heatSemigroup_antitone_of_supermedian {g : Rd d → ℝ≥0∞} (hg : Measurable g)
    (hsup : ∀ r : ℝ, 0 < r → ∀ᵐ y, ENNReal.ofReal (Real.exp (-r)) * heatSemigroup d r g y ≤ g y)
    {t t' : ℝ} (ht : 0 < t) (htt' : t ≤ t') (y : Rd d) :
    ENNReal.ofReal (Real.exp (-t')) * heatSemigroup d t' g y ≤
      ENNReal.ofReal (Real.exp (-t)) * heatSemigroup d t g y := by
  rcases htt'.eq_or_lt with rfl | hlt
  · exact le_rfl
  set r := t' - t with hr
  have hr0 : 0 < r := sub_pos.2 hlt
  have ht' : t' = t + r := by rw [hr]; ring
  -- Step 1: `P_{t+r} g = P_t (P_r g)` (O3.2) and `e^{-(t+r)} = e^{-t} e^{-r}`.
  rw [ht', ← heatSemigroup_add ht hr0 hg, show -(t + r) = -t + -r by ring, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  gcongr
  -- Step 2: pull the constant inside and use `e^{-r} P_r g ≤ g` a.e. under the integral.
  unfold heatSemigroup
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((hsup r hr0).mono fun z hz => ?_)
  calc ENNReal.ofReal (Real.exp (-r)) * (ENNReal.ofReal (heatKernel d t (z - y)) *
        ∫⁻ z', ENNReal.ofReal (heatKernel d r (z' - z)) * g z')
      = ENNReal.ofReal (heatKernel d t (z - y)) *
        (ENNReal.ofReal (Real.exp (-r)) * heatSemigroup d r g z) := by
        unfold heatSemigroup; ring
    _ ≤ ENNReal.ofReal (heatKernel d t (z - y)) * g z := by gcongr

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, O3; excessive regularization
`v = sup_{t > 0} e^{-t} P_t w`): an a.e. `1`-supermedian `w ∈ L²` with `w ≥ 1` a.e. on the open
`U` has a `1`-excessive version `v ≥ 1` everywhere on `U`. -/
theorem exists_isOneExcessive_version {U : Set (Rd d)} (hU : IsOpen U) {w : Rd d → ℝ}
    (hw2 : MemLp w 2 volume) (hw : ∀ᵐ x ∂volume.restrict U, 1 ≤ w x)
    (hsup : ∀ t : ℝ, 0 < t → ∀ᵐ y, ENNReal.ofReal (Real.exp (-t)) *
      heatSemigroup d t (fun x => ENNReal.ofReal (w x)) y ≤ ENNReal.ofReal (w y)) :
    ∃ v : Rd d → ℝ≥0∞, IsOneExcessive v ∧ (v =ᵐ[volume] fun x => ENNReal.ofReal (w x)) ∧
      ∀ x ∈ U, 1 ≤ v x := by
  -- Step 1: pass to a measurable version `g = (w')⁺` of `w⁺`; `P_t` does not see the change.
  set wm : Rd d → ℝ := hw2.aestronglyMeasurable.mk w with hwmdef
  have hwmm : Measurable wm := hw2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hwe : w =ᵐ[volume] wm := hw2.aestronglyMeasurable.ae_eq_mk
  set g : Rd d → ℝ≥0∞ := fun x => ENNReal.ofReal (wm x) with hgdef
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp hwmm
  have hge : (fun x => ENNReal.ofReal (w x)) =ᵐ[volume] g := hwe.mono fun x hx => by
    simp only [hgdef, hx]
  have hP : ∀ t y, heatSemigroup d t (fun x => ENNReal.ofReal (w x)) y = heatSemigroup d t g y :=
    fun t y => lintegral_congr_ae (hge.mono fun z hz => by simp only at hz ⊢; rw [hz])
  have hsup' : ∀ r : ℝ, 0 < r → ∀ᵐ y, ENNReal.ofReal (Real.exp (-r)) * heatSemigroup d r g y ≤
      g y := fun r hr => by
    filter_upwards [hsup r hr, hge] with y hy hy'
    rw [← hP, ← hy']; exact hy
  -- Step 2: `v = sup_n e^{-t_n} P_{t_n} g` with `t_n = 1/(n+1) ↓ 0`; the terms increase (O3.5).
  set τ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hτ
  have hτ0 : ∀ n, 0 < τ n := fun n => by positivity
  set f : ℕ → Rd d → ℝ≥0∞ := fun n y =>
    ENNReal.ofReal (Real.exp (-τ n)) * heatSemigroup d (τ n) g y with hfdef
  have hfmono : Monotone f := by
    intro n m hnm y
    refine heatSemigroup_antitone_of_supermedian hgm hsup' (hτ0 m) ?_ y
    simp only [hτ]
    gcongr
  have hconst : ∀ (c : ℝ≥0∞) (t : ℝ) (k : Rd d → ℝ≥0∞) (y : Rd d), c ≠ ⊤ →
      heatSemigroup d t (fun z => c * k z) y = c * heatSemigroup d t k y := by
    intro c t k y hc
    unfold heatSemigroup
    rw [← lintegral_const_mul' _ _ hc]
    congr 1 with z
    ring
  have hflsc : ∀ n, LowerSemicontinuous (f n) := by
    intro n
    have he : f n = heatSemigroup d (τ n) (fun z => ENNReal.ofReal (Real.exp (-τ n)) * g z) :=
      funext fun y => (hconst _ _ _ _ ENNReal.ofReal_ne_top).symm
    rw [he]
    exact lowerSemicontinuous_heatSemigroup (hτ0 n) (measurable_const.mul hgm).aemeasurable
  have hfm : ∀ n, Measurable (f n) := fun n => (hflsc n).measurable
  set v : Rd d → ℝ≥0∞ := fun y => ⨆ n, f n y with hvdef
  have hτlim : Tendsto τ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hτ0)
  have hexp : Tendsto (fun n => ENNReal.ofReal (Real.exp (-τ n))) atTop (𝓝 1) := by
    have h0 : Tendsto τ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have := ((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).tendsto
      0).comp h0
    simpa [Function.comp_def] using this
  refine ⟨v, ⟨?_, fun s hs y => ?_⟩, ?_, fun x hx => ?_⟩
  · -- Step 3: `v` is lower semicontinuous (a supremum of lsc functions, O3.1).
    exact lowerSemicontinuous_iSup hflsc
  · -- Step 4: excessivity: `e^{-s} P_s f_n = e^{-(s + t_n)} P_{s + t_n} g ≤ f_n` (O3.2, O3.5).
    have hPv : heatSemigroup d s v y = ⨆ n, heatSemigroup d s (f n) y := by
      unfold heatSemigroup
      simp only [hvdef, ENNReal.mul_iSup]
      refine lintegral_iSup (fun n => ?_) fun n m hnm z => ?_
      · have hk : Measurable fun z : Rd d => ENNReal.ofReal (heatKernel d s (z - y)) := by
          unfold heatKernel; fun_prop
        exact hk.mul (hfm n)
      · gcongr; exact hfmono hnm z
    rw [hPv, ENNReal.mul_iSup]
    refine iSup_le fun n => ?_
    have h1 : ENNReal.ofReal (Real.exp (-s)) * heatSemigroup d s (f n) y =
        ENNReal.ofReal (Real.exp (-(s + τ n))) * heatSemigroup d (s + τ n) g y := by
      rw [show f n = fun z => ENNReal.ofReal (Real.exp (-τ n)) * heatSemigroup d (τ n) g z
          from rfl, hconst _ _ _ _ ENNReal.ofReal_ne_top, heatSemigroup_add hs (hτ0 n) hgm,
        show -(s + τ n) = -s + -τ n by ring, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
        mul_assoc]
    rw [h1]
    exact (heatSemigroup_antitone_of_supermedian hgm hsup' (hτ0 n) (by linarith) y).trans
      (le_iSup (fun m => f m y) n)
  · -- Step 5: `v = g` a.e.: `f_n ≤ g` a.e. for each `n`, and `f_n → g` a.e. (O3.4).
    refine EventuallyEq.trans ?_ hge.symm
    filter_upwards [ae_all_iff.2 fun n => hsup' (τ n) (hτ0 n), tendsto_heatSemigroup_ae hw2,
      hge] with y hle hlim hy
    refine le_antisymm (iSup_le hle) ?_
    have hl : Tendsto (fun n => f n y) atTop (𝓝 (g y)) := by
      have h2 : Tendsto (fun n => heatSemigroup d (τ n) g y) atTop (𝓝 (g y)) := by
        have := hlim.comp hτlim
        simp only [Function.comp_def, hP, hy] at this
        exact this
      have := ENNReal.Tendsto.mul hexp (Or.inl one_ne_zero) h2 (Or.inr ENNReal.one_ne_top)
      simpa only [one_mul] using this
    exact le_of_tendsto' hl fun n => le_iSup (fun m => f m y) n
  · -- Step 6: `v ≥ 1` on `U`: `g ≥ 1_U` a.e. and `P_t 1_U(x) → 1` for `x ∈ U` (O3.3).
    have hgU : ∀ᵐ z, U.indicator 1 z ≤ g z := by
      have := (ae_restrict_iff' hU.measurableSet).1 hw
      filter_upwards [this, hwe] with z hz hzw
      by_cases hzU : z ∈ U
      · rw [Set.indicator_of_mem hzU, Pi.one_apply]
        show (1 : ℝ≥0∞) ≤ ENNReal.ofReal (wm z)
        rw [← hzw, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hz hzU)
      · rw [Set.indicator_of_notMem hzU]; exact bot_le
    have hl : Tendsto (fun n => ENNReal.ofReal (Real.exp (-τ n)) *
        heatSemigroup d (τ n) (U.indicator 1) x) atTop (𝓝 1) := by
      have := ENNReal.Tendsto.mul hexp (Or.inl one_ne_zero)
        ((tendsto_heatSemigroup_indicator hU hx).comp hτlim) (Or.inr ENNReal.one_ne_top)
      simpa [Function.comp_def] using this
    refine le_of_tendsto' hl fun n => le_trans ?_ (le_iSup (fun m => f m x) n)
    simp only [hfdef]
    gcongr
    unfold heatSemigroup
    exact lintegral_mono_ae (hgU.mono fun z hz => by gcongr)

/-- **Subgoal** (Thm 4.2.1 route, O4): finite energy gives `w ∈ L²`. -/
theorem memLp_two_of_energyOne_lt_top {w : Rd d → ℝ} {W : Rd d → Rd d}
    (hW : IsWeakGradient w W) (hE : energyOne w W < ⊤) : MemLp w 2 volume := by
  have hm : AEStronglyMeasurable w volume := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact AEStronglyMeasurable.of_subsingleton_dom
    · exact (hW ⟨0, hd⟩).1.aestronglyMeasurable
  have hE' : 2⁻¹ * (∫⁻ x, ‖W x‖ₑ ^ 2) + ∫⁻ x, ‖w x‖ₑ ^ 2 < ⊤ := hE
  have h2 := (ENNReal.add_lt_top.1 hE').2
  have := hm
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  · simpa using h2
  · exact hm

/-- **Subgoal** (Thm 4.2.1 route, O5.1; infinite-energy case): the constant `⊤` is
`1`-excessive (constant, hence lower semicontinuous; `e^{-t} P_t ⊤ ≤ ⊤` trivially). -/
theorem isOneExcessive_top : IsOneExcessive (fun _ : Rd d => (⊤ : ℝ≥0∞)) := by
  exact ⟨lowerSemicontinuous_const, fun _ _ _ => le_top⟩

/-- **Subgoal** (Thm 4.2.1 route, O5.2): the `L²` part of the energy bounds the square integral
of the positive part, `∫ (w⁺)² ≤ 𝓔_1(w,w)` (`ofReal w ≤ ‖w‖ₑ`, and the gradient term is
`≥ 0`). -/
theorem lintegral_ofReal_sq_le_energyOne (w : Rd d → ℝ) (W : Rd d → Rd d) :
    ∫⁻ x, ENNReal.ofReal (w x) ^ 2 ≤ energyOne w W := by
  unfold energyOne
  refine le_add_left (lintegral_mono fun x => ?_)
  gcongr
  exact ENNReal.ofReal_le_of_le_toReal (by simpa using le_abs_self (w x))

/-- **Subgoal** (Thm 4.2.1 route, O5.3; a.e. versions have the same square integral): if
`v = ofReal ∘ w` a.e. then `∫ v² = ∫ (w⁺)²` (`lintegral_congr_ae`). -/
theorem lintegral_sq_eq_of_ae_eq {v : Rd d → ℝ≥0∞} {w : Rd d → ℝ}
    (h : v =ᵐ[volume] fun x => ENNReal.ofReal (w x)) :
    ∫⁻ x, v x ^ 2 = ∫⁻ x, ENNReal.ofReal (w x) ^ 2 := by
  exact lintegral_congr_ae (h.mono fun x hx => by simp only [hx])

/-- **Subgoal** (Thm 4.2.1 route, O5): every `u` with `u ≥ 1` a.e. on the open `U` has a
`1`-excessive majorant `v ≥ 1` on `U` with `∫ v² ≤ 𝓔_1(u,u)`. -/
theorem exists_isOneExcessive_majorant {U : Set (Rd d)} (hU : IsOpen U) {u : Rd d → ℝ}
    {G : Rd d → Rd d} (hG : IsWeakGradient u G) (hu : ∀ᵐ x ∂volume.restrict U, 1 ≤ u x) :
    ∃ v : Rd d → ℝ≥0∞, IsOneExcessive v ∧ (∀ x ∈ U, 1 ≤ v x) ∧
      ∫⁻ x, v x ^ 2 ≤ energyOne u G := by
  -- Case `𝓔_1(u,u) = ⊤`: take `v = ⊤` (O5.1).
  by_cases hE : energyOne u G = ⊤
  · exact ⟨fun _ => ⊤, isOneExcessive_top, fun _ _ => le_top, by rw [hE]; exact le_top⟩
  have hE' : energyOne u G < ⊤ := lt_top_iff_ne_top.2 hE
  -- Obstacle minimizer `w` (O1), a.e. supermedian (O2), in `L²` (O4).
  obtain ⟨w, W, hW, hw, hmin⟩ := exists_energy_minimizer hG hu hE'
  have hwu : energyOne w W ≤ energyOne u G := hmin u G hG hu
  have hwE : energyOne w W < ⊤ := lt_of_le_of_lt hwu hE'
  have hw2 := memLp_two_of_energyOne_lt_top hW hwE
  -- Excessive version `v` (O3); `∫ v² = ∫ (w⁺)² ≤ 𝓔_1(w,w) ≤ 𝓔_1(u,u)` (O5.3, O5.2).
  obtain ⟨v, hv, hvw, hvU⟩ := exists_isOneExcessive_version hU hw2 hw
    (fun t ht => minimizer_supermedian hW hw hmin hwE ht)
  refine ⟨v, hv, hvU, ?_⟩
  rw [lintegral_sq_eq_of_ae_eq hvw]
  exact (lintegral_ofReal_sq_le_energyOne w W).trans hwu

/-! ### G: assembly -/

/-- **Subgoal** (Thm 4.2.1 route, G1): `‖e_U‖²_{L²} ≤ Cap_1(U)` for open `U`. -/
theorem lintegral_eqPotT_sq_le (hT : 0 ≤ T) {U : Set (Rd d)} (hU : IsOpen U) :
    ∫⁻ y, eqPotT T U y ^ 2 ≤ capOneOpen U := by
  refine le_iInf fun u => le_iInf fun G => le_iInf fun hG => le_iInf fun hu => ?_
  obtain ⟨v, hv, hvU, hvE⟩ := exists_isOneExcessive_majorant hU hG hu
  refine le_trans (lintegral_mono fun y => ?_) hvE
  gcongr
  exact eqPotT_le_of_isOneExcessive hT hU hv hvU y

/-- **Subgoal** (Thm 4.2.1 route, G2; capacity zero gives equilibrium potentials tending to
`0`): a `(1,2)`-null `S` lies in open `U` with `‖e_U‖²_{L²} < ε`. -/
theorem exists_open_lintegral_eqPotT_lt (hT : 0 ≤ T) {S : Set (Rd d)}
    (h : besselCapacity.IsNull d 1 2 S) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ U, IsOpen U ∧ S ⊆ U ∧ ∫⁻ y, eqPotT T U y ^ 2 < ε := by
  obtain ⟨U, hU, hSU, hcap⟩ := exists_open_capOneOpen_lt h hε
  exact ⟨U, hU, hSU, lt_of_le_of_lt (lintegral_eqPotT_sq_le hT hU) hcap⟩

/-- **Subgoal** (Thm 4.2.1 route, G3; Chebyshev): a function dominated by measurable
functions of arbitrarily small `L²` norm vanishes a.e. -/
theorem ae_eq_zero_of_forall_le {f : Rd d → ℝ≥0∞}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ g : Rd d → ℝ≥0∞, Measurable g ∧ f ≤ g ∧ ∫⁻ y, g y ^ 2 < ε) :
    ∀ᵐ y, f y = 0 := by
  have hset : {y | f y ≠ 0} ⊆ ⋃ k : ℕ, {y | ((k : ℝ≥0∞) + 1)⁻¹ < f y} := by
    intro y hy
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (pos_iff_ne_zero.2 hy).ne'
    refine mem_iUnion.2 ⟨k, ?_⟩
    exact lt_of_le_of_lt (ENNReal.inv_le_inv.2 le_self_add) hk
  rw [ae_iff]
  refine measure_mono_null (fun y hy => hset hy) (measure_iUnion_null fun k => ?_)
  set c : ℝ≥0∞ := ((k : ℝ≥0∞) + 1)⁻¹ with hc
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.2 (by simp)
  have hct : c ≠ ⊤ := ENNReal.inv_ne_top.2 (by simp)
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero _ hc0
  have hc2t : c ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hct
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
  rw [zero_add]
  obtain ⟨g, hg, hfg, hgε⟩ := h (δ * c ^ 2) (ENNReal.mul_pos (by simpa using hδ.ne') hc2)
  calc volume {y | c < f y} ≤ volume {y | c ^ 2 ≤ g y ^ 2} := by
        refine measure_mono fun y (hy : c < f y) => ?_
        exact pow_le_pow_left₀ zero_le (hy.le.trans (hfg y)) 2
    _ ≤ (∫⁻ y, g y ^ 2) / c ^ 2 := meas_ge_le_lintegral_div (hg.pow_const 2).aemeasurable hc2 hc2t
    _ ≤ (δ * c ^ 2) / c ^ 2 := by gcongr
    _ = δ := ENNReal.mul_div_cancel_right hc2 hc2t

/-- **Subgoal** (Thm 4.2.1 route, G4): hitting events are monotone in the target set. -/
theorem hitEvent_mono {S U : Set (Rd d)} (h : S ⊆ U) : hitEvent d T S ⊆ hitEvent d T U := by
  exact fun _ ⟨t, ht⟩ => ⟨t, h ht⟩

/-! ### P: from Lebesgue-a.e. starting points to every starting point -/

/-- **Subgoal** (Thm 4.2.1 route, P1): visiting `S` at a positive time means visiting it
during some `[1/(n+1), T]`. -/
theorem hitPos_eq_iUnion (S : Set (Rd d)) :
    {ω : CanonicalWienerSpace d T | ∃ t : Icc (0 : ℝ) T, 0 < (t : ℝ) ∧ ω t ∈ S} =
      ⋃ n : ℕ, {ω | ∃ t : Icc (0 : ℝ) T, 1 / ((n : ℝ) + 1) ≤ t ∧ ω t ∈ S} := by
  ext ω
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨t, ht0, ht⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht0
    exact ⟨n, t, hn.le, ht⟩
  · rintro ⟨n, t, hn, ht⟩
    exact ⟨t, lt_of_lt_of_le (by positivity) hn, ht⟩

/-- **Subgoal** (Thm 4.2.1 route, P2): visiting `S` during `[s, T]` is visiting it with the
shifted path during `[0, T - s]`. -/
theorem hitAfter_eq_preimage_shift {s : ℝ} (hs : 0 ≤ s) (S : Set (Rd d)) :
    {ω : CanonicalWienerSpace d T | ∃ t : Icc (0 : ℝ) T, s ≤ t ∧ ω t ∈ S} =
      shiftPath s hs ⁻¹' hitEvent d (T - s) S := by
  ext ω
  simp only [mem_ofPred_eq, mem_preimage, hitEvent, shiftPath, ContinuousMap.coe_mk]
  constructor
  · rintro ⟨t, hst, ht⟩
    refine ⟨⟨(t : ℝ) - s, by linarith, by linarith [t.2.2]⟩, ?_⟩
    convert ht using 2
    ext; simp
  · rintro ⟨u, hu⟩
    exact ⟨⟨u + s, by linarith [u.2.1], by linarith [u.2.2]⟩, by simp; linarith [u.2.1], hu⟩

/-- **Subgoal** (Thm 4.2.1 route, P4.1): the hitting event of a Borel set is analytic: it is the
projection to `Ω` of the Borel set `{(t, ω) : ω(t) ∈ S}` of the Polish space `[0,T] × Ω`. -/
theorem analyticSet_hitEvent {S : Set (Rd d)} (hS : MeasurableSet S) :
    MeasureTheory.AnalyticSet (hitEvent d T S) := by
  have hc : Continuous fun p : Icc (0 : ℝ) T × CanonicalWienerSpace d T => p.2 p.1 :=
    continuous_eval.comp continuous_swap
  have hE : hitEvent d T S = Prod.snd '' {p : Icc (0 : ℝ) T × CanonicalWienerSpace d T | p.2 p.1 ∈
      S} := by
    ext ω
    exact ⟨fun ⟨t, ht⟩ => ⟨(t, ω), ht, rfl⟩, fun ⟨p, hp, hpω⟩ => hpω ▸ ⟨p.1, hp⟩⟩
  rw [hE]
  exact MeasurableSet.analyticSet_image (hc.measurable hS) measurable_snd

/-- **Subgoal** (Thm 4.2.1 route, P4.2a; Lusin via inner compact approximation): for any
`f : ℕ^ℕ → X`, `μ(f(S)) = sup_k μ(f(S ∩ {x_m ≤ k}))` (continuity of the outer measure from below).
-/
theorem measure_image_eq_iSup_bounded {X : Type*} [MeasurableSpace X] (μ : Measure X) (f :
    (ℕ → ℕ) → X)
    (S : Set (ℕ → ℕ)) (m : ℕ) :
    μ (f '' S) = ⨆ k : ℕ, μ (f '' (S ∩ {x | x m ≤ k})) := by
  have hU : f '' S = ⋃ k : ℕ, f '' (S ∩ {x | x m ≤ k}) := by
    rw [← image_iUnion, ← inter_iUnion]
    congr 1
    ext x; simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun h => ⟨h, x m, le_rfl⟩, fun h => h.1⟩
  rw [hU]
  refine Monotone.measure_iUnion fun a b hab => image_mono (inter_subset_inter_right _ ?_)
  intro x (hx : x m ≤ a); exact (show x m ≤ b from hx.trans hab)

/-- **Subgoal** (Thm 4.2.1 route, P4.2b): `{x ∈ ℕ^ℕ : x_i ≤ k_i ∀ i}` is compact (Tychonoff). -/
theorem isCompact_boundedSeqs (k : ℕ → ℕ) : IsCompact {x : ℕ → ℕ | ∀ i, x i ≤ k i} := by
  have : {x : ℕ → ℕ | ∀ i, x i ≤ k i} = univ.pi fun i => Iic (k i) := by
    ext x; simp only [mem_ofPred_eq, Set.mem_pi, mem_univ, mem_Iic, forall_const]
  rw [this]
  exact isCompact_univ_pi fun i => (finite_Iic (k i)).isCompact

/-- **Subgoal** (Thm 4.2.1 route, P4.2e): a set approximable from inside by compact sets up to
every `ε > 0` (for finite `μ`) is `μ`-null-measurable. -/
theorem nullMeasurableSet_of_forall_compact {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {s : Set X}
    (h : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ K ⊆ s, IsCompact K ∧ μ s ≤ μ K + ε) :
    NullMeasurableSet s μ := by
  choose K hKs hKc hKμ using fun n : ℕ => h ((n : ℝ≥0∞)⁻¹) (ENNReal.inv_ne_zero.2
      (ENNReal.natCast_ne_top n))
  set B := ⋃ n, K n
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun n => (hKc n).isClosed.measurableSet
  have hBs : B ⊆ s := iUnion_subset hKs
  have hle : μ s ≤ μ B := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (by simpa using hε.ne' : (ε : ℝ≥0∞) ≠ 0)
    calc μ s ≤ μ (K n) + (n : ℝ≥0∞)⁻¹ := hKμ n
      _ ≤ μ B + ε := add_le_add (measure_mono (subset_iUnion K n)) hn.le
  have h0 : μ (toMeasurable μ s \ B) = 0 := by
    rw [measure_sdiff (hBs.trans (subset_toMeasurable μ s)) hBm.nullMeasurableSet
      (measure_ne_top μ B), measure_toMeasurable]
    exact tsub_eq_zero_of_le hle
  have : s = B ∪ (s \ B) := (union_sdiff_cancel hBs).symm
  rw [this]
  exact hBm.nullMeasurableSet.union (NullMeasurableSet.of_null
    (measure_mono_null (sdiff_subset_sdiff_left (subset_toMeasurable μ s)) h0))

/-- **Subgoal** (Thm 4.2.1 route, P4.2c): for continuous `f : ℕ^ℕ → X`, `X` Hausdorff,
`⋂_m cl f({x_i ≤ k_i, i < m}) ⊆ f({x_i ≤ k_i ∀ i})` (cylinder basis + compactness). -/
theorem iInter_closure_image_subset {X : Type*} [TopologicalSpace X] [T2Space X] {f : (ℕ → ℕ) → X}
    (hf : Continuous f)
    (k : ℕ → ℕ) :
    (⋂ m : ℕ, closure (f '' {x | ∀ i < m, x i ≤ k i})) ⊆ f '' {x | ∀ i, x i ≤ k i} := by
  intro y hy
  by_contra hyT
  set T := {x : ℕ → ℕ | ∀ i, x i ≤ k i}
  have hTc : IsCompact T := isCompact_boundedSeqs k
  obtain ⟨U, V, hU, hV, hTU, hyV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hTc.image hf) isCompact_singleton
      (disjoint_singleton_right.2 hyT)
  have hcyl : ∀ x ∈ T, ∃ n, PiNat.cylinder x n ⊆ f ⁻¹' U := by
    intro x hx
    obtain ⟨c, ⟨x', n, rfl⟩, hxc, hcW⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).exists_subset_of_mem_open
        (hTU (mem_image_of_mem f hx)) (hU.preimage hf)
    refine ⟨n, fun z hz => hcW ?_⟩
    rw [PiNat.mem_cylinder_iff] at hz hxc ⊢
    intro i hi; rw [hz i hi, hxc i hi]
  choose! n hn using hcyl
  obtain ⟨t, htT, htfin, hcover⟩ := hTc.elim_finite_subcover_image (b := T)
    (c := fun x => PiNat.cylinder x (n x)) (fun x _ => PiNat.isOpen_cylinder
        (E := fun _ : ℕ => ℕ) x (n x))
    (fun x hx => mem_biUnion hx (PiNat.self_mem_cylinder x (n x)))
  set m := ∑ x ∈ htfin.toFinset, n x
  have hnm : ∀ x ∈ t, n x ≤ m := fun x hx =>
    Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (htfin.mem_toFinset.2 hx)
  have hsub : f '' {x | ∀ i < m, x i ≤ k i} ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    set z' : ℕ → ℕ := fun i => if i < m then z i else 0
    have hz'T : z' ∈ T := fun i => by
      simp only [z']; split_ifs with h
      · exact hz i h
      · exact Nat.zero_le _
    obtain ⟨x, hxt, hz'x⟩ := mem_iUnion₂.1 (hcover hz'T)
    have hzx : z ∈ PiNat.cylinder x (n x) := by
      rw [PiNat.mem_cylinder_iff] at hz'x ⊢
      intro i hi
      have him : i < m := lt_of_lt_of_le hi (hnm x hxt)
      have := hz'x i hi
      simp only [z', him, ite_true] at this
      exact this
    exact hn x (htT hxt) hzx
  have hycl := mem_iInter.1 hy m
  have : (V ∩ f '' {x | ∀ i < m, x i ≤ k i}).Nonempty :=
    mem_closure_iff.1 hycl V hV (hyV rfl)
  obtain ⟨w, hwV, hwU⟩ := this
  exact hUV.ne_of_mem (hsub hwU) hwV rfl

/-- **Subgoal** (Thm 4.2.1 route, P4.2d): for finite `μ` and `ε > 0` there are bounds `k_i`
with `μ(range f) ≤ μ(f({x_i ≤ k_i, i < m})) + ε` for every `m`. -/
theorem exists_bounds_measure_image_ge {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ]
    (f : (ℕ → ℕ) → X) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ k : ℕ → ℕ, ∀ m, μ (range f) ≤ μ (f '' {x | ∀ i < m, x i ≤ k i}) + ε := by
  obtain ⟨ε', hε'0, hε'⟩ := ENNReal.exists_pos_sum_of_countable hε ℕ
  -- one step: for any `S` and level `m`, some bound `k` loses at most `ε' m`
  have step : ∀ (m : ℕ) (S : Set (ℕ → ℕ)), ∃ k : ℕ,
      μ (f '' S) ≤ μ (f '' (S ∩ {x | x m ≤ k})) + ε' m := by
    intro m S
    by_cases h0 : μ (f '' S) = 0
    · exact ⟨0, by rw [h0]; exact zero_le⟩
    have hlt : μ (f '' S) - ε' m < μ (f '' S) :=
      ENNReal.sub_lt_self (measure_ne_top _ _) h0 (by simpa using (hε'0 m).ne')
    obtain ⟨k, hk⟩ := lt_iSup_iff.1 (hlt.trans_eq (measure_image_eq_iSup_bounded μ f S m))
    exact ⟨k, (tsub_le_iff_right.1 hk.le)⟩
  choose c hc using step
  let S : ℕ → Set (ℕ → ℕ) := fun m => Nat.rec univ (fun m Sm => Sm ∩ {x | x m ≤ c m Sm}) m
  have hS0 : S 0 = univ := rfl
  have hSs : ∀ m, S (m + 1) = S m ∩ {x | x m ≤ c m (S m)} := fun m => rfl
  refine ⟨fun m => c m (S m), fun m => ?_⟩
  have hSeq : ∀ m, S m = {x | ∀ i < m, x i ≤ c i (S i)} := by
    intro m
    induction m with
    | zero => simp [hS0]
    | succ m ih =>
      rw [hSs]
      ext x
      have hx : x ∈ S m ↔ ∀ i < m, x i ≤ c i (S i) := by rw [ih]; rfl
      rw [mem_inter_iff, hx]
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h1 i hi
        · exact h2
      · intro h
        exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h m (Nat.lt_succ_self m)⟩
  have key : ∀ m, μ (range f) ≤ μ (f '' S m) + ∑ i ∈ Finset.range m, (ε' i : ℝ≥0∞) := by
    intro m
    induction m with
    | zero => simp [hS0, image_univ]
    | succ m ih =>
      rw [Finset.sum_range_succ, hSs]
      calc μ (range f) ≤ μ (f '' S m) + ∑ i ∈ Finset.range m, (ε' i : ℝ≥0∞) := ih
        _ ≤ μ (f '' (S m ∩ {x | x m ≤ c m (S m)})) + ε' m +
            ∑ i ∈ Finset.range m, (ε' i : ℝ≥0∞) := by gcongr; exact hc m (S m)
        _ = _ := by ring
  rw [← hSeq]
  calc μ (range f) ≤ μ (f '' S m) + ∑ i ∈ Finset.range m, (ε' i : ℝ≥0∞) := key m
    _ ≤ μ (f '' S m) + ε := by
        gcongr
        exact (ENNReal.sum_le_tsum _).trans hε'.le

/-- **Subgoal** (Thm 4.2.1 route, P4.2f; Lusin–Choquet): an analytic set has compact subsets of
measure within `ε` of its (outer) measure, for finite Borel `μ` on a Hausdorff space. -/
theorem exists_compact_subset_measure_ge {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {s : Set X}
    (hs : AnalyticSet s) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K ⊆ s, IsCompact K ∧ μ s ≤ μ K + ε := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact ⟨∅, le_rfl, isCompact_empty, by simp⟩
  obtain ⟨k, hk⟩ := exists_bounds_measure_image_ge μ f hε
  set T := {x : ℕ → ℕ | ∀ i, x i ≤ k i}
  refine ⟨f '' T, image_subset_range _ _, (isCompact_boundedSeqs k).image hf, ?_⟩
  set C : ℕ → Set X := fun m => closure (f '' {x | ∀ i < m, x i ≤ k i})
  have hCanti : Antitone C := fun a b hab => closure_mono (image_mono fun x hx i hi =>
    hx i (lt_of_lt_of_le hi hab))
  have hCm : ∀ m, NullMeasurableSet (C m) μ := fun m =>
    isClosed_closure.measurableSet.nullMeasurableSet
  have hinter : μ (⋂ m, C m) = ⨅ m, μ (C m) :=
    hCanti.measure_iInter hCm ⟨0, measure_ne_top _ _⟩
  calc μ (range f) ≤ (⨅ m, μ (C m)) + ε := by
        rw [ENNReal.iInf_add]
        exact le_iInf fun m => (hk m).trans (by gcongr; exact subset_closure)
    _ = μ (⋂ m, C m) + ε := by rw [hinter]
    _ ≤ μ (f '' T) + ε := by gcongr; exact iInter_closure_image_subset hf k

/-- **Subgoal** (Thm 4.2.1 route, P4.2; Lusin's theorem [Kechris, *Classical Descriptive Set
Theory*, Thm 21.10]): analytic subsets of a Polish space are universally measurable, in particular
null-measurable for every finite Borel measure. Not in Mathlib (which only has
`AnalyticSet.measurableSet_of_compl`). -/
theorem nullMeasurableSet_of_analyticSet {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {s : Set X}
    (hs : MeasureTheory.AnalyticSet s) : NullMeasurableSet s μ := by
  exact nullMeasurableSet_of_forall_compact μ fun _ hε => exists_compact_subset_measure_ge μ hs hε

/-- **Subgoal** ([Fuk93, Thm 4.2.1] route, P4; analytic sets are universally measurable): the
hitting event of a Borel set is `ℙ_y`-null-measurable. -/
theorem nullMeasurableSet_hitEvent {S : Set (Rd d)} (hS : MeasurableSet S) (y : Rd d) :
    NullMeasurableSet (hitEvent d T S) (CanonicalWienerSpace.P (T := T) y) := by
  have := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) y
  exact nullMeasurableSet_of_analyticSet _ (analyticSet_hitEvent hS)

/-- **Subgoal** (Thm 4.2.1 route, P3): a.e.-non-hitting on `[0,T]` gives a.e.-non-hitting on
`[0,T']`, `0 ≤ T' ≤ T` (M3). -/
theorem ae_hitting_horizon_mono {T' : ℝ} (hT' : 0 ≤ T') (h' : T' ≤ T) {S : Set (Rd d)}
    (hS : MeasurableSet S) (h : ∀ᵐ y, CanonicalWienerSpace.P (T := T) y (hitEvent d T S) = 0) :
    ∀ᵐ y, CanonicalWienerSpace.P (T := T') y (hitEvent d T' S) = 0 := by
  have := @map_restrictPath
  have := @nullMeasurableSet_hitEvent
  filter_upwards [h] with y hy
  have hr : Measurable (restrictPath (d := d) h') :=
    measurable_of_eval fun s => ContinuousMap.measurable_eval _
  have hA : NullMeasurableSet (hitEvent d T' S)
      ((CanonicalWienerSpace.P (T := T) y).map (restrictPath h')) := by
    rw [map_restrictPath hT' h' y]; exact nullMeasurableSet_hitEvent hS y
  rw [← map_restrictPath hT' h' y, Measure.map_apply₀ hr.aemeasurable hA]
  refine measure_mono_null (fun ω hω => ?_) hy
  obtain ⟨t, ht⟩ := hω
  exact ⟨⟨t, t.2.1, t.2.2.trans h'⟩, ht⟩

/-- **Subgoal** (Thm 4.2.1 route, P5; Markov property at time `s > 0` and absolute
continuity of the law of `B(s)`): if an analytic `A` is `ℙ_z`-null for a.e. `z`, then
`θ_s^{-1} A` is `ℙ_x`-null for every `x`. Sketch: `A` is null-measurable for `Q = θ_s ℙ_x`, so it
has a measurable kernel `M ⊆ A` of full `Q`-measure; Markov gives `ℙ_x(θ_s⁻¹ M) = (P_s ℙ_·(M))(x)`
and `ℙ_z(M) = 0` a.e. (Hypothesis changed from "null-measurable for each `ℙ_z`" to "analytic",
which the hitting events of Borel sets satisfy, `analyticSet_hitEvent`.) -/
theorem measure_shift_preimage_eq_zero {s : ℝ} (hs : 0 < s) (hsT : s ≤ T)
    {A : Set (CanonicalWienerSpace d (T - s))} (hA : MeasureTheory.AnalyticSet A)
    (h0 : ∀ᵐ z, CanonicalWienerSpace.P (T := T - s) z A = 0) (x : Rd d) :
    CanonicalWienerSpace.P (T := T) x (shiftPath s hs.le ⁻¹' A) = 0 := by
  have hPx := CanonicalWienerSpace.isProbabilityMeasure_P (d := d) (T := T) x
  have hθc : Continuous (shiftPath (d := d) (T := T) s hs.le) :=
    ContinuousMap.continuous_precomp (Z := Rd d)
      (⟨fun u : Icc (0 : ℝ) (T - s) =>
        (⟨u + s, by linarith [u.2.1], by linarith [u.2.2]⟩ : Icc (0 : ℝ) T), by fun_prop⟩ :
        C(Icc (0 : ℝ) (T - s), Icc (0 : ℝ) T))
  have hθ := hθc.measurable
  set Q := (CanonicalWienerSpace.P (T := T) x).map (shiftPath s hs.le) with hQ
  -- Step 1: `A` is analytic, hence `Q`-null-measurable: a measurable `M ⊆ A` with `M = A` `Q`-a.e.
  obtain ⟨M, hMA, hMm, hMe⟩ :=
    (nullMeasurableSet_of_analyticSet Q hA).exists_measurable_subset_ae_eq
  -- Step 2: `ℙ_x(θ_s⁻¹ A) ≤ Q(A) = Q(M) = ℙ_x(θ_s⁻¹ M)`.
  have hle : CanonicalWienerSpace.P (T := T) x (shiftPath s hs.le ⁻¹' A) ≤ Q A :=
    Measure.le_map_apply hθ.aemeasurable A
  rw [← measure_congr hMe, hQ, Measure.map_apply hθ hMm] at hle
  -- Step 3: Markov property at time `s`: `ℙ_x(θ_s⁻¹ M) = (P_s ℙ_·(M))(x)`.
  have hf : Measurable (M.indicator (1 : CanonicalWienerSpace d (T - s) → ℝ≥0∞)) :=
    measurable_one.indicator hMm
  have hg : Measurable fun z => CanonicalWienerSpace.P (T := T - s) z M := by
    have := measurable_lintegral_P (d := d) (T := T - s) hf
    simpa only [lintegral_indicator_one hMm] using this
  have h1 := markov_property hs.le hsT (A := Set.univ) MeasurableSet.univ hf x
  simp only [Measure.restrict_univ, lintegral_indicator_one hMm] at h1
  rw [lintegral_B_eq_heatSemigroup hs hsT hg x] at h1
  have h2 : CanonicalWienerSpace.P (T := T) x (shiftPath s hs.le ⁻¹' M) =
      heatSemigroup d s (fun z => CanonicalWienerSpace.P (T := T - s) z M) x := by
    rw [← h1, ← lintegral_indicator_one (hθ hMm)]
    refine lintegral_congr fun ω => ?_
    by_cases h : shiftPath s hs.le ω ∈ M <;> simp [h]
  -- Step 4: `ℙ_z(M) ≤ ℙ_z(A) = 0` for a.e. `z`, so the heat integral vanishes.
  have hz : ∀ᵐ z, CanonicalWienerSpace.P (T := T - s) z M = 0 :=
    h0.mono fun z hz => measure_mono_null hMA hz
  have h3 : heatSemigroup d s (fun z => CanonicalWienerSpace.P (T := T - s) z M) x = 0 := by
    unfold heatSemigroup
    have hae : (fun z => ENNReal.ofReal (heatKernel d s (z - x)) *
        CanonicalWienerSpace.P (T := T - s) z M) =ᵐ[volume] 0 :=
      hz.mono fun z hz => by simp only [hz, mul_zero, Pi.zero_apply]
    rw [lintegral_congr_ae hae]
    exact lintegral_zero
  exact le_antisymm (hle.trans (h2.trans h3).le) bot_le

end brownianHitting

end WeakPathwiseIto
