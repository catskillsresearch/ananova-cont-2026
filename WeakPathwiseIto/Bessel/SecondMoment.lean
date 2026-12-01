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
at positive times with positive probability. The paper gives no proof (it cites [Fuk93, p. 25]);
this is the standard second-moment argument (e.g. Mörters–Peres, *Brownian Motion*, Thm 8.24),
written for the Bessel kernel `g_2 = g_1 ⋆ g_1`.

Fix `s = T/2`, a start `x` and `ε ∈ (0, 1]`. With the mollified density
`f_ε(z) = μ(B(z, ε)) / |B(0, ε)|` put `Z_ε = ∫_s^T f_ε(B_t) dt`.
* P3.3: `𝔼_x Z_ε ≥ c > 0` uniformly in `ε` (heat kernel bounded below on `[s,T] × bounded`);
* P3.4: `𝔼_x Z_ε² ≤ C < ∞` uniformly in `ε` (two-time Markov property P3.2, heat kernel bounded
  above for `t ≥ s`, truncated Green kernel `≤ 2e^{T/2} g_2 = 2e^{T/2} g_1 ⋆ g_1` P3.1, Tonelli,
  and `‖g_1 ⋆ f_ε‖_2 ≤ ‖g_1 ⋆ μ‖_2`);
* P3.5: Paley–Zygmund `(𝔼 Z)² ≤ 𝔼 Z² · ℙ(Z ≠ 0)`;
* P3.6–P3.7: `Z_ε ≠ 0` forces `B` within `ε` of `K` during `[s, T]`; these open events decrease
  as `ε ↓ 0` to a subset of `{B hits K during [s, T]}`, which thus has probability `≥ c²/C`.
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

/-- **Subgoal** (P3.1a): for `0 < s ≤ t ≤ T` and `‖w‖ ≤ R`,
`p_t(w) ≥ (2πT)^{-d/2} e^{-R²/(2s)}`. Sketch: both factors of `p_t(w)` are monotone in `t`. -/
theorem heatKernel_ge {s t R : ℝ} (hs : 0 < s) (hst : s ≤ t) (htT : t ≤ T) {w : Rd d}
    (hw : ‖w‖ ≤ R) :
    (2 * Real.pi * T) ^ (-(d : ℝ) / 2) * Real.exp (-R ^ 2 / (2 * s)) ≤ heatKernel d t w := by
  sorry

/-- **Subgoal** (P3.1b): for `0 < s ≤ t`, `p_t(w) ≤ (2πs)^{-d/2}`. Sketch: `e^{-|w|²/2t} ≤ 1`
and `(2πt)^{-d/2} ≤ (2πs)^{-d/2}`. -/
theorem heatKernel_le {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (w : Rd d) :
    heatKernel d t w ≤ (2 * Real.pi * s) ^ (-(d : ℝ) / 2) := by
  sorry

/-- **Subgoal** (P3.1c; subordination): off the origin,
`g_2(w) = ∫_0^∞ ½ e^{-r/2} p_r(w) dr`. Sketch: substitute `δ = 2πr` in the defining integral of
`g_2`: `e^{-π|w|²/δ} e^{-δ/4π} δ^{(2-d)/2} / (4π δ) dδ = ½ e^{-r/2} p_r(w) dr`. -/
theorem besselKernel_two_eq_lintegral_heatKernel {w : Rd d} (hw : w ≠ 0) :
    ENNReal.ofReal (besselKernel d 2 w) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2⁻¹ * Real.exp (-r / 2) * heatKernel d r w) := by
  sorry

/-- **Subgoal** (P3.1d; truncated Green kernel): off the origin,
`∫_0^T p_r(w) dr ≤ 2 e^{T/2} (g_1 ⋆ g_1)(w)`. Sketch: `1 ≤ e^{T/2} e^{-r/2}` on `(0, T)`, P3.1c,
and `g_1 ⋆ g_1 = g_2` off the origin (S0, `besselKernel_conv_eq_of_ne`). -/
theorem lintegral_heatKernel_le_conv {w : Rd d} (hw : w ≠ 0) :
    ∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal (heatKernel d r w) ≤
      ENNReal.ofReal (2 * Real.exp (T / 2)) *
        ∫⁻ v, ENNReal.ofReal (besselKernel d 1 (w - v)) * ENNReal.ofReal (besselKernel d 1 v) := by
  have := @besselKernel_two_eq_lintegral_heatKernel
  have := @besselCapacity.besselKernel_conv_eq_of_ne
  sorry

/-! ### P3.2: two-time Markov property -/

/-- **Subgoal** (P3.2a; M4 + M2): for `0 ≤ t < u ≤ T` and `A ∈ 𝓕_t`,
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

/-- **Subgoal** (P3.2b; P3.2a extended from indicators): for `0 ≤ t < u ≤ T`,
`𝔼_x[f(B_t) g(B_u)] = 𝔼_x[f(B_t) P_{u-t} g(B_t)]`. Sketch: `f ∘ B_t` is `𝓕_t`-measurable;
induction on simple functions (`Measurable.ennreal_induction`) from P3.2a, then monotone
convergence. -/
theorem lintegral_B_mul_B_eq {t u : ℝ} (ht : 0 ≤ t) (htu : t < u) (huT : u ≤ T)
    {f g : Rd d → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (x : Rd d) :
    ∫⁻ ω, f (CanonicalWienerSpace.B t ω) * g (CanonicalWienerSpace.B u ω)
        ∂CanonicalWienerSpace.P (T := T) x =
      ∫⁻ ω, f (CanonicalWienerSpace.B t ω) * heatSemigroup d (u - t) g (CanonicalWienerSpace.B t ω)
        ∂CanonicalWienerSpace.P (T := T) x := by
  have := @setLIntegral_B_eq_heatSemigroup
  sorry

/-! ### P3.3–P3.4: the two moments of `Z_ε` -/

/-- **Subgoal** (P3.3a; Tonelli): integrating a function against the mollified density averages
it over `ε`-balls: `∫ φ f_ε = ∫ (|B(0,ε)|⁻¹ ∫_{B(y,ε)} φ) dμ(y)`. Sketch: `μ(B(z,ε)) =
∫ 1_{|z - y| < ε} dμ(y)` and swap the integrals. -/
theorem lintegral_mul_mollified {ε : ℝ} {μ : Measure (Rd d)} [IsFiniteMeasure μ]
    {φ : Rd d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, φ z * mollified ε μ z =
      ∫⁻ y, (volume (Metric.ball (0 : Rd d) ε))⁻¹ * ∫⁻ z in Metric.ball y ε, φ z ∂μ := by
  sorry

/-- **Subgoal** (P3.3; first moment): for `0 < s < T` and `μ` finite, nonzero, carried by the
compact `K`, `𝔼_x Z_ε` is bounded below by a positive constant uniformly in `ε ∈ (0, 1]`.
Sketch: `𝔼_x Z_ε = ∫_s^T P_t f_ε(x) dt` (Tonelli, M2); by P3.3a `P_t f_ε(x)` is a `μ`-average
of ball averages of `p_t(· - x)` over points within `1` of `K`, which P3.1a bounds below by
`c₀ > 0`; so `𝔼_x Z_ε ≥ (T - s) c₀ μ(ℝ^d)`. -/
theorem exists_le_lintegral_occupation {s : ℝ} (hs : 0 < s) (hsT : s < T) {K : Set (Rd d)}
    (hK : IsCompact K) {μ : Measure (Rd d)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) (hμ : μ ≠ 0)
    (x : Rd d) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ ε ∈ Ioc (0 : ℝ) 1,
      c ≤ ∫⁻ ω, occupation s ε μ ω ∂CanonicalWienerSpace.P (T := T) x := by
  have := @heatKernel_ge
  have := @lintegral_mul_mollified
  sorry

/-- **Subgoal** (P3.4a; symmetrization): `(∫_I F)² = 2 ∫∫_{t < u} F(t) F(u)` for `F ≥ 0` on an
interval `I`. Sketch: Tonelli on `I × I`, split along the diagonal (null), swap on one half. -/
theorem lintegral_sq_eq_two_mul {a b : ℝ} {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ t in Ioo a b, F t) ^ 2 =
      2 * ∫⁻ t in Ioo a b, ∫⁻ u in Ioo t b, F t * F u := by
  sorry

/-- **Subgoal** (P3.4b; Tonelli, P3.2b, P3.1b): the second moment is controlled by the truncated
Green kernel: `𝔼_x Z_ε² ≤ 2 (2πs)^{-d/2} ∫∫ f_ε(z) f_ε(z') ∫_0^T p_r(z' - z) dr dz' dz`. Sketch:
P3.4a, then `𝔼_x[f(B_t) f(B_u)] = ∫ p_t(z - x) f(z) ∫ p_{u-t}(z' - z) f(z') dz' dz` (P3.2b, M2),
`p_t ≤ (2πs)^{-d/2}` for `t ≥ s` (P3.1b), and `∫_t^T p_{u-t} du ≤ ∫_0^T p_r dr`. -/
theorem lintegral_occupation_sq_le {s : ℝ} (hs : 0 < s) (hsT : s < T) {ε : ℝ}
    {μ : Measure (Rd d)} [IsFiniteMeasure μ] (x : Rd d) :
    ∫⁻ ω, occupation s ε μ ω ^ 2 ∂CanonicalWienerSpace.P (T := T) x ≤
      2 * ENNReal.ofReal ((2 * Real.pi * s) ^ (-(d : ℝ) / 2)) *
        ∫⁻ z, mollified ε μ z * ∫⁻ z', mollified ε μ z' *
          ∫⁻ r in Ioo (0 : ℝ) T, ENNReal.ofReal (heatKernel d r (z' - z)) := by
  have := @lintegral_sq_eq_two_mul
  have := @lintegral_B_mul_B_eq
  have := @lintegral_B_eq_heatSemigroup
  have := @heatKernel_le
  sorry

/-- **Subgoal** (P3.4c; Tonelli and `g_1(-v) = g_1(v)`):
`∫∫ f(z) f(z') (g_1 ⋆ g_1)(z' - z) dz' dz = ∫ (g_1 ⋆ f)²`. Sketch: expand the convolution,
substitute `w = z' - v`, and integrate `z` and `z'` first. -/
theorem lintegral_mul_conv_eq_sq {f : Rd d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z * ∫⁻ z', f z' * ∫⁻ v, ENNReal.ofReal (besselKernel d 1 (z' - z - v)) *
        ENNReal.ofReal (besselKernel d 1 v) =
      ∫⁻ w, (∫⁻ z, ENNReal.ofReal (besselKernel d 1 (w - z)) * f z) ^ 2 := by
  sorry

/-- **Subgoal** (P3.4d; Jensen): mollifying does not increase the energy:
`‖g_1 ⋆ f_ε‖_2² ≤ ‖g_1 ⋆ μ‖_2²`. Sketch: `g_1 ⋆ f_ε` is the average of the translates
`(g_1 ⋆ μ)(· - v)`, `v ∈ B(0, ε)`; Jensen (or Cauchy–Schwarz) for the square and translation
invariance of Lebesgue measure. -/
theorem lintegral_conv_mollified_sq_le {ε : ℝ} (hε : 0 < ε) {μ : Measure (Rd d)}
    [IsFiniteMeasure μ] :
    ∫⁻ w, (∫⁻ z, ENNReal.ofReal (besselKernel d 1 (w - z)) * mollified ε μ z) ^ 2 ≤
      ∫⁻ w, (∫⁻ y, ENNReal.ofReal (besselKernel d 1 (w - y)) ∂μ) ^ 2 := by
  sorry

/-- **Subgoal** (P3.4; second moment): for `0 < s < T`, `𝔼_x Z_ε²` is bounded uniformly in
`ε > 0` by a finite multiple of the energy. Sketch: P3.4b; the truncated Green kernel is
`≤ 2e^{T/2} g_1 ⋆ g_1` off the diagonal `z' = z`, a null set (P3.1d); then P3.4c and P3.4d. -/
theorem lintegral_occupation_sq_le_energy {s : ℝ} (hs : 0 < s) (hsT : s < T)
    {μ : Measure (Rd d)} [IsFiniteMeasure μ] (x : Rd d) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ ω, occupation s ε μ ω ^ 2 ∂CanonicalWienerSpace.P (T := T) x ≤
      2 * ENNReal.ofReal ((2 * Real.pi * s) ^ (-(d : ℝ) / 2)) *
        ENNReal.ofReal (2 * Real.exp (T / 2)) *
          ∫⁻ w, (∫⁻ y, ENNReal.ofReal (besselKernel d 1 (w - y)) ∂μ) ^ 2 := by
  have := @lintegral_occupation_sq_le
  have := @lintegral_heatKernel_le_conv
  have := @lintegral_mul_conv_eq_sq
  have := @lintegral_conv_mollified_sq_le
  sorry

/-! ### P3.5–P3.7: Paley–Zygmund and the limit `ε → 0` -/

/-- **Subgoal** (P3.5; Paley–Zygmund): for a probability measure `P` and measurable `Z ≥ 0`,
`(𝔼 Z)² ≤ 𝔼 Z² · P(Z ≠ 0)`. Sketch: `𝔼 Z = 𝔼[Z 1_{Z ≠ 0}]` and Cauchy–Schwarz (Hölder with
`p = q = 2`). -/
theorem lintegral_sq_le_mul_measure_ne_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Z : Ω → ℝ≥0∞} (hZ : Measurable Z) :
    (∫⁻ ω, Z ω ∂P) ^ 2 ≤ (∫⁻ ω, Z ω ^ 2 ∂P) * P {ω | Z ω ≠ 0} := by
  sorry

/-- **Subgoal** (P3.6a): if `f_ε(z) ≠ 0` for `μ` carried by `K`, then `z` is within `ε` of `K`.
Sketch: `μ(B(z, ε)) ≠ 0` and `μ(Kᶜ) = 0` give a point of `K` in `B(z, ε)`. -/
theorem exists_mem_dist_lt_of_mollified_ne_zero {ε : ℝ} {K : Set (Rd d)} {μ : Measure (Rd d)}
    (hμK : μ Kᶜ = 0) {z : Rd d} (hz : mollified ε μ z ≠ 0) : ∃ y ∈ K, dist z y < ε := by
  sorry

/-- **Subgoal** (P3.6b; P3.6a): if `Z_ε(ω) ≠ 0`, the path comes within `ε` of `K` at some time
in `[s, T]`. Sketch: a nonzero lintegral has a point where the integrand is nonzero; P3.6a. -/
theorem exists_near_of_occupation_ne_zero {s ε : ℝ} (hs : 0 ≤ s) {K : Set (Rd d)}
    {μ : Measure (Rd d)} (hμK : μ Kᶜ = 0) {ω : CanonicalWienerSpace d T}
    (hω : occupation s ε μ ω ≠ 0) :
    ∃ t : Icc (0 : ℝ) T, s ≤ (t : ℝ) ∧ ∃ y ∈ K, dist (ω t) y < ε := by
  have := @exists_mem_dist_lt_of_mollified_ne_zero
  sorry

/-- **Subgoal** (P3.7a): the event "the path comes within `ε` of `K` during `[s, T]`" is open in
the sup-norm topology. Sketch: if `dist (ω t) y < ε`, any `ω'` uniformly close to `ω` has
`dist (ω' t) y < ε` too. -/
theorem isOpen_near (s ε : ℝ) (K : Set (Rd d)) :
    IsOpen {ω : CanonicalWienerSpace d T |
      ∃ t : Icc (0 : ℝ) T, s ≤ (t : ℝ) ∧ ∃ y ∈ K, dist (ω t) y < ε} := by
  sorry

/-- **Subgoal** (P3.7b; compactness): a path that comes within `1/(n+1)` of the compact `K` during
`[s, T]` for every `n` visits `K` during `[s, T]`. Sketch: pick times `t_n` and points
`y_n ∈ K`; extract a subsequence with `t_n → t ∈ [s, T]` and `y_n → y ∈ K` (compactness);
continuity gives `ω t = y`. -/
theorem iInter_near_subset {s : ℝ} {K : Set (Rd d)} (hK : IsCompact K) :
    (⋂ n : ℕ, {ω : CanonicalWienerSpace d T |
      ∃ t : Icc (0 : ℝ) T, s ≤ (t : ℝ) ∧ ∃ y ∈ K, dist (ω t) y < 1 / ((n : ℝ) + 1)}) ⊆
      {ω | ∃ t : Icc (0 : ℝ) T, s ≤ (t : ℝ) ∧ ω t ∈ K} := by
  sorry

/-- **Subgoal** (P3.7; P3.3–P3.6, P3.7a–b): with `s = T/2`, the path visits `K` during `[s, T]`
with positive probability. Sketch: by P3.5, P3.6b and P3.3–P3.4, each event of P3.7b has
probability `≥ c²/C > 0` (`C < ∞` by finite energy); they are open (P3.7a) and decreasing, so
their intersection has probability `≥ c²/C`, and P3.7b. -/
theorem measure_visit_pos (hT : 0 < T) {K : Set (Rd d)} (hK : IsCompact K)
    {μ : Measure (Rd d)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) (hμ : μ ≠ 0)
    (hE : ∫⁻ x, (∫⁻ y, ENNReal.ofReal (besselKernel d 1 (x - y)) ∂μ) ^ 2 < ⊤) (x : Rd d) :
    CanonicalWienerSpace.P (T := T) x
      {ω | ∃ t : Icc (0 : ℝ) T, T / 2 ≤ (t : ℝ) ∧ ω t ∈ K} ≠ 0 := by
  have := @exists_le_lintegral_occupation
  have := @lintegral_occupation_sq_le_energy
  have := @lintegral_sq_le_mul_measure_ne_zero (CanonicalWienerSpace d T)
  have := @exists_near_of_occupation_ne_zero
  have := @isOpen_near
  have := @iInter_near_subset
  sorry

end brownianHitting

end WeakPathwiseIto
