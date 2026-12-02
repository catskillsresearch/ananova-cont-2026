/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Bessel.BesselSpace
public import WeakPathwiseIto.Bessel.NonnegPotential
public import WeakPathwiseIto.Bessel.NonnegPotentialBasic
public import Carleson.ToMathlib.RealInterpolation.Minkowski

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

/-- The Bessel `(α, p)`-capacity (Definition 2.7):
`B_{α,p}(E) := inf {‖h‖_p^p : g_α ⋆ h ≥ 1_E, h ≥ 0}`, over measurable `h ≥ 0` (elements of
`L^p`), with `g_α ⋆ h ∈ [0, ∞]` the extended-real potential `BesselSpace.nonnegPotential`. -/
def besselCapacity (d : ℕ) (α : ℝ) (p : ℝ≥0∞) (S : Set (Rd d)) : ℝ≥0∞ :=
  ⨅ (h : Rd d → ℝ) (_ : Measurable h) (_ : 0 ≤ h)
    (_ : ∀ x ∈ S, 1 ≤ BesselSpace.nonnegPotential d α h x),
    eLpNorm h p volume ^ p.toReal

namespace besselCapacity

variable {d : ℕ}

/-- `S` is `(α, p)`-polar: `B_{α,p}(S) = 0` (Definition 2.7). -/
def IsNull (d : ℕ) (α : ℝ) (p : ℝ≥0∞) (S : Set (Rd d)) : Prop := besselCapacity d α p S = 0

/-- **Subgoal** (Definition 2.7, countable subadditivity, step 1): for `α ≠ 0` the potential
`g_α ⋆ h ∈ [0, ∞]` is monotone under a.e. inequality of `h`. -/
theorem nonnegPotential_mono_ae {α : ℝ} (hα : α ≠ 0) {h₁ h₂ : Rd d → ℝ}
    (hle : ∀ᵐ y, ENNReal.ofReal (h₁ y) ≤ ENNReal.ofReal (h₂ y)) (x : Rd d) :
    BesselSpace.nonnegPotential d α h₁ x ≤ BesselSpace.nonnegPotential d α h₂ x := by
  simp only [BesselSpace.nonnegPotential, ite_eq_right hα]
  exact lintegral_mono_ae (hle.mono fun y hy => mul_le_mul_right hy _)

/-- **Subgoal** (Definition 2.7, countable subadditivity, step 2): for `0 < p < ∞`,
`‖h‖_p^p = ∫ |h|^p`. -/
theorem eLpNorm_rpow_eq {p : ℝ≥0∞} (hp : 0 < p.toReal) {h : Rd d → ℝ} (hh : Measurable h) :
    eLpNorm h p volume ^ p.toReal = ∫⁻ y, ‖h y‖ₑ ^ p.toReal := by
  have hp0 : p ≠ 0 := fun h0 => by simp [h0] at hp
  have hpt : p ≠ ⊤ := fun ht => by simp [ht] at hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hh.aestronglyMeasurable, ← ENNReal.rpow_mul,
    one_div,
    inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]

/-- **Subgoal** (Definition 2.7, countable subadditivity, step 3): when `p.toReal = 0`
(`p ∈ {0, ∞}`), every admissible value `‖h‖_p^0` is `1`, so `B_{α,p}(E) ≥ 1`. -/
theorem one_le_of_toReal_eq_zero {α : ℝ} {p : ℝ≥0∞} (hp : p.toReal = 0) (S : Set (Rd d)) :
    1 ≤ besselCapacity d α p S := by
  simp only [besselCapacity, hp, ENNReal.rpow_zero]
  exact le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_rfl

/-- **Subgoal** (Definition 2.7, countable subadditivity, step 4): `(sup_n a_n)^q ≤ ∑_n a_n^q`
for `q > 0`. -/
theorem iSup_rpow_le_tsum {q : ℝ} (hq : 0 < q) (a : ℕ → ℝ≥0∞) :
    (⨆ n, a n) ^ q ≤ ∑' n, a n ^ q := by
  rw [ENNReal.iSup_rpow_of_pos hq]
  exact iSup_le fun n => ENNReal.le_tsum (f := fun n => a n ^ q) n

/-- **Subgoal** (Definition 2.7, countable subadditivity, step 5): below any `c > B_{α,p}(E)`
there is an admissible `h`. -/
theorem exists_feasible_lt {α : ℝ} {p : ℝ≥0∞} {S : Set (Rd d)} {c : ℝ≥0∞}
    (hc : besselCapacity d α p S < c) :
    ∃ h : Rd d → ℝ, Measurable h ∧ 0 ≤ h ∧ (∀ x ∈ S, 1 ≤ BesselSpace.nonnegPotential d α h x) ∧
      eLpNorm h p volume ^ p.toReal < c := by
  simp only [besselCapacity, iInf_lt_iff] at hc
  obtain ⟨h, hm, h0, hS, hlt⟩ := hc
  exact ⟨h, hm, h0, hS, hlt⟩

/-- **Subgoal** (Definition 2.7, countable subadditivity, step 6): the admissible function
`sup_n h_n`, taken as `1` on the (null) set where the supremum is `∞`. -/
noncomputable def supFn (h : ℕ → Rd d → ℝ) (y : Rd d) : ℝ :=
  if ⨆ n, ENNReal.ofReal (h n y) = ⊤ then 1 else (⨆ n, ENNReal.ofReal (h n y)).toReal

/-- **Subgoal** (Definition 2.7, countable subadditivity, step 6): `sup_n h_n` is measurable,
nonnegative, dominates each `h_n` where finite, and `|sup_n h_n|^q ≤ ∑_n h_n^q`. -/
theorem supFn_props {h : ℕ → Rd d → ℝ} (hm : ∀ n, Measurable (h n)) :
    Measurable (supFn h) ∧ 0 ≤ supFn h ∧
      (∀ n y, ⨆ k, ENNReal.ofReal (h k y) ≠ ⊤ →
        ENNReal.ofReal (h n y) ≤ ENNReal.ofReal (supFn h y)) ∧
      ∀ {q : ℝ}, 0 < q → ∀ y, ‖supFn h y‖ₑ ^ q ≤ ∑' n, ENNReal.ofReal (h n y) ^ q := by
  have hH : Measurable fun y => ⨆ n, ENNReal.ofReal (h n y) :=
    Measurable.iSup fun n => (hm n).ennreal_ofReal
  refine ⟨Measurable.ite (measurableSet_eq_fun hH measurable_const) measurable_const
    hH.ennreal_toReal, fun y => ?_, fun n y hy => ?_, fun {q} hq y => ?_⟩
  · simp only [supFn, Pi.zero_apply]; split_ifs <;> simp
  · simp only [supFn, hy, ↓reduceIte, ENNReal.ofReal_toReal hy]
    exact le_iSup (fun n => ENNReal.ofReal (h n y)) n
  · refine le_trans ?_ (iSup_rpow_le_tsum hq _)
    simp only [supFn]
    split_ifs with hy
    · rw [hy, ENNReal.top_rpow_of_pos hq]; exact le_top
    · rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy]

/-- **Subgoal** (Definition 2.7, countable subadditivity [Fuk93]). Countable subadditivity of the
Bessel capacity [Fuk93]. -/
theorem iUnion_le (α : ℝ) (p : ℝ≥0∞) (S : ℕ → Set (Rd d)) :
    besselCapacity d α p (⋃ n, S n) ≤ ∑' n, besselCapacity d α p (S n) := by
  rcases (ENNReal.toReal_nonneg (a := p)).eq_or_lt with hp | hp
  · calc _ ≤ ⊤ := le_top
      _ = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      _ ≤ _ := ENNReal.tsum_le_tsum fun n => one_le_of_toReal_eq_zero hp.symm _
  by_cases htop : ∑' n, besselCapacity d α p (S n) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  have hlt : ∀ n, besselCapacity d α p (S n) < besselCapacity d α p (S n) + δ n := fun n =>
    ENNReal.lt_add_right (ne_top_of_le_ne_top htop
      (ENNReal.le_tsum (f := fun n => besselCapacity d α p (S n)) n))
      (ENNReal.coe_ne_zero.2 (hδ n).ne')
  choose h hm h0 hS hval using fun n => exists_feasible_lt (hlt n)
  obtain ⟨hFm, hF0, hFge, hFle⟩ := supFn_props hm
  have hsum : ∫⁻ y, ∑' n, ENNReal.ofReal (h n y) ^ p.toReal ≤
      ∑' n, besselCapacity d α p (S n) + ε := by
    calc ∫⁻ y, ∑' n, ENNReal.ofReal (h n y) ^ p.toReal
        = ∑' n, ∫⁻ y, ENNReal.ofReal (h n y) ^ p.toReal :=
          lintegral_tsum fun n => ((hm n).ennreal_ofReal.pow_const _).aemeasurable
      _ = ∑' n, eLpNorm (h n) p volume ^ p.toReal := by
          congr 1; funext n; rw [eLpNorm_rpow_eq hp (hm n)]
          congr 1; funext y; rw [Real.enorm_eq_ofReal (h0 n y)]
      _ ≤ ∑' n, (besselCapacity d α p (S n) + δ n) := ENNReal.tsum_le_tsum fun n => (hval n).le
      _ = ∑' n, besselCapacity d α p (S n) + ∑' n, (δ n : ℝ≥0∞) := ENNReal.tsum_add
      _ ≤ _ := by gcongr
  have hint : ∫⁻ y, ‖supFn h y‖ₑ ^ p.toReal ≤ ∑' n, besselCapacity d α p (S n) + ε :=
    (lintegral_mono fun y => hFle hp y).trans hsum
  have hfin : ∀ᵐ y, ⨆ n, ENNReal.ofReal (h n y) ≠ ⊤ := by
    have hlt' : ∫⁻ y, (⨆ n, ENNReal.ofReal (h n y)) ^ p.toReal < ⊤ := by
      refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hsum (ENNReal.add_lt_top.2
        ⟨Ne.lt_top htop, ENNReal.coe_lt_top⟩))
      exact lintegral_mono fun y => iSup_rpow_le_tsum hp _
    filter_upwards [ae_lt_top' (((Measurable.iSup fun n => (hm n).ennreal_ofReal).pow_const
      p.toReal).aemeasurable) hlt'.ne] with y hy
    exact fun h' => by rw [h', ENNReal.top_rpow_of_pos hp] at hy; exact lt_irrefl _ hy
  refine (iInf_le_of_le (supFn h) (iInf_le_of_le hFm (iInf_le_of_le hF0 (iInf_le_of_le
    (fun x hx => ?_) ?_))))
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    by_cases hα : α = 0
    · subst hα
      have := hS n x hn
      simp only [BesselSpace.nonnegPotential, ↓reduceIte] at this ⊢
      by_cases hy : ⨆ n, ENNReal.ofReal (h n x) = ⊤
      · simp [supFn, hy]
      · exact this.trans (hFge n x hy)
    · exact (hS n x hn).trans (nonnegPotential_mono_ae hα (hfin.mono fun y hy => hFge n y hy) x)
  · rw [eLpNorm_rpow_eq hp hFm]; exact hint

/-- **Subgoal** (Definition 2.7, countable unions). A countable union of `(α, p)`-polar sets is
`(α, p)`-polar. -/
theorem IsNull.iUnion {α : ℝ} {p : ℝ≥0∞} {S : ℕ → Set (Rd d)} (h : ∀ n, IsNull d α (p) (S n)) :
    IsNull d α p (⋃ n, S n) := by
  refine le_antisymm ((iUnion_le α p S).trans ?_) zero_le
  simp only [IsNull] at h
  simp [h]

/-- **Subgoal** (Definition 2.7 LSC, step 1: the subordination integrand
`e^{-π|z|²/δ} e^{-δ/(4π)} δ^{(α-d)/2}/δ` is nonincreasing in `|z|` for `δ > 0`). -/
theorem besselKernel_slice_le {α : ℝ} {z w : Rd d} (h : ‖w‖ ≤ ‖z‖) {δ : ℝ} (hδ : 0 < δ) :
    Real.exp (-Real.pi * ‖z‖ ^ 2 / δ) * Real.exp (-δ / (4 * Real.pi)) * δ ^ ((α - d) / 2) / δ ≤
      Real.exp (-Real.pi * ‖w‖ ^ 2 / δ) * Real.exp (-δ / (4 * Real.pi)) *
        δ ^ ((α - d) / 2) / δ := by
  have hsq : ‖w‖ * ‖w‖ ≤ ‖z‖ * ‖z‖ := mul_self_le_mul_self (norm_nonneg w) h
  have he : Real.exp (-Real.pi * ‖z‖ ^ 2 / δ) ≤ Real.exp (-Real.pi * ‖w‖ ^ 2 / δ) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hδ.le)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le) (Real.rpow_nonneg hδ.le _)) hδ.le

/-- **Subgoal** (Definition 2.7 LSC, step 2: `g_α` is lower semicontinuous, as an `ℝ≥0∞`-valued
function: at points where a dominating integrable slice exists (`z = 0` with an integrable slice,
or `z ≠ 0` using an a.e.-integrable slice at smaller radius from `besselKernel.integrable_uncurry`)
`g_α` is continuous by dominated convergence; elsewhere `g_α(z) = 0`). -/
theorem lowerSemicontinuous_besselKernel {α : ℝ} (hα : 0 < α) :
    LowerSemicontinuous fun z : Rd d => ENNReal.ofReal (besselKernel d α z) := by
  intro z
  set k : Rd d → ℝ → ℝ := fun z δ => Real.exp (-Real.pi * ‖z‖ ^ 2 / δ) *
    Real.exp (-δ / (4 * Real.pi)) * δ ^ ((α - d) / 2) / δ with hk
  have hknn : ∀ z, ∀ δ, 0 < δ → 0 ≤ k z δ := fun z δ hδ =>
    div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (Real.rpow_nonneg hδ.le _)) hδ.le
  -- continuity of the kernel at `z` from a dominating integrable slice
  have hcont : ∀ w : Rd d, ∀ U ∈ 𝓝 z, (∀ z' ∈ U, ‖w‖ ≤ ‖z'‖) →
      IntegrableOn (k w) (Ioi 0) →
        ContinuousAt (fun z => ENNReal.ofReal (besselKernel d α z)) z := by
    intro w U hU hUw hw
    refine ENNReal.continuous_ofReal.continuousAt.comp ?_
    unfold besselKernel
    refine continuousAt_const.mul ?_
    refine continuousAt_of_dominated (bound := k w) ?_ ?_ hw ?_
    · exact Eventually.of_forall fun z' => by
        have : Measurable (k z') := by rw [hk]; fun_prop
        exact this.aestronglyMeasurable
    · filter_upwards [hU] with z' hz'
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with δ hδ
      rw [Real.norm_of_nonneg (hknn z' δ hδ)]
      exact besselKernel_slice_le (hUw z' hz') hδ
    · exact Eventually.of_forall fun δ => by
        have : Continuous fun z => k z δ := by rw [hk]; fun_prop
        exact this.continuousAt
  by_cases hz : z = 0
  · by_cases hi : IntegrableOn (k z) (Ioi 0)
    · exact (hcont z univ univ_mem (fun z' _ => by rw [hz, norm_zero]; exact norm_nonneg _)
        hi).lowerSemicontinuousAt
    · have h0 : besselKernel d α z = 0 := by
        unfold besselKernel
        rw [integral_undef hi, mul_zero]
      intro s hs
      have hs' : s < ENNReal.ofReal (besselKernel d α z) := hs
      rw [h0, ENNReal.ofReal_zero] at hs'
      exact absurd hs' not_lt_zero
  · -- pick `w` with `‖w‖ < ‖z‖` and an integrable slice
    have hae0 := (besselKernel.integrable_uncurry (d := d) hα).prod_right_ae
    have hae : ∀ᵐ w : Rd d, IntegrableOn (k w) (Ioi 0) := by
      filter_upwards [hae0] with w hw
      exact hw
    have hpos : (volume : Measure (Rd d)) (Metric.ball (0 : Rd d) ‖z‖) ≠ 0 :=
      (Metric.measure_ball_pos (volume : Measure (Rd d)) (0 : Rd d) (norm_pos_iff.2 hz)).ne'
    have hnb : (ae ((volume : Measure (Rd d)).restrict (Metric.ball (0 : Rd d) ‖z‖))).NeBot :=
      ae_restrict_neBot.2 hpos
    have hboth : ∀ᵐ w ∂((volume : Measure (Rd d)).restrict (Metric.ball (0 : Rd d) ‖z‖)),
        IntegrableOn (k w) (Ioi 0) ∧ w ∈ Metric.ball (0 : Rd d) ‖z‖ :=
      (ae_restrict_of_ae hae).and (ae_restrict_mem Metric.isOpen_ball.measurableSet)
    obtain ⟨w, hw, hwb⟩ := hboth.exists
    have hwz : ‖w‖ < ‖z‖ := by simpa using hwb
    refine (hcont w {z' | ‖w‖ < ‖z'‖} ?_ (fun z' hz' => le_of_lt hz') hw).lowerSemicontinuousAt
    exact (isOpen_lt continuous_const continuous_norm).mem_nhds hwz

/-- **Subgoal** (Definition 2.7, the potential of `h ≥ 0` is lower semicontinuous for `α > 0`:
Fatou, `g_α` is continuous off `0` and lower semicontinuous at `0`). -/
theorem lowerSemicontinuous_nonnegPotential {α : ℝ} (hα : 0 < α) {h : Rd d → ℝ}
    (hm : Measurable h) (_h0 : 0 ≤ h) :
    LowerSemicontinuous (BesselSpace.nonnegPotential d α h) := by
  have hG := lowerSemicontinuous_besselKernel (d := d) hα
  have hGm : Measurable fun z : Rd d => ENNReal.ofReal (besselKernel d α z) := hG.measurable
  intro x t ht
  simp only [BesselSpace.nonnegPotential, hα.ne', ite_false] at ht ⊢
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨xs, hxs, hle⟩ := exists_seq_forall_of_frequently hcon
  simp only [not_lt] at hle
  have hpt : ∀ y, ENNReal.ofReal (besselKernel d α (x - y)) * ENNReal.ofReal (h y) ≤
      liminf (fun n => ENNReal.ofReal (besselKernel d α (xs n - y)) * ENNReal.ofReal (h y))
        atTop := by
    intro y
    refine le_of_not_gt fun hlt => ?_
    obtain ⟨s, hs2, hs⟩ := exists_between hlt
    by_cases hc : ENNReal.ofReal (h y) = 0
    · rw [hc, mul_zero] at hs; exact absurd hs not_lt_zero
    have hcf : ENNReal.ofReal (h y) ≠ ∞ := ENNReal.ofReal_ne_top
    have hs' : s / ENNReal.ofReal (h y) < ENNReal.ofReal (besselKernel d α (x - y)) :=
      (ENNReal.div_lt_iff (Or.inl hc) (Or.inl hcf)).2 hs
    have hev0 : ∀ᶠ z' in 𝓝 (x - y), s / ENNReal.ofReal (h y) <
        ENNReal.ofReal (besselKernel d α z') := hG (x - y) _ hs'
    have htend : Tendsto (fun n => xs n - y) atTop (𝓝 (x - y)) := hxs.sub_const y
    have hev := htend.eventually hev0
    have hev2 : ∀ᶠ n in atTop, s ≤ ENNReal.ofReal (besselKernel d α (xs n - y)) *
        ENNReal.ofReal (h y) := by
      filter_upwards [hev] with n hn
      exact ((ENNReal.div_lt_iff (Or.inl hc) (Or.inl hcf)).1 hn).le
    exact absurd (Filter.le_liminf_of_le (h := hev2)) (not_le.2 hs2)
  have hmeas : ∀ n, AEMeasurable (fun y => ENNReal.ofReal (besselKernel d α (xs n - y)) *
      ENNReal.ofReal (h y)) := fun n =>
    ((hGm.comp (measurable_const.sub measurable_id)).mul hm.ennreal_ofReal).aemeasurable
  have := (lintegral_mono hpt).trans (lintegral_liminf_le' hmeas)
  have h2 : liminf (fun n => ∫⁻ y, ENNReal.ofReal (besselKernel d α (xs n - y)) *
      ENNReal.ofReal (h y)) atTop ≤ t :=
    Filter.liminf_le_of_frequently_le' (Frequently.of_forall hle)
  exact absurd (this.trans h2) (not_le.2 ht)

/-- **Subgoal** (Definition 2.7, outer regularity of null sets): a `(1,2)`-null set lies in a
`(1,2)`-null `G_δ` set (`{g_1 ⋆ h > 1 - ε}` is open for feasible `h`). -/
theorem exists_isGδ_isNull {S : Set (Rd d)} (h : IsNull d 1 2 S) :
    ∃ S' : Set (Rd d), S ⊆ S' ∧ IsGδ S' ∧ IsNull d 1 2 S' := by
  have := @lowerSemicontinuous_nonnegPotential
  have hfeas : ∀ n : ℕ, ∃ hn : Rd d → ℝ, Measurable hn ∧ 0 ≤ hn ∧
      (∀ x ∈ S, 1 ≤ BesselSpace.nonnegPotential d 1 hn x) ∧
      eLpNorm hn 2 volume ^ (2 : ℝ≥0∞).toReal < (n : ℝ≥0∞)⁻¹ := fun n =>
    exists_feasible_lt (by rw [h]; exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  choose hn hnm hn0 hnS hnlt using hfeas
  set U : ℕ → Set (Rd d) := fun n => {x | 2⁻¹ < BesselSpace.nonnegPotential d 1 (hn n) x}
  have hUo : ∀ n, IsOpen (U n) := fun n =>
    (lowerSemicontinuous_nonnegPotential one_pos (hnm n) (hn0 n)).isOpen_preimage _
  refine ⟨⋂ n, U n, fun x hx => mem_iInter.2 fun n =>
    lt_of_lt_of_le (ENNReal.inv_lt_one.2 (by norm_num)) (hnS n x hx), IsGδ.iInter_of_isOpen hUo, ?_⟩
  have hbound : ∀ n : ℕ, besselCapacity d 1 2 (⋂ n, U n) ≤ 4 * (n : ℝ≥0∞)⁻¹ := by
    intro n
    have hfe : ∀ x ∈ ⋂ n, U n, 1 ≤ BesselSpace.nonnegPotential d 1 (fun y => 2 * hn n y) x := by
      intro x hx
      have hx' : 2⁻¹ < BesselSpace.nonnegPotential d 1 (hn n) x := mem_iInter.1 hx n
      rw [BesselSpace.nonnegPotential_const_mul one_ne_zero (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : ENNReal.ofReal 2 = 2 := by norm_num
      rw [h2]
      calc (1 : ℝ≥0∞) = 2 * 2⁻¹ := (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm
        _ ≤ 2 * BesselSpace.nonnegPotential d 1 (hn n) x := by gcongr
    have hle : besselCapacity d 1 2 (⋂ n, U n) ≤
        eLpNorm (fun y => 2 * hn n y) 2 volume ^ (2 : ℝ≥0∞).toReal :=
      iInf_le_of_le _ (iInf_le_of_le ((hnm n).const_mul 2) (iInf_le_of_le
        (fun y => mul_nonneg (by norm_num) (hn0 n y)) (iInf_le _ hfe)))
    refine hle.trans ?_
    have hsm : eLpNorm (fun y => 2 * hn n y) 2 volume = 2 * eLpNorm (hn n) 2 volume := by
      rw [show (fun y => 2 * hn n y) = (2 : ℝ) • hn n from rfl, eLpNorm_const_smul]
      congr 1
      simp [Real.enorm_eq_ofReal_abs]
    rw [hsm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    have h4 : (2 : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal = 4 := by
      simp only [ENNReal.toReal_ofNat]; rw [ENNReal.rpow_two]; norm_num
    rw [h4]
    gcongr
    exact (hnlt n).le
  have hlim : Tendsto (fun n : ℕ => 4 * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (by norm_num : (4 : ℝ≥0∞) ≠ ⊤))
    simpa using this
  exact le_antisymm (ge_of_tendsto' hlim hbound) bot_le

/-- **Subgoal** (Definition 2.7, L4.1: the capacity is monotone in the set). -/
theorem mono {α : ℝ} {p : ℝ≥0∞} {S T : Set (Rd d)} (hST : S ⊆ T) :
    besselCapacity d α p S ≤ besselCapacity d α p T := by
  unfold besselCapacity
  refine iInf_mono fun g => iInf_mono fun _ => iInf_mono fun _ => ?_
  exact iInf_mono' fun hT => ⟨fun x hx => hT x (hST hx), le_rfl⟩

/-- **Subgoal** ([AM71] for `d ≥ 3`, H1: near the origin the kernel `g_1` is bounded
below by the Riesz kernel, `g_1(z) ≥ c₀ |z|^{1-d}` for `0 < |z| ≤ 2`). -/
theorem besselKernel_one_ge_rpow : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ z : Rd d, z ≠ 0 → ‖z‖ ≤ 2 → c₀ * ‖z‖ ^ (1 - (d : ℝ)) ≤ besselKernel d 1 z := by
  set K : ℝ := ((4 * Real.pi) ^ ((1 : ℝ) / 2) * Real.Gamma ((1 : ℝ) / 2))⁻¹ *
    Real.pi ^ (((1 : ℝ) - (d : ℝ)) / 2) with hK_def
  have hK : 0 < K := mul_pos (inv_pos.2 (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.Gamma_pos_of_pos (by norm_num)))) (Real.rpow_pos_of_pos Real.pi_pos _)
  refine ⟨K * (Real.exp (-3) / 2), by positivity, fun z hz hz2 => ?_⟩
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · exact absurd (Subsingleton.elim z 0) hz
    · exact h
  have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hm := besselKernel.mul_eq_integral (d := d) (α := 1) hz
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  set r := ‖z‖ with hr_def
  set a : ℝ := ((d : ℝ) - 1) / 2 - 1 with ha_def
  have ha : -1 ≤ a := by rw [ha_def]; linarith
  set F : ℝ → ℝ := fun u => Real.exp (-u) * Real.exp (-r ^ 2 / (4 * u)) * u ^ a with hF
  have hFnn : ∀ u, 0 < u → 0 ≤ F u := fun u hu => by
    simp only [hF]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hu.le _)
  have hInt : IntegrableOn F (Ioi 0) := by
    refine Integrable.mono' ((Real.GammaIntegral_convergent (s := a + 2) (by linarith)).const_mul
      (4 / r ^ 2)) (show Measurable F by simp only [hF]; fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (0 : ℝ) < u := hu
    rw [Real.norm_of_nonneg (hFnn u hu')]
    simp only [hF]
    have hx : 0 < r ^ 2 / (4 * u) := by positivity
    have h1 : Real.exp (-r ^ 2 / (4 * u)) ≤ 4 * u / r ^ 2 := by
      have := Real.add_one_le_exp (r ^ 2 / (4 * u))
      calc Real.exp (-r ^ 2 / (4 * u)) = (Real.exp (r ^ 2 / (4 * u)))⁻¹ := by
            rw [neg_div, Real.exp_neg]
        _ ≤ (r ^ 2 / (4 * u))⁻¹ := inv_anti₀ hx (by linarith)
        _ = 4 * u / r ^ 2 := by rw [inv_div]
    have h2 := Real.rpow_nonneg hu'.le a
    have h3 := (Real.exp_pos (-u)).le
    have h4 : u * u ^ a = u ^ (a + 2 - 1) := by
      rw [show a + 2 - 1 = a + 1 by ring, Real.rpow_add_one hu'.ne', mul_comm]
    calc Real.exp (-u) * Real.exp (-r ^ 2 / (4 * u)) * u ^ a
        ≤ Real.exp (-u) * (4 * u / r ^ 2) * u ^ a := by gcongr
      _ = 4 / r ^ 2 * (Real.exp (-u) * (u * u ^ a)) := by ring
      _ = 4 / r ^ 2 * (Real.exp (-u) * u ^ (a + 2 - 1)) := by rw [h4]
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun u hu => lt_of_lt_of_le one_pos hu.1
  have hpow : ∀ u ∈ Icc (1 : ℝ) 2, (1 : ℝ) / 2 ≤ u ^ a := by
    intro u hu
    rcases le_or_gt 0 a with h0 | h0
    · have := Real.one_le_rpow hu.1 h0; linarith
    · have h3 : (2 : ℝ) ^ a ≤ u ^ a :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) hu.2 h0.le
      have h4 : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ a :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) ha
      rw [Real.rpow_neg_one] at h4
      linarith
  have hlow : ∀ u ∈ Icc (1 : ℝ) 2, Real.exp (-3) / 2 ≤ F u := by
    intro u hu
    have hu0 : 0 < u := hsub hu
    simp only [hF]
    have h1 : Real.exp (-2) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith [hu.2])
    have h2 : Real.exp (-1) ≤ Real.exp (-r ^ 2 / (4 * u)) := by
      apply Real.exp_le_exp.2
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
      nlinarith [hu.1, norm_nonneg z]
    have h5 : Real.exp (-3) = Real.exp (-2) * Real.exp (-1) := by
      rw [← Real.exp_add]; norm_num
    rw [h5]
    calc Real.exp (-2) * Real.exp (-1) / 2 = Real.exp (-2) * Real.exp (-1) * (1 / 2) := by ring
      _ ≤ Real.exp (-u) * Real.exp (-r ^ 2 / (4 * u)) * u ^ a := by
        gcongr
        exact hpow u hu
  have hI : Real.exp (-3) / 2 ≤ ∫ u in Ioi 0, F u := by
    have hstep1 : ∫ u in Icc (1 : ℝ) 2, F u ≤ ∫ u in Ioi 0, F u :=
      setIntegral_mono_set hInt
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact hFnn u hu)
        (Eventually.of_forall hsub)
    have hstep2 : ∫ u in Icc (1 : ℝ) 2, Real.exp (-3) / 2 ≤ ∫ u in Icc (1 : ℝ) 2, F u :=
      setIntegral_mono_on (continuousOn_const.integrableOn_compact isCompact_Icc)
        (hInt.mono_set hsub) measurableSet_Icc hlow
    have hval : ∫ u in Icc (1 : ℝ) 2, Real.exp (-3) / 2 = Real.exp (-3) / 2 := by
      simp; norm_num
    linarith
  have hm' : r ^ ((d : ℝ) - 1) * besselKernel d 1 z = K * ∫ u in Ioi 0, F u := by
    rw [hm, hK_def]
  have hKI := mul_le_mul_of_nonneg_left hI hK.le
  have hrp : 0 < r ^ ((d : ℝ) - 1) := Real.rpow_pos_of_pos hr _
  have hinv : r ^ (1 - (d : ℝ)) = (r ^ ((d : ℝ) - 1))⁻¹ := by
    rw [← Real.rpow_neg hr.le]; congr 1; ring
  rw [hinv, ← div_eq_mul_inv, div_le_iff₀ hrp]
  linarith [hm', hKI]

/-- **Subgoal** ([AM71] for `d ≥ 3`, H2: small balls have `(1,2)`-capacity
`≲ r^{d-2}`, tested with `h = (c₀ 2^{1-d} |B_1| r)⁻¹ 1_{B(c, r)}`). -/
theorem besselCapacity_closedBall_le (hd : 3 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (c : Rd d) (r : ℝ), 0 < r → r ≤ 1 →
      besselCapacity d 1 2 (Metric.closedBall c r) ≤ ENNReal.ofReal (C * r ^ ((d : ℝ) - 2)) := by
  obtain ⟨c₀, hc₀, hg⟩ := besselKernel_one_ge_rpow (d := d)
  have hd1 : 1 ≤ d := by omega
  have : Nontrivial (Rd d) := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  set V : ℝ := volume.real (Metric.ball (0 : Rd d) 1) with hVdef
  have hV : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne
  have hvol : ∀ x : Rd d, ∀ ρ : ℝ, 0 ≤ ρ →
      volume (Metric.closedBall x ρ) = ENNReal.ofReal (ρ ^ d * V) := by
    intro x ρ hρ
    rw [Measure.addHaar_closedBall _ _ hρ, finrank_euclideanSpace_fin, hVdef, Measure.real,
      ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  set q : ℝ := (2 : ℝ) ^ (1 - (d : ℝ)) with hqdef
  have hq : 0 < q := by positivity
  refine ⟨(c₀ ^ 2 * q ^ 2 * V)⁻¹, by positivity, fun c r hr hr1 => ?_⟩
  set A : ℝ := (c₀ * q * r * V)⁻¹ with hAdef
  have hA : 0 < A := by positivity
  set h : Rd d → ℝ := (Metric.closedBall c r).indicator (fun _ => A) with hhdef
  have hm : Measurable h := measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  have h0 : 0 ≤ h := fun y => indicator_nonneg (fun _ _ => hA.le) y
  have hrr : r ^ (1 - (d : ℝ)) * r ^ d = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]; simp
  have hS : ∀ x ∈ Metric.closedBall c r, 1 ≤ BesselSpace.nonnegPotential d 1 h x := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    unfold BesselSpace.nonnegPotential
    simp only [one_ne_zero, ↓reduceIte]
    set k : ℝ := c₀ * (2 * r) ^ (1 - (d : ℝ)) * A with hkdef
    have hk : 0 ≤ k := by positivity
    have h1 : k * (r ^ d * V) = 1 := by
      rw [hkdef, hAdef, Real.mul_rpow (by norm_num) hr.le, ← hqdef]
      have : c₀ * (q * r ^ (1 - (d : ℝ))) * (c₀ * q * r * V)⁻¹ * (r ^ d * V) =
          c₀ * q * (r ^ (1 - (d : ℝ)) * r ^ d) * V * (c₀ * q * r * V)⁻¹ := by ring
      rw [this, hrr]; field_simp
    calc (1 : ℝ≥0∞) = ENNReal.ofReal k * volume (Metric.closedBall c r) := by
          rw [hvol c r hr.le, ← ENNReal.ofReal_mul hk, h1, ENNReal.ofReal_one]
      _ = ∫⁻ y, (Metric.closedBall c r).indicator (fun _ => ENNReal.ofReal k) y := by
          rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet, mul_comm]
      _ ≤ _ := lintegral_mono_ae ?_
    filter_upwards [Measure.ae_ne volume x] with y hyx
    by_cases hy : y ∈ Metric.closedBall c r
    · rw [indicator_of_mem hy]
      have hhy : h y = A := by simp [hhdef, indicator_of_mem hy]
      rw [hhy, hkdef, ENNReal.ofReal_mul (by positivity)]
      gcongr
      have hxy : ‖x - y‖ ≤ 2 * r := by
        have := norm_sub_le_norm_sub_add_norm_sub x c y
        rw [norm_sub_rev c y] at this
        rw [Metric.mem_closedBall, dist_eq_norm] at hy; linarith
      have hxy0 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx.symm)
      refine le_trans ?_ (hg (x - y) (sub_ne_zero.2 hyx.symm) (by linarith))
      gcongr c₀ * ?_
      exact Real.rpow_le_rpow_of_nonpos hxy0 hxy (by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        linarith)
    · rw [indicator_of_notMem hy]; exact bot_le
  refine (iInf_le_of_le h (iInf_le_of_le hm (iInf_le_of_le h0 (iInf_le_of_le hS ?_))))
  refine le_of_eq ?_
  have hp : eLpNorm h 2 volume ^ (2 : ℝ≥0∞).toReal = ∫⁻ y, ‖h y‖ₑ ^ (2 : ℝ) := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := 2) two_ne_zero
      hm.aestronglyMeasurable
  rw [hp]
  have hpt : ∀ y, ‖h y‖ₑ ^ (2 : ℝ) =
      (Metric.closedBall c r).indicator (fun _ => ENNReal.ofReal (A ^ 2)) y := by
    intro y
    rw [Real.enorm_of_nonneg (h0 y), ENNReal.ofReal_rpow_of_nonneg (h0 y) (by norm_num),
      Real.rpow_two]
    by_cases hy : y ∈ Metric.closedBall c r
    · simp [hhdef, indicator_of_mem hy]
    · simp [hhdef, indicator_of_notMem hy]
  simp_rw [hpt]
  rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet, hvol c r hr.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hr2 : r ^ ((d : ℝ) - 2) = r ^ d / r ^ 2 := by
    rw [Real.rpow_sub hr, Real.rpow_natCast, Real.rpow_two]
  rw [hr2, hAdef]
  field_simp

/-- **Subgoal** ([AM71] for `d ≥ 3`, H3: an `𝓗^s`-null set, `s > 0`, has
countable covers by closed balls of radii `r_n ≤ 1` with `∑ r_n^s` arbitrarily small). -/
theorem exists_cover_of_hausdorff_null {s : ℝ} (hs : 0 < s) {S : Set (Rd d)}
    (h : μH[s] S = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℕ → Rd d) (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n ≤ 1) ∧
      S ⊆ ⋃ n, Metric.closedBall (c n) (r n) ∧
      ∑' n, ENNReal.ofReal (r n ^ s) < ENNReal.ofReal ε := by
  -- a `1/2`-fine cover with small `∑ diam^s`
  have hinf : (⨅ (t : ℕ → Set (Rd d)) (_ : S ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ 2⁻¹),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) < ENNReal.ofReal (ε / 2) := by
    have := le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) =>
      ⨅ (t : ℕ → Set (Rd d)) (_ : S ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ r),
        ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) (2⁻¹ : ℝ≥0∞) (by simp)
    rw [← Measure.hausdorffMeasure_apply, h] at this
    exact lt_of_le_of_lt this (by simp; linarith)
  obtain ⟨t, hinf⟩ := iInf_lt_iff.1 hinf
  obtain ⟨hcov, hinf⟩ := iInf_lt_iff.1 hinf
  obtain ⟨hdiam, hsum⟩ := iInf_lt_iff.1 hinf
  -- small extra radii with `∑ δ_n = ε/2`
  set δ : ℕ → ℝ := fun n => ε / 4 * (1 / 2) ^ n with hδdef
  have hδ0 : ∀ n, 0 < δ n := fun n => by positivity
  set σ : ℕ → ℝ := fun n => min (1 / 2) (δ n ^ s⁻¹) with hσdef
  have hσ0 : ∀ n, 0 < σ n := fun n => lt_min (by norm_num) (Real.rpow_pos_of_pos (hδ0 n) _)
  have hσs : ∀ n, σ n ^ s ≤ δ n := fun n => by
    calc σ n ^ s ≤ (δ n ^ s⁻¹) ^ s :=
          Real.rpow_le_rpow (hσ0 n).le (min_le_right _ _) hs.le
      _ = δ n := Real.rpow_inv_rpow (hδ0 n).le hs.ne'
  have hδsum : ∑' n, ENNReal.ofReal (δ n) = ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (hδ0 n).le)]
    · congr 1
      simp only [hδdef]
      rw [tsum_mul_left, tsum_geometric_two]; ring
    · exact (summable_geometric_two).mul_left _
  have hfin : ∀ n, Metric.ediam (t n) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top (by simp) (hdiam n)
  set D : ℕ → ℝ := fun n => (Metric.ediam (t n)).toReal with hDdef
  have hD0 : ∀ n, 0 ≤ D n := fun n => ENNReal.toReal_nonneg
  have hD1 : ∀ n, D n ≤ 1 / 2 := fun n => by
    have := ENNReal.toReal_mono (by simp) (hdiam n)
    simpa [hDdef] using this
  classical
  set c : ℕ → Rd d := fun n => if hn : (t n).Nonempty then hn.some else 0 with hcdef
  refine ⟨c, fun n => max (D n) (σ n), fun n => ⟨lt_max_of_lt_right (hσ0 n),
    max_le (by linarith [hD1 n]) (min_le_left _ _ |>.trans (by norm_num))⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov hx)
    have hne : (t n).Nonempty := ⟨x, hn⟩
    refine mem_iUnion.2 ⟨n, ?_⟩
    have hc : c n = hne.some := by simp [hcdef, hne]
    rw [Metric.mem_closedBall, hc]
    refine le_trans ?_ (le_max_left _ _)
    exact Metric.dist_le_diam_of_mem' (hfin n) hn hne.some_mem
  · have hterm : ∀ n, ENNReal.ofReal (max (D n) (σ n) ^ s) ≤
        (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) + ENNReal.ofReal (δ n) := by
      intro n
      have hDs : ENNReal.ofReal (D n ^ s) ≤ ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s := by
        by_cases hne : (t n).Nonempty
        · refine le_trans (le_of_eq ?_) (le_iSup (fun _ : (t n).Nonempty => _) hne)
          rw [← ENNReal.ofReal_rpow_of_nonneg (hD0 n) hs.le, hDdef]
          simp only
          rw [ENNReal.ofReal_toReal (hfin n)]
        · have : t n = ∅ := not_nonempty_iff_eq_empty.1 hne
          simp [hDdef, this, Real.zero_rpow hs.ne']
      refine le_trans ?_ (add_le_add hDs le_rfl)
      rw [← ENNReal.ofReal_add (by positivity) (hδ0 n).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 0 ≤ D n ^ s := Real.rpow_nonneg (hD0 n) _
      rcases le_total (D n) (σ n) with hle | hle
      · rw [max_eq_right hle]; linarith [hσs n]
      · rw [max_eq_left hle]; linarith [(hδ0 n).le]
    calc ∑' n, ENNReal.ofReal (max (D n) (σ n) ^ s)
        ≤ ∑' n, ((⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) + ENNReal.ofReal (δ n)) :=
          ENNReal.tsum_le_tsum hterm
      _ = (∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) + ENNReal.ofReal (ε / 2) := by
          rw [ENNReal.tsum_add, hδsum]
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hsum
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **Subgoal** ([AM71], `𝓗^{d-2}`-null sets are `(1,2)`-null for `d ≥ 3`: sets of finite
`𝓗^{d-βq}` measure have zero `(β,q)`-capacity, `q > 1`, `βq < d`). -/
theorem isNull_one_two_of_hausdorff (hd : 3 ≤ d) {S : Set (Rd d)}
    (h : μH[(d : ℝ) - 2] S = 0) : IsNull d 1 2 S := by
  obtain ⟨C, hC0, hC⟩ := besselCapacity_closedBall_le hd
  have hs : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  show besselCapacity d 1 2 S = 0
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  obtain ⟨c, r, hr, hS, hsum⟩ := exists_cover_of_hausdorff_null hs h (ε := (ε : ℝ) / C)
    (by positivity)
  calc besselCapacity d 1 2 S ≤ besselCapacity d 1 2 (⋃ n, Metric.closedBall (c n) (r n)) :=
        mono hS
    _ ≤ ∑' n, besselCapacity d 1 2 (Metric.closedBall (c n) (r n)) := iUnion_le _ _ _
    _ ≤ ∑' n, ENNReal.ofReal C * ENNReal.ofReal (r n ^ ((d : ℝ) - 2)) :=
        ENNReal.tsum_le_tsum fun n =>
          (hC _ _ (hr n).1 (hr n).2).trans (ENNReal.ofReal_mul hC0.le).le
    _ = ENNReal.ofReal C * ∑' n, ENNReal.ofReal (r n ^ ((d : ℝ) - 2)) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal ((ε : ℝ) / C) := by gcongr
    _ = ε := by
        rw [← ENNReal.ofReal_mul hC0.le, mul_div_cancel₀ _ hC0.ne', ENNReal.ofReal_coe_nnreal]

/-- **Subgoal** ([AM71] in dimensions `d ≤ 2`, L1: for `d ≤ 1` the kernel `g_2` is largest at
the origin, hence bounded). -/
theorem besselKernel_two_le_zero (hd : d ≤ 1) (x : Rd d) :
    besselKernel d 2 x ≤ besselKernel d 2 0 := by
  have hdR : (d : ℝ) ≤ 1 := by exact_mod_cast hd
  unfold besselKernel
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (mul_pos (Real.rpow_pos_of_pos
    (by positivity) _) (Real.Gamma_pos_of_pos (by norm_num))).le)
  have hint : IntegrableOn (fun δ : ℝ => Real.exp (-Real.pi * ‖(0 : Rd d)‖ ^ 2 / δ) *
      Real.exp (-δ / (4 * Real.pi)) * δ ^ ((2 - (d : ℝ)) / 2) / δ) (Ioi 0) := by
    refine (besselKernel.integrableOn_profile (α := 2 - (d : ℝ)) (by linarith)).congr_fun
      (fun δ hδ => ?_) measurableSet_Ioi
    have hδ' : (0 : ℝ) < δ := hδ
    beta_reduce
    rw [Real.rpow_sub_one hδ'.ne', Real.rpow_one,
      show -(1 / (4 * Real.pi)) * δ = -δ / (4 * Real.pi) by ring]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, Real.exp_zero, one_mul]
    ring
  refine integral_mono_of_nonneg ?_ hint ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with δ hδ
    have hδ' : (0 : ℝ) < δ := hδ
    exact div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (Real.rpow_nonneg hδ'.le _)) hδ'.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with δ hδ
    exact besselKernel_slice_le (by simp) hδ

/-- **Subgoal** ([AM71] in dimensions `d ≤ 2`, L2: for `d ≤ 1` only `∅` is `(2,1)`-null, since
`g_2 ⋆ h ≤ g_2(0) ‖h‖_1`). -/
theorem eq_empty_of_isNull_two_one_low (hd : d ≤ 1) {S : Set (Rd d)} (h : IsNull d 2 1 S) :
    S = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  set M := besselKernel d 2 0
  have hM : 0 ≤ M := besselKernel.nonneg (by norm_num) 0
  have hc : besselCapacity d 2 1 S < ENNReal.ofReal (1 / (M + 1)) := by
    rw [show besselCapacity d 2 1 S = 0 from h]
    exact ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨g, hm, h0, hS, hlt⟩ := exists_feasible_lt hc
  rw [eLpNorm_rpow_eq (by simp) hm] at hlt
  have hX : ∫⁻ y, ‖g y‖ₑ ^ (1 : ℝ≥0∞).toReal = ∫⁻ y, ENNReal.ofReal (g y) :=
    lintegral_congr fun y => by simp [Real.enorm_of_nonneg (h0 y)]
  rw [hX] at hlt
  have hpot := hS x hx
  simp only [BesselSpace.nonnegPotential, OfNat.ofNat_ne_zero, ↓reduceIte] at hpot
  have hb : ∫⁻ y, ENNReal.ofReal (besselKernel d 2 (x - y)) * ENNReal.ofReal (g y) ≤
      ENNReal.ofReal M * ∫⁻ y, ENNReal.ofReal (g y) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    gcongr
    exact besselKernel_two_le_zero hd _
  have : (1 : ℝ≥0∞) < 1 :=
    calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal M * ∫⁻ y, ENNReal.ofReal (g y) := hpot.trans hb
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (1 / (M + 1)) := by gcongr
      _ = ENNReal.ofReal (M * (1 / (M + 1))) := (ENNReal.ofReal_mul hM).symm
      _ < 1 := ENNReal.ofReal_lt_one.2 (by rw [mul_one_div, div_lt_one (by linarith)]; linarith)
  exact lt_irrefl _ this

/-- **Subgoal** (Definition 2.7, L3: the empty set is `(α,2)`-null, witnessed by `h = 0`). -/
theorem isNull_empty_two (α : ℝ) : IsNull d α 2 ∅ := by
  refine nonpos_iff_eq_zero.1 ?_
  refine iInf_le_of_le 0 (iInf_le_of_le measurable_zero (iInf_le_of_le le_rfl
    (iInf_le_of_le (fun x hx => absurd hx (notMem_empty x)) ?_)))
  simp

/-- **Subgoal** ([AM71] in dimensions `d ≤ 2`, P1a: Gaussian slice in `L^q`,
`∫ e^{-qπ|x|²/δ} dx = (δ/q)^{d/2}`). -/
theorem lintegral_exp_slice_rpow {δ q : ℝ} (hδ : 0 < δ) (hq : 0 < q) :
    ∫⁻ x : Rd d, ENNReal.ofReal (Real.exp (-Real.pi * ‖x‖ ^ 2 / δ)) ^ q =
      ENNReal.ofReal ((δ / q) ^ ((d : ℝ) / 2)) := by
  have hδq : 0 < δ / q := div_pos hδ hq
  have h1 : ∀ x : Rd d, ENNReal.ofReal (Real.exp (-Real.pi * ‖x‖ ^ 2 / δ)) ^ q =
      ENNReal.ofReal (Real.exp (-Real.pi * ‖x‖ ^ 2 / (δ / q))) := by
    intro x
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq.le, ← Real.exp_mul]
    congr 2
    field_simp
  simp_rw [h1]
  have hint : Integrable (fun x : Rd d => Real.exp (-Real.pi * ‖x‖ ^ 2 / (δ / q))) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [besselKernel.integral_exp_slice hδq]
    exact (Real.rpow_pos_of_pos hδq _).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => (Real.exp_pos _).le), besselKernel.integral_exp_slice hδq]

/-- **Subgoal** ([AM71] in dimensions `d ≤ 2`, P1b: the Minkowski bound is finite,
`∫_0^∞ e^{-δ/(4π)} δ^{(2-d)/2 - 1} (δ/q)^{d/(2q)} dδ < ∞` as `(2-d)/2 + d/(2q) > 0`). -/
theorem lintegral_profile_rpow_lt_top (hd : d ≤ 2) {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ δ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-δ / (4 * Real.pi)) *
      δ ^ ((2 - (d : ℝ)) / 2) / δ * (δ / q) ^ ((d : ℝ) / 2 / q)) < ⊤ := by
  have hq0 : 0 < q := by linarith
  have hdR : (d : ℝ) ≤ 2 := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hs : -1 < (2 - (d : ℝ)) / 2 + (d : ℝ) / 2 / q - 1 := by
    rcases lt_or_eq_of_le hdR with h | h
    · have : 0 ≤ (d : ℝ) / 2 / q := by positivity
      linarith
    · rw [h]; have : 0 < (2 : ℝ) / 2 / q := by positivity
      linarith
  have hI := (integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos
    (show 0 < 1 / (4 * Real.pi) by positivity)).const_mul (q ^ (-((d : ℝ) / 2 / q)))
  refine Integrable.lintegral_lt_top (IntegrableOn.congr_fun hI (fun δ hδ => ?_) measurableSet_Ioi)
  have hδ' : (0 : ℝ) < δ := hδ
  rw [Real.div_rpow hδ'.le hq0.le, Real.rpow_neg hq0.le, Real.rpow_one,
    show -(1 / (4 * Real.pi)) * δ = -δ / (4 * Real.pi) by ring, Real.rpow_sub_one hδ'.ne',
    Real.rpow_add hδ']
  field_simp

/-- **Subgoal** ([AM71] in dimensions `d ≤ 2`, P1: `g_2 ∈ L^q` for every
`1 ≤ q < ∞`: Minkowski's integral inequality over the subordination formula, with P1a
and P1b). -/
theorem lintegral_besselKernel_two_rpow_lt_top (hd : d ≤ 2) {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ z, ENNReal.ofReal (besselKernel d 2 z) ^ q < ⊤ := by
  have hq0 : 0 < q := by linarith
  set A : ℝ := ((4 * Real.pi) ^ ((2 : ℝ) / 2) * Real.Gamma ((2 : ℝ) / 2))⁻¹ with hA_def
  have hA : 0 ≤ A := inv_nonneg.2 (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.Gamma_pos_of_pos (by norm_num))).le
  set w : ℝ → ℝ := fun δ => Real.exp (-δ / (4 * Real.pi)) * δ ^ ((2 - (d : ℝ)) / 2) / δ
    with hw
  have hw0 : ∀ δ ∈ Ioi (0 : ℝ), 0 ≤ w δ := fun δ hδ => by
    have hδ' : (0 : ℝ) < δ := hδ
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hδ'.le _)) hδ'.le
  set Φ : Rd d → ℝ → ℝ≥0∞ := fun x δ =>
    ENNReal.ofReal (Real.exp (-Real.pi * ‖x‖ ^ 2 / δ)) * ENNReal.ofReal (w δ) with hΦ
  have key : ∀ f : ℝ → ℝ, (∀ δ ∈ Ioi (0 : ℝ), 0 ≤ f δ) →
      ENNReal.ofReal (∫ δ in Ioi (0 : ℝ), f δ) ≤ ∫⁻ δ in Ioi (0 : ℝ), ENNReal.ofReal (f δ) := by
    intro f hf
    by_cases hi : IntegrableOn f (Ioi 0)
    · rw [ofReal_integral_eq_lintegral_ofReal hi
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hf))]
    · rw [integral_undef hi]; simp
  have hpt : ∀ x : Rd d, ENNReal.ofReal (besselKernel d 2 x) ≤
      ENNReal.ofReal A * ∫⁻ δ in Ioi (0 : ℝ), Φ x δ := by
    intro x
    unfold besselKernel
    rw [ENNReal.ofReal_mul hA]
    gcongr
    refine (key _ fun δ hδ => ?_).trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioi
      fun δ hδ => ?_))
    · have hδ' : (0 : ℝ) < δ := hδ
      exact div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (Real.rpow_nonneg hδ'.le _)) hδ'.le
    · simp only [hΦ, hw]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1; ring
  have hmeas : AEMeasurable (Function.uncurry Φ)
      ((volume : Measure (Rd d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine Measurable.aemeasurable ?_
    simp only [hΦ, hw, Function.uncurry_def]
    fun_prop
  have hinner : ∫⁻ δ in Ioi (0 : ℝ), (∫⁻ x, Φ x δ ^ q) ^ q⁻¹ =
      ∫⁻ δ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-δ / (4 * Real.pi)) *
        δ ^ ((2 - (d : ℝ)) / 2) / δ * (δ / q) ^ ((d : ℝ) / 2 / q)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun δ hδ => ?_
    have hδ' : (0 : ℝ) < δ := hδ
    simp only [hΦ]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top),
      lintegral_exp_slice_rpow hδ' hq0, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq0.le),
      ← ENNReal.rpow_mul, mul_inv_cancel₀ hq0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (div_pos hδ' hq0).le _)
        (inv_nonneg.2 hq0.le), ← Real.rpow_mul (div_pos hδ' hq0).le, mul_comm,
      ← ENNReal.ofReal_mul (hw0 δ hδ), div_eq_mul_inv ((d : ℝ) / 2) q]
  calc ∫⁻ z, ENNReal.ofReal (besselKernel d 2 z) ^ q
      ≤ ∫⁻ x, ENNReal.ofReal A ^ q * (∫⁻ δ in Ioi (0 : ℝ), Φ x δ) ^ q := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
        gcongr
        exact hpt x
    _ = ENNReal.ofReal A ^ q * ∫⁻ x, (∫⁻ δ in Ioi (0 : ℝ), Φ x δ) ^ q :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal A ^ q * (∫⁻ δ in Ioi (0 : ℝ), (∫⁻ x, Φ x δ ^ q) ^ q⁻¹) ^ q := by
        gcongr
        exact lintegral_lintegral_pow_swap_rpow hq hmeas
    _ < ⊤ := by
        rw [hinner]
        exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)
          (ENNReal.rpow_lt_top_of_nonneg hq0.le (lintegral_profile_rpow_lt_top hd hq).ne)

/-- **Subgoal** ([AM71] in dimensions `d ≤ 2`, P2: Hölder,
`g_2 ⋆ h (x) ≤ ‖g_2‖_{p'} ‖h‖_p` for `p > 1`). -/
theorem nonnegPotential_two_le_holder {p : ℝ} (hp : 1 < p) {h : Rd d → ℝ} (hm : Measurable h)
    (x : Rd d) :
    BesselSpace.nonnegPotential d 2 h x ≤
      (∫⁻ z, ENNReal.ofReal (besselKernel d 2 z) ^ p.conjExponent) ^ (1 / p.conjExponent) *
        (∫⁻ y, ENNReal.ofReal (h y) ^ p) ^ (1 / p) := by
  simp only [BesselSpace.nonnegPotential, OfNat.ofNat_ne_zero, ↓reduceIte]
  have hpq : p.conjExponent.HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have hk : AEMeasurable (fun y => ENNReal.ofReal (besselKernel d 2 (x - y))) :=
    (AEMeasurable.ennreal_ofReal (besselKernel.integrable (d := d) (α := 2)
      two_pos).aestronglyMeasurable.aemeasurable).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_left volume x)
  have hh : AEMeasurable (fun y => ENNReal.ofReal (h y)) :=
    (ENNReal.measurable_ofReal.comp hm).aemeasurable
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hk hh).trans_eq ?_
  congr 2
  exact lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (besselKernel d 2 z) ^ p.conjExponent) x

/-- **Subgoal** ([AM71] in dimensions `d ≤ 2`, P3: for `p > 1` only `∅` is
`(2,p)`-null, since by P1–P2 the potentials are bounded by `‖g_2‖_{p'} ‖h‖_p`). -/
theorem eq_empty_of_isNull_two_p_low (hd : d ≤ 2) {p : ℝ} (hp : 1 < p) {S : Set (Rd d)}
    (h : IsNull d 2 (ENNReal.ofReal p) S) : S = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  have hpq := Real.HolderConjugate.conjExponent hp
  set M := (∫⁻ z, ENNReal.ofReal (besselKernel d 2 z) ^ p.conjExponent) ^ (1 / p.conjExponent)
    with hM
  have hMt : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by have := hpq.symm.pos; positivity)
    (lintegral_besselKernel_two_rpow_lt_top hd hpq.symm.lt.le).ne
  set m := M.toReal with hm_def
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  set c : ℝ := 1 / (2 * (m + 1)) with hc_def
  have hc0 : 0 < c := by positivity
  have hcap : besselCapacity d 2 (ENNReal.ofReal p) S < ENNReal.ofReal (c ^ p) := by
    rw [show besselCapacity d 2 (ENNReal.ofReal p) S = 0 from h]
    exact ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hc0 _)
  obtain ⟨g, hgm, h0, hS, hlt⟩ := exists_feasible_lt hcap
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  rw [eLpNorm_rpow_eq (by rw [hpr]; linarith) hgm, hpr] at hlt
  have hX : ∫⁻ y, ‖g y‖ₑ ^ p = ∫⁻ y, ENNReal.ofReal (g y) ^ p :=
    lintegral_congr fun y => by rw [Real.enorm_of_nonneg (h0 y)]
  rw [hX] at hlt
  have hN : (∫⁻ y, ENNReal.ofReal (g y) ^ p) ^ (1 / p) < ENNReal.ofReal c := by
    calc (∫⁻ y, ENNReal.ofReal (g y) ^ p) ^ (1 / p) < (ENNReal.ofReal (c ^ p)) ^ (1 / p) :=
          ENNReal.rpow_lt_rpow hlt (one_div_pos.2 (by linarith))
      _ = ENNReal.ofReal c := by
          rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hc0 _), ← Real.rpow_mul hc0.le,
            mul_one_div_cancel (by linarith), Real.rpow_one]
  have hpot := (hS x hx).trans (nonnegPotential_two_le_holder hp hgm x)
  rw [← hM] at hpot
  have : (1 : ℝ≥0∞) < 1 :=
    calc (1 : ℝ≥0∞) ≤ M * (∫⁻ y, ENNReal.ofReal (g y) ^ p) ^ (1 / p) := hpot
      _ ≤ M * ENNReal.ofReal c := by gcongr
      _ = ENNReal.ofReal (m * c) := by
          rw [ENNReal.ofReal_mul hm0, hm_def, ENNReal.ofReal_toReal hMt]
      _ < 1 := ENNReal.ofReal_lt_one.2 (by
          rw [hc_def, mul_one_div, div_lt_one (by positivity)]; linarith)
  exact lt_irrefl _ this

/-- **Subgoal** ([AM71] in dimensions `d ≤ 2`, `(2,p)` case, `p > 1`: `2p > d`, so `g_2 ∈ L^{p'}`,
potentials are bounded and only `∅` is `(2,p)`-null). -/
theorem one_two_of_two_p_low (hd : d ≤ 2) {p : ℝ} (hp : 1 < p) {S : Set (Rd d)}
    (h : IsNull d 2 (ENNReal.ofReal p) S) : IsNull d 1 2 S := by
  rw [eq_empty_of_isNull_two_p_low hd hp h]
  exact isNull_empty_two 1

/-! ### `(2,1)`-null sets are `(1,2)`-null: the Adams–Meyers duality route

Divergence from the paper (flagged): Ananova–Cont cite [AM71, Thm. 1] for `p = 1`, but
Adams–Meyers (Indiana Univ. Math. J. 22 (1973), `sources/ADAMS-BesselPotentialsInclusion-1973.pdf`)
treat only `1 < p < ∞`, and at `p = 1` the Hausdorff-content comparison fails (their
Prop. 3.1, p. 890). We instead assemble their Cor. 2.2 (p. 885) at `p = 2`, `k = g_1`, with
the boundedness principle Thm. 2.3 (pp. 883–884) and the duality `B_{2,1} ≥ mass`
(S1), following the model of their proof of Thm. 2.1 (pp. 881–882). Measure potentials are
written as `g_1 ⋆ (g_1 ⋆ μ)` (AM's `k_1 ⋆ (k_2 ⋆ μ)^{1/(p-1)}` at `p = 2`) so that no value
of a kernel at the origin is ever used. Steps S4 and S6 follow N. G. Meyers, "A theory of
capacities for potentials of functions in Lebesgue classes", Math. Scand. 26 (1970) 255–292
(`sources/meyers1970.pdf`), whose theorems AM Props. 1.1–1.10 restate (Prop. 1.4 = Thm. 8,
1.8 = Thm. 13, 1.9 = Thm. 16 and Corollary, 1.10 = Corollary 2 to Thm. 9). -/

/-- The potential of a measure, `(g_β ⋆ μ)(z) = ∫ g_β(z - y) dμ(y) ∈ [0, ∞]` ([AM71] §1). -/
def measurePotential (d : ℕ) (β : ℝ) (μ : Measure (Rd d)) (z : Rd d) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (besselKernel d β (z - y)) ∂μ

/-- **Subgoal** (Lemma B.1 proof, AM route, S0a, our own step: the Beta integral
`B(1/2, 1/2) = Γ(1/2)² / Γ(1) = π`, as `∫_0^1 t^{-1/2} (1 - t)^{-1/2} dt = π`, used for the
semigroup law `g_1 ⋆ g_1 = g_2` (S0)). -/
theorem lintegral_Ioo_beta_half :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(1 / 2) : ℝ) * (1 - t) ^ (-(1 / 2) : ℝ)) =
      ENNReal.ofReal Real.pi := by
  set f : ℝ → ℝ := fun t => t ^ (-(1 / 2) : ℝ) * (1 - t) ^ (-(1 / 2) : ℝ) with hf
  have hB : Complex.betaIntegral (1 / 2) (1 / 2) = Real.pi := by
    have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := 1 / 2) (t := 1 / 2)
      (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.Gamma_one, one_mul,
      Complex.Gamma_one_half_eq, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2
        Real.pi_ne_zero), show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.cpow_one] at h
    exact h.symm
  have hint : ∫ t in Ioc (0 : ℝ) 1, f t = Real.pi := by
    have h2 : (Complex.betaIntegral (1 / 2) (1 / 2)) = ((∫ t in Ioc (0 : ℝ) 1, f t : ℝ) : ℂ) := by
      rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
        ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
      simp only [hf, Complex.ofReal_mul]
      rw [Complex.ofReal_cpow ht0, Complex.ofReal_cpow ht1]
      push_cast; ring_nf
    rw [hB] at h2
    exact_mod_cast h2.symm
  have hfi : IntegrableOn f (Ioc 0 1) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hint]; exact Real.pi_ne_zero
  have hnn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ f t := fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← hint,
    ofReal_integral_eq_lintegral_ofReal hfi ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall hnn))]

/-- **Subgoal** (Lemma B.1 proof, AM route, S0b1, our own step: the scaled Beta integral
`∫_0^s a^{-1/2} (s - a)^{-1/2} da = π` for `s > 0`, by `a = s t` and S0a). -/
theorem lintegral_Ioo_rpow_neg_half_mul_sub {s : ℝ} (hs : 0 < s) :
    ∫⁻ a in Ioo (0 : ℝ) s, ENNReal.ofReal (a ^ (-(1 / 2) : ℝ) * (s - a) ^ (-(1 / 2) : ℝ)) =
      ENNReal.ofReal Real.pi := by
  set f : ℝ → ℝ := fun t => t ^ (-(1 / 2) : ℝ) * (1 - t) ^ (-(1 / 2) : ℝ) with hf
  set fs : ℝ → ℝ := fun a => a ^ (-(1 / 2) : ℝ) * (s - a) ^ (-(1 / 2) : ℝ) with hfs
  have h01 : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (f t) = ENNReal.ofReal Real.pi :=
    lintegral_Ioo_beta_half
  have h01' : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (f t) = ENNReal.ofReal Real.pi := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact h01
  have hnn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ f t := fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
  have hint1 : ∫ t in Ioc (0 : ℝ) 1, f t = Real.pi := by
    have hfi : IntegrableOn f (Ioc 0 1) := by
      refine ⟨(by fun_prop : Measurable f).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioc).2
        (Eventually.of_forall hnn)), h01']
      exact ENNReal.ofReal_lt_top
    have := ofReal_integral_eq_lintegral_ofReal hfi ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall hnn))
    rw [h01'] at this
    exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioc hnn)
      Real.pi_pos.le).1 this
  have hscale : ∀ a ∈ Ioc (0 : ℝ) s, fs a = s⁻¹ * f (a / s) := by
    intro a ha
    have ha0 : 0 < a := ha.1
    have hsa : 0 ≤ s - a := by linarith [ha.2]
    simp only [hf, hfs]
    rw [Real.div_rpow ha0.le hs.le, show 1 - a / s = (s - a) / s by field_simp,
      Real.div_rpow hsa hs.le, Real.rpow_neg hs.le, div_inv_eq_mul, div_inv_eq_mul]
    have : s ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) = s := by
      rw [← Real.rpow_add hs]; norm_num
    calc _ = s⁻¹ * (s ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) *
          (a ^ (-(1 / 2) : ℝ) * (s - a) ^ (-(1 / 2) : ℝ)) := by
          rw [this, inv_mul_cancel₀ hs.ne', one_mul]
      _ = _ := by ring
  have hints : ∫ a in Ioc (0 : ℝ) s, fs a = Real.pi := by
    rw [setIntegral_congr_fun measurableSet_Ioc hscale, integral_const_mul,
      ← intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_comp_div f hs.ne',
      zero_div, div_self hs.ne', intervalIntegral.integral_of_le zero_le_one, hint1, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have hnns : ∀ a ∈ Ioc (0 : ℝ) s, 0 ≤ fs a := fun a ha =>
    mul_nonneg (Real.rpow_nonneg ha.1.le _) (Real.rpow_nonneg (by linarith [ha.2]) _)
  have hfi : IntegrableOn fs (Ioc 0 s) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hints]; exact Real.pi_ne_zero
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← hints,
    ofReal_integral_eq_lintegral_ofReal hfi ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall hnns))]

/-- **Subgoal** (Lemma B.1 proof, AM route, S0b, our own step: for measurable `F ≥ 0`,
`∫_0^∞ ∫_0^∞ a^{-1/2} b^{-1/2} F(a + b) db da = π ∫_0^∞ F(s) ds`; shift `s = a + b`, Tonelli,
and S0b1 for the inner integral over `0 < a < s`). -/
theorem lintegral_Ioi_rpow_neg_half_mul_comp_add {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ),
        ENNReal.ofReal (a ^ (-(1 / 2) : ℝ) * b ^ (-(1 / 2) : ℝ)) * F (a + b) =
      ENNReal.ofReal Real.pi * ∫⁻ s in Ioi (0 : ℝ), F s := by
  set g : ℝ → ℝ → ℝ≥0∞ := fun s a => ENNReal.ofReal (a ^ (-(1 / 2) : ℝ) * (s - a) ^ (-(1 / 2) : ℝ))
    with hg
  set J : ℝ → ℝ → ℝ≥0∞ := fun a s => (Ioo 0 s).indicator (g s) a * F s with hJ
  have hJ0 : ∀ a, ¬ 0 < a → ∀ s, J a s = 0 := fun a ha s => by
    simp only [hJ, indicator_of_notMem (fun h : a ∈ Ioo 0 s => ha h.1), zero_mul]
  -- the shift `s = a + b`
  have step1 : ∀ a ∈ Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ),
      ENNReal.ofReal (a ^ (-(1 / 2) : ℝ) * b ^ (-(1 / 2) : ℝ)) * F (a + b) = ∫⁻ s, J a s := by
    intro a ha
    have ha' : 0 < a := ha
    rw [← lintegral_indicator measurableSet_Ioi,
      ← lintegral_add_right_eq_self (μ := volume) (fun s => J a s) a]
    congr 1; funext b
    by_cases hb : 0 < b
    · have hm : a ∈ Ioo 0 (a + b) := ⟨ha', by linarith⟩
      rw [indicator_of_mem (show b ∈ Ioi (0 : ℝ) from hb)]
      simp only [hJ]
      rw [add_comm b a, indicator_of_mem hm]
      simp only [hg, add_sub_cancel_left]
    · rw [indicator_of_notMem (show b ∉ Ioi (0 : ℝ) from hb)]
      have hm : a ∉ Ioo 0 (b + a) := fun h => hb (by linarith [h.2])
      simp only [hJ, indicator_of_notMem hm, zero_mul]
  have step2 : ∫⁻ a in Ioi (0 : ℝ), ∫⁻ s, J a s = ∫⁻ a, ∫⁻ s, J a s := by
    rw [← lintegral_indicator measurableSet_Ioi]
    congr 1; funext a
    by_cases ha : 0 < a
    · rw [indicator_of_mem (show a ∈ Ioi (0 : ℝ) from ha)]
    · rw [indicator_of_notMem (show a ∉ Ioi (0 : ℝ) from ha)]
      simp only [hJ0 a ha, lintegral_zero]
  have hgm : Measurable (Function.uncurry fun (a s : ℝ) => g s a) := by
    simp only [hg]; fun_prop
  have hJm : Measurable (Function.uncurry J) := by
    have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd)
    have : Function.uncurry J = fun p : ℝ × ℝ =>
        ({p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}.indicator (Function.uncurry fun (a s : ℝ) => g s a) p) *
          F p.2 := by
      funext p
      simp only [Function.uncurry, hJ, indicator, mem_Ioo, mem_ofPred_eq]
      split_ifs <;> rfl
    rw [this]
    exact (hgm.indicator hset).mul (hF.comp measurable_snd)
  -- the inner Beta integral
  have step4 : ∀ s, ∫⁻ a, J a s = (Ioi 0).indicator (fun s => ENNReal.ofReal Real.pi * F s) s := by
    intro s
    simp only [hJ]
    have hgs : Measurable (g s) := by simp only [hg]; fun_prop
    rw [lintegral_mul_const _ (hgs.indicator measurableSet_Ioo),
      lintegral_indicator measurableSet_Ioo]
    by_cases hs : 0 < s
    · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs)]
      simp only [hg]
      rw [lintegral_Ioo_rpow_neg_half_mul_sub hs]
    · rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs), Ioo_eq_empty (by simpa using hs),
        Measure.restrict_empty, lintegral_zero_measure, zero_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioi step1, step2, lintegral_lintegral_swap
    hJm.aemeasurable]
  simp only [step4]
  rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul _ (hF)]

/-- **Subgoal** (Lemma B.1 proof, AM route, S0c, our own step: Gaussian convolution, for
`a, b > 0`, `∫ e^{-π|x-y|²/a} e^{-π|y|²/b} dy = (ab/(a+b))^{d/2} e^{-π|x|²/(a+b)}`, by
completing the square and `∫ e^{-π|y|²/δ} dy = δ^{d/2}`). -/
theorem lintegral_exp_mul_exp_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Rd d) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-Real.pi * ‖x - y‖ ^ 2 / a)) *
        ENNReal.ofReal (Real.exp (-Real.pi * ‖y‖ ^ 2 / b)) =
      ENNReal.ofReal ((a * b / (a + b)) ^ ((d : ℝ) / 2) *
        Real.exp (-Real.pi * ‖x‖ ^ 2 / (a + b))) := by
  set c : ℝ := b / (a + b) with hc
  set δ : ℝ := a * b / (a + b) with hδ
  have hδ0 : 0 < δ := by positivity
  have hsq : ∀ y : Rd d, Real.exp (-Real.pi * ‖x - y‖ ^ 2 / a) *
      Real.exp (-Real.pi * ‖y‖ ^ 2 / b) = Real.exp (-Real.pi * ‖x‖ ^ 2 / (a + b)) *
        Real.exp (-Real.pi * ‖y - c • x‖ ^ 2 / δ) := by
    intro y
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs,
      abs_of_pos (show 0 < c by positivity), real_inner_comm, hc, hδ]
    field_simp
    ring
  have hint : ∫ y : Rd d, Real.exp (-Real.pi * ‖x - y‖ ^ 2 / a) *
      Real.exp (-Real.pi * ‖y‖ ^ 2 / b) =
      δ ^ ((d : ℝ) / 2) * Real.exp (-Real.pi * ‖x‖ ^ 2 / (a + b)) := by
    simp only [hsq]
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun y : Rd d => Real.exp (-Real.pi * ‖y‖ ^ 2 / δ)) (c • x),
      besselKernel.integral_exp_slice hδ0, mul_comm]
  have hpos : 0 < δ ^ ((d : ℝ) / 2) * Real.exp (-Real.pi * ‖x‖ ^ 2 / (a + b)) :=
    mul_pos (Real.rpow_pos_of_pos hδ0 _) (Real.exp_pos _)
  have hfi : Integrable fun y : Rd d => Real.exp (-Real.pi * ‖x - y‖ ^ 2 / a) *
      Real.exp (-Real.pi * ‖y‖ ^ 2 / b) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hint]; exact hpos.ne'
  simp only [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [← ofReal_integral_eq_lintegral_ofReal hfi
    (Eventually.of_forall fun y => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le), hint]

/-- **Subgoal** (Lemma B.1 proof, AM route, S0d, our own step: off the origin the subordination
integrand of `g_α` is integrable in `δ`; by `e^{-u} ≤ d!/u^d` it is dominated by a constant times
`δ^{(α+d)/2-1} e^{-δ/(4π)}`). -/
theorem integrableOn_besselKernel_slice {α : ℝ} (hα : 0 < α) {x : Rd d} (hx : x ≠ 0) :
    IntegrableOn (fun δ : ℝ => Real.exp (-Real.pi * ‖x‖ ^ 2 / δ) *
      Real.exp (-δ / (4 * Real.pi)) * δ ^ ((α - d) / 2) / δ) (Ioi 0) := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  set q : ℝ := Real.pi * ‖x‖ ^ 2 with hq
  have hq0 : 0 < q := by positivity
  set A : ℝ := (d.factorial : ℝ) / q ^ d with hA
  have hg : IntegrableOn (fun δ : ℝ => A * (δ ^ ((α + d) / 2 - 1) *
      Real.exp (-(1 / (4 * Real.pi)) * δ ^ (1 : ℝ)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow
      (by have : (0 : ℝ) ≤ d := d.cast_nonneg; linarith) one_pos (by positivity)).const_mul A
  refine hg.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun δ hδ => ?_))
  · have hne : ∀ δ ∈ Ioi (0 : ℝ), δ ≠ 0 := fun _ hδ => ne_of_gt hδ
    have hid : ContinuousOn id (Ioi (0 : ℝ)) := continuousOn_id
    refine ContinuousOn.div ?_ hid hne
    refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
    · exact Real.continuous_exp.comp_continuousOn
        (ContinuousOn.div continuousOn_const hid hne)
    · have hden : ContinuousOn (fun _ : ℝ => 4 * Real.pi) (Ioi (0 : ℝ)) :=
        continuousOn_const
      have hne4pi : ∀ _δ ∈ Ioi (0 : ℝ), (4 * Real.pi) ≠ 0 := fun _ _ => by positivity
      exact Real.continuous_exp.comp_continuousOn
        (ContinuousOn.div hid.neg hden hne4pi)
    · exact hid.rpow_const fun δ hδ => Or.inl (ne_of_gt hδ)
  have hδ' : 0 < δ := hδ
  have hu : 0 ≤ q / δ := by positivity
  have hexp : Real.exp (-Real.pi * ‖x‖ ^ 2 / δ) ≤ A * δ ^ d := by
    have h1 := Real.pow_div_factorial_le_exp (q / δ) hu d
    have h2 : Real.exp (-Real.pi * ‖x‖ ^ 2 / δ) = (Real.exp (q / δ))⁻¹ := by
      rw [← Real.exp_neg, hq]; ring_nf
    rw [h2, hA]
    rw [div_pow, div_div] at h1
    rw [inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    calc (d.factorial / q ^ d * δ ^ d)⁻¹ = q ^ d / (δ ^ d * d.factorial) := by
          field_simp
      _ ≤ _ := h1
  have hnn : 0 ≤ Real.exp (-Real.pi * ‖x‖ ^ 2 / δ) * Real.exp (-δ / (4 * Real.pi)) *
      δ ^ ((α - d) / 2) / δ := by positivity
  rw [Real.norm_of_nonneg hnn, Real.rpow_one,
    show -(1 / (4 * Real.pi)) * δ = -δ / (4 * Real.pi) by ring,
    show (α + d) / 2 - 1 = ((d : ℕ) : ℝ) + (α - d) / 2 - 1 by ring, Real.rpow_sub_one hδ'.ne',
    Real.rpow_add hδ', Real.rpow_natCast]
  have hE : 0 ≤ Real.exp (-δ / (4 * Real.pi)) * δ ^ ((α - d) / 2) / δ := by positivity
  calc _ = Real.exp (-Real.pi * ‖x‖ ^ 2 / δ) *
        (Real.exp (-δ / (4 * Real.pi)) * δ ^ ((α - d) / 2) / δ) := by ring
    _ ≤ A * δ ^ d * (Real.exp (-δ / (4 * Real.pi)) * δ ^ ((α - d) / 2) / δ) :=
        mul_le_mul_of_nonneg_right hexp hE
    _ = _ := by ring

/-- **Subgoal** (Lemma B.1 proof, AM route, S0: the semigroup law `g_1 ⋆ g_1 = g_2` holds at
every point off the origin. Sketch: both sides are given by the subordination integral in `δ`;
Tonelli and the Gaussian convolution `e^{-π|·|²/δ₁} ⋆ e^{-π|·|²/δ₂}` reduce the left side to
the profile integral defining `g_2(x)`, finite for `x ≠ 0` ([AM71] §1, p. 875)). -/
theorem besselKernel_conv_eq_of_ne {x : Rd d} (hx : x ≠ 0) :
    ∫⁻ y, ENNReal.ofReal (besselKernel d 1 (x - y)) * ENNReal.ofReal (besselKernel d 1 y) =
      ENNReal.ofReal (besselKernel d 2 x) := by
  have : Nontrivial (Rd d) := nontrivial_of_ne x 0 hx
  set I : Set ℝ := Ioi 0 with hI
  set G : Rd d → ℝ → ℝ := fun z δ => Real.exp (-Real.pi * ‖z‖ ^ 2 / δ) with hG
  set E : ℝ → ℝ := fun δ => Real.exp (-δ / (4 * Real.pi)) * δ ^ (((1 : ℝ) - d) / 2) / δ with hE
  set K2 : ℝ → ℝ := fun δ => Real.exp (-Real.pi * ‖x‖ ^ 2 / δ) *
    Real.exp (-δ / (4 * Real.pi)) * δ ^ (((2 : ℝ) - d) / 2) / δ with hK2
  set c1 : ℝ := ((4 * Real.pi) ^ ((1 : ℝ) / 2) * Real.Gamma ((1 : ℝ) / 2))⁻¹ with hc1
  set c2 : ℝ := ((4 * Real.pi) ^ ((2 : ℝ) / 2) * Real.Gamma ((2 : ℝ) / 2))⁻¹ with hc2
  have hc1n : 0 ≤ c1 := inv_nonneg.2 (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.Gamma_pos_of_pos (by norm_num)).le)
  have hc2n : 0 ≤ c2 := inv_nonneg.2 (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.Gamma_pos_of_pos (by norm_num)).le)
  have hEn : ∀ δ ∈ I, 0 ≤ E δ := fun δ hδ => by
    have : (0 : ℝ) < δ := hδ
    simp only [hE]; positivity
  -- `g_1` off the origin as a lower integral
  have hg1 : ∀ z : Rd d, z ≠ 0 → ENNReal.ofReal (besselKernel d 1 z) =
      ENNReal.ofReal c1 * ∫⁻ δ in I, ENNReal.ofReal (G z δ) * ENNReal.ofReal (E δ) := by
    intro z hz
    have hi := integrableOn_besselKernel_slice (d := d) one_pos hz
    unfold besselKernel
    rw [ENNReal.ofReal_mul hc1n, ofReal_integral_eq_lintegral_ofReal hi
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun δ hδ => by
        have : (0 : ℝ) < δ := hδ
        positivity))]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun δ hδ => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    simp only [hE]; ring
  have hg2 : ENNReal.ofReal (besselKernel d 2 x) =
      ENNReal.ofReal c2 * ∫⁻ δ in I, ENNReal.ofReal (K2 δ) := by
    have hi := integrableOn_besselKernel_slice (d := d) two_pos hx
    unfold besselKernel
    rw [ENNReal.ofReal_mul hc2n, ofReal_integral_eq_lintegral_ofReal hi
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun δ hδ => by
        have : (0 : ℝ) < δ := hδ
        positivity))]
  have hae : ∀ᵐ y : Rd d, y ≠ 0 ∧ x - y ≠ 0 := by
    have h0 : ∀ᵐ y : Rd d, y ∉ ({0} : Set (Rd d)) :=
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
    have h1 : ∀ᵐ y : Rd d, y ∉ ({x} : Set (Rd d)) :=
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton x)
    filter_upwards [h0, h1] with y hy0 hy1
    exact ⟨hy0, sub_ne_zero.2 (Ne.symm hy1)⟩
  have hGm : Measurable fun p : Rd d × ℝ => ENNReal.ofReal (G p.1 p.2) := by
    simp only [hG]; fun_prop
  have hEm : Measurable fun δ : ℝ => ENNReal.ofReal (E δ) := by
    simp only [hE]; fun_prop
  -- expand both factors and bring `y` inside
  set H : Rd d → ℝ → ℝ → ℝ≥0∞ := fun y a b =>
    ENNReal.ofReal (E a) * ENNReal.ofReal (E b) *
      (ENNReal.ofReal (G (x - y) a) * ENNReal.ofReal (G y b)) with hH
  have step1 : ∫⁻ y, ENNReal.ofReal (besselKernel d 1 (x - y)) *
      ENNReal.ofReal (besselKernel d 1 y) =
      ENNReal.ofReal c1 * ENNReal.ofReal c1 * ∫⁻ y, ∫⁻ a in I, ∫⁻ b in I, H y a b := by
    rw [← lintegral_const_mul' (ENNReal.ofReal c1 * ENNReal.ofReal c1) _ (by finiteness)]
    refine lintegral_congr_ae (hae.mono fun y hy => ?_)
    dsimp only
    rw [hg1 _ hy.2, hg1 _ hy.1]
    rw [show ∀ u v : ℝ≥0∞, ENNReal.ofReal c1 * u * (ENNReal.ofReal c1 * v) =
      ENNReal.ofReal c1 * ENNReal.ofReal c1 * (u * v) from fun u v => by ring]
    congr 1
    rw [← lintegral_lintegral_mul
      (f := fun a => ENNReal.ofReal (G (x - y) a) * ENNReal.ofReal (E a))
      (g := fun b => ENNReal.ofReal (G y b) * ENNReal.ofReal (E b))
      (Measurable.aemeasurable (by simp only [hG, hE]; fun_prop))
      (Measurable.aemeasurable (by simp only [hG, hE]; fun_prop))]
    refine lintegral_congr fun a => lintegral_congr fun b => ?_
    simp only [hH]; ring
  have step2 : ∫⁻ y, ∫⁻ a in I, ∫⁻ b in I, H y a b =
      ∫⁻ a in I, ∫⁻ b in I, ∫⁻ y, H y a b := by
    have hm2 : Measurable fun q : (Rd d × ℝ) × ℝ => H q.1.1 q.1.2 q.2 := by
      simp only [hH, hG, hE]; fun_prop
    rw [lintegral_lintegral_swap (Measurable.lintegral_prod_right' hm2).aemeasurable]
    refine lintegral_congr fun a => ?_
    have hm3 : Measurable fun q : Rd d × ℝ => H q.1 a q.2 := by
      simp only [hH, hG, hE]; fun_prop
    rw [lintegral_lintegral_swap hm3.aemeasurable]
  -- the Gaussian convolution and the algebra in `a, b`
  set F : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (K2 s) with hF
  have hFm : Measurable F := by simp only [hF, hK2]; fun_prop
  have step3 : ∀ a ∈ I, ∀ b ∈ I, ∫⁻ y, H y a b =
      ENNReal.ofReal (a ^ (-(1 / 2) : ℝ) * b ^ (-(1 / 2) : ℝ)) * F (a + b) := by
    intro a ha b hb
    have ha' : (0 : ℝ) < a := ha
    have hb' : (0 : ℝ) < b := hb
    simp only [hH]
    rw [lintegral_const_mul' _ _ (by finiteness), lintegral_exp_mul_exp_sub ha' hb',
      ← ENNReal.ofReal_mul (hEn a ha), ← ENNReal.ofReal_mul (mul_nonneg (hEn a ha) (hEn b hb)),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [hE, hK2]
    have hab : 0 < a + b := by positivity
    have ea : a ^ ((1 - (d : ℝ)) / 2) / a * a ^ ((d : ℝ) / 2) = a ^ (-(1 / 2) : ℝ) := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add ha', ← Real.rpow_sub_one ha'.ne']; congr 1; ring
    have eb : b ^ ((1 - (d : ℝ)) / 2) / b * b ^ ((d : ℝ) / 2) = b ^ (-(1 / 2) : ℝ) := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hb', ← Real.rpow_sub_one hb'.ne']; congr 1; ring
    have es : (a + b) ^ ((2 - (d : ℝ)) / 2) = (a + b) / (a + b) ^ ((d : ℝ) / 2) := by
      rw [show (2 - (d : ℝ)) / 2 = 1 - (d : ℝ) / 2 by ring, Real.rpow_sub hab, Real.rpow_one]
    have eab : (a * b / (a + b)) ^ ((d : ℝ) / 2) =
        a ^ ((d : ℝ) / 2) * b ^ ((d : ℝ) / 2) / (a + b) ^ ((d : ℝ) / 2) := by
      rw [Real.div_rpow (by positivity) hab.le, Real.mul_rpow ha'.le hb'.le]
    have eexp : Real.exp (-a / (4 * Real.pi)) * Real.exp (-b / (4 * Real.pi)) =
        Real.exp (-(a + b) / (4 * Real.pi)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [eab, es, ← ea, ← eb, ← eexp]
    have : 0 < (a + b) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hab _
    field_simp
  have step4 : ∫⁻ a in I, ∫⁻ b in I, ∫⁻ y, H y a b =
      ENNReal.ofReal Real.pi * ∫⁻ s in I, F s := by
    rw [← lintegral_Ioi_rpow_neg_half_mul_comp_add hFm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
    exact setLIntegral_congr_fun measurableSet_Ioi fun b hb => step3 a ha b hb
  -- the constants: `c_1² π = c_2`
  have hc : ENNReal.ofReal c1 * ENNReal.ofReal c1 * ENNReal.ofReal Real.pi = ENNReal.ofReal c2 := by
    rw [← ENNReal.ofReal_mul hc1n, ← ENNReal.ofReal_mul (mul_nonneg hc1n hc1n)]
    congr 1
    rw [hc1, hc2, Real.Gamma_one_half_eq, show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one,
      Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_mul' _ Real.pi_pos.le,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hs : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    have hs0 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
    field_simp
    rw [show Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi * Real.sqrt Real.pi) ^ 2 by ring, hs]
    ring
  rw [step1, step2, step4, hg2, ← mul_assoc, hc]

/-- **Subgoal** (Lemma B.1 proof, AM route, S1, duality: if `ν` is a finite measure carried by
`L` and `g_2 ⋆ ν ≤ M < ∞` a.e., then `ν(ℝ^d) ≤ M · B_{2,1}(L)`. Sketch: for every test
function `h` of `B_{2,1}(L)`, by Tonelli
`ν(ℝ^d) ≤ ∫ g_2 ⋆ h dν = ∫ h(y) ∫ g_2(x - y) dν(x) dy ≤ M ‖h‖_1`; take the infimum
([AM71] Cor. 2.2 and Def. 2.1, p. 885, the inequality `S_{k,p} ≤ C_{k,p}` at `p = 1`)). -/
theorem mass_le_mul_besselCapacity_two_one {ν : Measure (Rd d)} [IsFiniteMeasure ν]
    {L : Set (Rd d)} (hL : ν Lᶜ = 0) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hgM : ∀ᵐ y, ∫⁻ x, ENNReal.ofReal (besselKernel d 2 (x - y)) ∂ν ≤ M) :
    ν univ ≤ M * besselCapacity d 2 1 L := by
  have hGm : Measurable fun z : Rd d => ENNReal.ofReal (besselKernel d 2 z) :=
    (lowerSemicontinuous_besselKernel (d := d) two_pos).measurable
  -- the per-test-function bound
  have key : ∀ h : Rd d → ℝ, Measurable h → 0 ≤ h →
      (∀ x ∈ L, 1 ≤ BesselSpace.nonnegPotential d 2 h x) → ν univ ≤ M * eLpNorm h 1 volume := by
    intro h hm h0 ht
    have hL' : ∀ᵐ x ∂ν, x ∈ L := measure_eq_zero_iff_ae_notMem.1 hL |>.mono fun x hx => by
      simpa using hx
    have h1 : ν univ ≤ ∫⁻ x, BesselSpace.nonnegPotential d 2 h x ∂ν := by
      rw [← setLIntegral_one, Measure.restrict_univ]
      exact lintegral_mono_ae (hL'.mono fun x hx => ht x hx)
    have hP : (fun x => BesselSpace.nonnegPotential d 2 h x) = fun x =>
        ∫⁻ y, ENNReal.ofReal (besselKernel d 2 (x - y)) * ENNReal.ofReal (h y) := by
      funext x; simp [BesselSpace.nonnegPotential]
    rw [hP] at h1
    have hmeas : Measurable (Function.uncurry fun (x y : Rd d) =>
        ENNReal.ofReal (besselKernel d 2 (x - y)) * ENNReal.ofReal (h y)) :=
      (hGm.comp (measurable_fst.sub measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp (hm.comp measurable_snd))
    rw [lintegral_lintegral_swap hmeas.aemeasurable] at h1
    refine h1.trans ?_
    rw [eLpNorm_one_eq_lintegral_enorm, ← lintegral_const_mul' _ _ hM]
    refine lintegral_mono_ae (hgM.mono fun y hy => ?_)
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, Real.enorm_of_nonneg (h0 y)]
    gcongr
    exact hm.aestronglyMeasurable
  by_cases hM0 : M = 0
  · -- the constant test function `1`, using `∫ g_2 = ĝ_2(0) = 1`
    have hint : ∫ x, besselKernel d 2 x = 1 := by
      have h := besselKernel.fourier_eq (d := d) two_pos 0
      simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, neg_zero, zero_mul,
        Complex.exp_zero, one_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, Real.one_rpow, Complex.ofReal_one] at h
      rw [integral_complex_ofReal] at h
      exact_mod_cast h
    have ht : ∀ x ∈ L, 1 ≤ BesselSpace.nonnegPotential d 2 (fun _ => (1 : ℝ)) x := by
      intro x _
      simp only [BesselSpace.nonnegPotential, two_ne_zero, ite_false, ENNReal.ofReal_one,
        mul_one]
      rw [lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (besselKernel d 2 z)) x,
        ← ofReal_integral_eq_lintegral_ofReal (besselKernel.integrable two_pos)
          (Eventually.of_forall fun x => besselKernel.nonneg two_pos x),
        hint, ENNReal.ofReal_one]
    have := key _ measurable_const (fun _ => zero_le_one) ht
    rw [hM0, zero_mul] at this
    exact this.trans zero_le
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hM0) (Or.inl hM)]
  unfold besselCapacity
  refine le_iInf fun h => le_iInf fun hm => le_iInf fun h0 => le_iInf fun ht => ?_
  refine ENNReal.div_le_of_le_mul ?_
  simpa [mul_comm] using key h hm h0 ht

/-- **Subgoal** (Lemma B.1 proof, AM route, S2a: `g_α` is radially nonincreasing,
`|z| ≤ |w|`, `z ≠ 0` gives `g_α(w) ≤ g_α(z)`. Sketch: every slice
`e^{-π|z|²/δ}` of the subordination integral is nonincreasing in `|z|` ([AM71] §1, p. 875)). -/
theorem besselKernel_le_of_norm_le {α : ℝ} (hα : 0 < α) {z w : Rd d} (hz : z ≠ 0)
    (h : ‖z‖ ≤ ‖w‖) : besselKernel d α w ≤ besselKernel d α z := by
  set k : Rd d → ℝ → ℝ := fun z δ => Real.exp (-Real.pi * ‖z‖ ^ 2 / δ) *
    Real.exp (-δ / (4 * Real.pi)) * δ ^ ((α - d) / 2) / δ with hk
  have hknn : ∀ z, ∀ δ, 0 < δ → 0 ≤ k z δ := fun z δ hδ =>
    div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (Real.rpow_nonneg hδ.le _)) hδ.le
  -- step 1: an integrable slice at a radius `‖v‖ < ‖z‖` (Tonelli, `integrable_uncurry`)
  have hae0 := (besselKernel.integrable_uncurry (d := d) hα).prod_right_ae
  have hae : ∀ᵐ v : Rd d, IntegrableOn (k v) (Ioi 0) := by
    filter_upwards [hae0] with v hv
    exact hv
  have hpos : (volume : Measure (Rd d)) (Metric.ball (0 : Rd d) ‖z‖) ≠ 0 :=
    (Metric.measure_ball_pos (volume : Measure (Rd d)) (0 : Rd d) (norm_pos_iff.2 hz)).ne'
  have hnb : (ae ((volume : Measure (Rd d)).restrict (Metric.ball (0 : Rd d) ‖z‖))).NeBot :=
    ae_restrict_neBot.2 hpos
  have hboth : ∀ᵐ v ∂((volume : Measure (Rd d)).restrict (Metric.ball (0 : Rd d) ‖z‖)),
      IntegrableOn (k v) (Ioi 0) ∧ v ∈ Metric.ball (0 : Rd d) ‖z‖ :=
    (ae_restrict_of_ae hae).and (ae_restrict_mem Metric.isOpen_ball.measurableSet)
  obtain ⟨v, hv, hvb⟩ := hboth.exists
  have hvz : ‖v‖ ≤ ‖z‖ := by simpa using (Metric.mem_ball.1 hvb).le
  -- step 2: the slice at `z` is dominated by the slice at `v`, hence integrable
  have hiz : IntegrableOn (k z) (Ioi 0) := by
    refine Integrable.mono' hv ?_ ?_
    · have : Measurable (k z) := by rw [hk]; fun_prop
      exact this.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with δ hδ
      rw [Real.norm_of_nonneg (hknn z δ hδ)]
      exact besselKernel_slice_le hvz hδ
  -- step 3: compare the subordination integrals slice by slice
  unfold besselKernel
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (mul_nonneg
    (Real.rpow_nonneg (by positivity) _) (Real.Gamma_pos_of_pos (by linarith)).le))
  show ∫ δ in Ioi 0, k w δ ≤ ∫ δ in Ioi 0, k z δ
  by_cases hiw : IntegrableOn (k w) (Ioi 0)
  · exact setIntegral_mono_on hiw hiz measurableSet_Ioi fun δ hδ => besselKernel_slice_le h hδ
  · rw [integral_undef hiw]
    exact setIntegral_nonneg measurableSet_Ioi fun δ hδ => hknn z δ hδ

/-- **Subgoal** (Lemma B.1 proof, AM route, S2b, the reflection lemma [AM71] (2.8), p. 883:
let `σ` be the reflection in the hyperplane `⟪y, e⟫ = c` and `P₊ = {⟪y, e⟫ ≥ c}`. If
`f ≥ 0` satisfies `f(σ y) ≤ f(y)` for a.e. `y ∈ P₊`, then `g_α ⋆ f(σ x) ≤ g_α ⋆ f(x)` for
`x ∈ P₊`. Sketch: pair `y ∈ P₊` with `σ y`; with `a = g_α(x - y) ≥ b = g_α(σx - y)` (S2a)
the difference of the two integrands is `(a - b)(f(y) - f(σ y)) ≥ 0`). -/
theorem lintegral_besselKernel_reflect_le {α : ℝ} (hα : 0 < α) {e : Rd d} (he : ‖e‖ = 1)
    {c : ℝ} {f : Rd d → ℝ≥0∞} (hf : Measurable f)
    (hfs : ∀ᵐ y, c ≤ ⟪y, e⟫ → f (y - (2 * (⟪y, e⟫ - c)) • e) ≤ f y) {x : Rd d}
    (hx : c ≤ ⟪x, e⟫) :
    ∫⁻ y, ENNReal.ofReal (besselKernel d α (x - (2 * (⟪x, e⟫ - c)) • e - y)) * f y ≤
      ∫⁻ y, ENNReal.ofReal (besselKernel d α (x - y)) * f y := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hgm : Measurable fun z : Rd d => ENNReal.ofReal (besselKernel d α z) :=
    (lowerSemicontinuous_besselKernel hα).measurable
  have hgn : ∀ v w : Rd d, ‖v‖ = ‖w‖ → besselKernel d α v = besselKernel d α w := by
    intro v w h; simp only [besselKernel, h]
  -- step 1: the reflection `R y = y - 2⟪y, e⟫ e` is a linear isometry, `σ y = R y + 2c e`
  let Rl : Rd d →ₗ[ℝ] Rd d :=
    { toFun := fun y => y - (2 * ⟪y, e⟫) • e
      map_add' := fun y z => by simp only [inner_add_left]; module
      map_smul' := fun r y => by simp only [real_inner_smul_left, RingHom.id_apply]; module }
  have hRl : ∀ y, Rl y = y - (2 * ⟪y, e⟫) • e := fun y => rfl
  have hRinv : ∀ y, Rl (Rl y) = y := fun y => by
    simp only [hRl, inner_sub_left, real_inner_smul_left, hee]; module
  have hRnorm : ∀ y, ‖Rl y‖ = ‖y‖ := fun y => by
    have h2 : ‖Rl y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [hRl, norm_sub_sq_real, norm_smul, real_inner_smul_right, he, Real.norm_eq_abs]
      rw [mul_one, sq_abs]; ring
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  let R : Rd d ≃ₗᵢ[ℝ] Rd d :=
    { LinearEquiv.ofInvolutive Rl hRinv with norm_map' := hRnorm }
  set σ : Rd d → Rd d := fun y => y - (2 * (⟪y, e⟫ - c)) • e with hσ
  have hσR : ∀ y, σ y = R y + (2 * c) • e := fun y => by
    show _ = Rl y + _
    simp only [hσ, hRl]; module
  have hσmp : MeasurePreserving σ volume volume := by
    have : σ = (fun y => y + (2 * c) • e) ∘ R := funext hσR
    rw [this]
    exact (measurePreserving_add_right volume ((2 * c) • e)).comp R.measurePreserving
  have hσin : ∀ y, ⟪σ y, e⟫ = 2 * c - ⟪y, e⟫ := fun y => by
    simp only [hσ, inner_sub_left, real_inner_smul_left, hee]; ring
  have hσσ : ∀ y, σ (σ y) = y := fun y => by
    simp only [hσ, inner_sub_left, real_inner_smul_left, hee]; module
  have hσdist : ∀ y z, ‖σ y - σ z‖ = ‖y - z‖ := fun y z => by
    rw [hσR, hσR, add_sub_add_right_eq_sub, ← map_sub, LinearIsometryEquiv.norm_map]
  set x' := σ x with hx'
  show ∫⁻ y, ENNReal.ofReal (besselKernel d α (x' - y)) * f y ≤ _
  -- step 2: fold the lower half-space onto the upper one, `∫ F = ∫ (1_P F + 1_Q F ∘ σ)`
  set P : Set (Rd d) := {y | c ≤ ⟪y, e⟫} with hP
  set Q : Set (Rd d) := {y | c < ⟪y, e⟫} with hQ
  have hinm : Measurable fun y : Rd d => ⟪y, e⟫ := measurable_id.inner measurable_const
  have hPm : MeasurableSet P := measurableSet_le measurable_const hinm
  have hQm : MeasurableSet Q := measurableSet_lt measurable_const hinm
  have hσm : Measurable σ := hσmp.measurable
  have hfold : ∀ F : Rd d → ℝ≥0∞, Measurable F →
      ∫⁻ y, F y = ∫⁻ y, (P.indicator F y + Q.indicator (F ∘ σ) y) := by
    intro F hF
    rw [lintegral_add_left (hF.indicator hPm), lintegral_indicator hPm,
      ← lintegral_add_compl F hPm, ← lintegral_indicator hPm.compl,
      ← hσmp.lintegral_comp (hF.indicator hPm.compl)]
    congr 1
    refine lintegral_congr fun w => ?_
    have hiff : σ w ∈ Pᶜ ↔ w ∈ Q := by
      simp only [hP, hQ, mem_compl_iff, Set.mem_ofPred_eq, not_le, hσin]
      constructor <;> intro h <;> linarith
    by_cases hw : w ∈ Q
    · rw [indicator_of_mem (hiff.2 hw), indicator_of_mem hw]; rfl
    · rw [indicator_of_notMem (fun h => hw (hiff.1 h)), indicator_of_notMem hw]
  have hF1 : Measurable fun y => ENNReal.ofReal (besselKernel d α (x' - y)) * f y :=
    (hgm.comp (measurable_const.sub measurable_id)).mul hf
  have hF2 : Measurable fun y => ENNReal.ofReal (besselKernel d α (x - y)) * f y :=
    (hgm.comp (measurable_const.sub measurable_id)).mul hf
  rw [hfold _ hF1, hfold _ hF2]
  -- step 3: pair `y` with `σ y`: `(a - b)(f y - f(σ y)) ≥ 0`
  have : Nontrivial (Rd d) :=
    ⟨⟨e, 0, fun h => by rw [h, norm_zero] at he; exact zero_ne_one he⟩⟩
  have hne : ∀ᵐ y : Rd d, y ≠ x := by
    rw [ae_iff]; simp only [not_not, ofPred_eq_eq_singleton]; exact measure_singleton x
  refine lintegral_mono_ae ?_
  filter_upwards [hfs, hne] with y hy hyx
  have hba : ∀ hyP : c ≤ ⟪y, e⟫, ENNReal.ofReal (besselKernel d α (x' - y)) ≤
      ENNReal.ofReal (besselKernel d α (x - y)) := by
    intro hyP
    refine ENNReal.ofReal_le_ofReal (besselKernel_le_of_norm_le hα (sub_ne_zero.2 hyx.symm) ?_)
    have hxy : x' - y = (x - y) - (2 * (⟪x, e⟫ - c)) • e := by
      simp only [hx', hσ]; abel
    have h2 : ‖x - y‖ ^ 2 ≤ ‖x' - y‖ ^ 2 := by
      rw [hxy, norm_sub_sq_real (x - y) ((2 * (⟪x, e⟫ - c)) • e), norm_smul,
        real_inner_smul_right, he, inner_sub_left,
        Real.norm_eq_abs, mul_one, sq_abs]
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  have h1σ : besselKernel d α (x' - σ y) = besselKernel d α (x - y) :=
    hgn _ _ (by rw [hx', hσdist])
  have h2σ : besselKernel d α (x - σ y) = besselKernel d α (x' - y) := hgn _ _ (by
    conv_lhs => rw [← hσσ x]
    rw [hσdist])
  by_cases hyQ : y ∈ Q
  · have hyQ' : c < ⟪y, e⟫ := hyQ
    have hyP : y ∈ P := show c ≤ ⟪y, e⟫ from hyQ'.le
    rw [indicator_of_mem hyP, indicator_of_mem hyP, indicator_of_mem hyQ, indicator_of_mem hyQ]
    simp only [Function.comp_apply, h1σ, h2σ]
    have hfσ : f (σ y) ≤ f y := hy hyP
    obtain ⟨δ, hδ⟩ := exists_add_of_le (hba hyP)
    obtain ⟨η, hη⟩ := exists_add_of_le hfσ
    rw [hδ, hη]
    calc ENNReal.ofReal (besselKernel d α (x' - y)) * (f (σ y) + η) +
          (ENNReal.ofReal (besselKernel d α (x' - y)) + δ) * f (σ y)
        ≤ ENNReal.ofReal (besselKernel d α (x' - y)) * (f (σ y) + η) +
          (ENNReal.ofReal (besselKernel d α (x' - y)) + δ) * f (σ y) + δ * η := le_self_add
      _ = (ENNReal.ofReal (besselKernel d α (x' - y)) + δ) * (f (σ y) + η) +
          ENNReal.ofReal (besselKernel d α (x' - y)) * f (σ y) := by ring
  · rw [indicator_of_notMem hyQ, indicator_of_notMem hyQ, add_zero, add_zero]
    by_cases hyP : y ∈ P
    · rw [indicator_of_mem hyP, indicator_of_mem hyP]
      exact mul_le_mul_left (hba hyP) _
    · rw [indicator_of_notMem hyP, indicator_of_notMem hyP]

/-- **Subgoal** (Lemma B.1 proof, AM route, S2c, the cone cover in the proof of [AM71]
Thm. 2.3, p. 884: `ℝ^d` is a finite disjoint union of measurable cones of aperture `π/3`
with vertex `0`; two points of one cone with `|y| ≤ |z|` satisfy `|z - y| ≤ |z|`. Sketch:
cover the unit sphere by finitely many caps of angular radius `π/6` (compactness) and
disjointify; if the angle `θ` between `y, z` is `≤ π/3` then
`|z - y|² = |z|² + |y|² - 2|y||z| cos θ ≤ |z|²`). -/
theorem exists_cone_partition : ∃ (N : ℕ) (C : Fin N → Set (Rd d)),
    (∀ i, MeasurableSet (C i)) ∧ (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (⋃ i, C i) = univ ∧
        ∀ i, ∀ y ∈ C i, ∀ z ∈ C i, ‖y‖ ≤ ‖z‖ → ‖z - y‖ ≤ ‖z‖ := by
  -- step 1: two directions within `1/2` of a common `v` make an angle below `π/3`
  have hgeom : ∀ y z v : Rd d, y ≠ 0 → z ≠ 0 → ‖‖y‖⁻¹ • y - v‖ < 1 / 2 →
      ‖‖z‖⁻¹ • z - v‖ < 1 / 2 → ‖y‖ ≤ ‖z‖ → ‖z - y‖ ≤ ‖z‖ := by
    intro y z v hy hz hyv hzv hyz
    have ha : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hb : 0 < ‖z‖ := norm_pos_iff.2 hz
    set y' := ‖y‖⁻¹ • y
    set z' := ‖z‖⁻¹ • z
    have hy1 : ‖y'‖ = 1 := norm_smul_inv_norm hy
    have hz1 : ‖z'‖ = 1 := norm_smul_inv_norm hz
    have hd : ‖y' - z'‖ < 1 := by
      calc ‖y' - z'‖ ≤ ‖y' - v‖ + ‖v - z'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < 1 / 2 + 1 / 2 := by rw [norm_sub_rev v]; exact add_lt_add hyv hzv
        _ = 1 := by norm_num
    have hd2 : ‖y' - z'‖ ^ 2 = 2 - 2 * inner ℝ y' z' := by
      rw [norm_sub_sq_real, hy1, hz1]; ring
    have hin : 1 / 2 < inner ℝ y' z' := by
      have : ‖y' - z'‖ ^ 2 < 1 := by
        have h0 := norm_nonneg (y' - z')
        nlinarith
      linarith
    have hyz' : inner ℝ y z = ‖y‖ * ‖z‖ * inner ℝ y' z' := by
      simp only [y', z', real_inner_smul_left, real_inner_smul_right]
      field_simp
    have hmain : ‖z - y‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm, hyz']
      have : ‖y‖ * ‖z‖ / 2 ≤ ‖y‖ * ‖z‖ * inner ℝ y' z' := by
        have := mul_pos ha hb
        nlinarith
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hmain
  -- step 2: finitely many directions `v_k` covering the unit sphere by `B(v_k, 1/2)`
  obtain ⟨t, -, htf, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_sphere (0 : Rd d) 1) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨l, hl⟩ : ∃ l : List (Rd d), ∀ x, x ∈ l ↔ x ∈ t :=
    ⟨htf.toFinset.toList, fun x => by simp⟩
  -- step 3: the cones `E_0 = {0}`, `E_{k+1} = {y ≠ 0 : |ŷ - v_k| < 1/2}`, disjointified
  set E : ℕ → Set (Rd d) := fun k => if k = 0 then {0} else
    if h : k - 1 < l.length then {y | y ≠ 0 ∧ ‖‖y‖⁻¹ • y - l[k - 1]‖ < 1 / 2} else ∅ with hE
  have hEm : ∀ k, MeasurableSet (E k) := by
    intro k
    simp only [hE]
    split_ifs with h0 h1
    · exact measurableSet_singleton 0
    · exact (measurableSet_singleton 0).compl.inter
        (measurableSet_lt ((measurable_norm.inv.smul measurable_id).sub_const _).norm
          measurable_const)
    · exact MeasurableSet.empty
  have hEe : ∀ k, l.length + 1 ≤ k → E k = ∅ := by
    intro k hk
    simp only [hE]
    split_ifs with h0 h1
    · omega
    · omega
    · rfl
  refine ⟨l.length + 1, fun i => disjointed E i, fun i => MeasurableSet.disjointed hEm i,
    fun i j hij => disjoint_disjointed E (Fin.val_injective.ne hij), ?_, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    have hx : x ∈ ⋃ k, E k := by
      by_cases hx0 : x = 0
      · exact mem_iUnion.2 ⟨0, by simp [hE, hx0]⟩
      · have hs : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Rd d) 1 := by
          rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hx0
        obtain ⟨v, hvt, hv⟩ := mem_iUnion₂.1 (hcov hs)
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ((hl v).2 hvt)
        refine mem_iUnion.2 ⟨k + 1, ?_⟩
        simp only [hE]
        split_ifs <;> first
          | omega
          | contradiction
          | (simp only [Nat.add_sub_cancel]; exact ⟨hx0, by simpa [dist_eq_norm] using hv⟩)
    rw [← iUnion_disjointed] at hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    have hkn : k < l.length + 1 := by
      by_contra h
      have := disjointed_subset E k hk
      rw [hEe k (by omega)] at this
      exact this
    exact mem_iUnion.2 ⟨⟨k, hkn⟩, hk⟩
  · intro i y hy z hz hyz
    have hy' := disjointed_subset E i hy
    have hz' := disjointed_subset E i hz
    simp only [hE] at hy' hz'
    split_ifs at hy' hz' with h0 h1
    · rw [mem_singleton_iff.1 hy', mem_singleton_iff.1 hz']; simp
    · exact hgeom y z _ hy'.1 hz'.1 hy'.2 hz'.2 hyz
    · exact hy'.elim

/-- **Subgoal** (Lemma B.1 proof, AM route, S2d, the step "`g_1 ⋆ ν_i` is larger on that side"
in the proof of [AM71] Thm. 2.3, p. 884: if a finite `ν` is carried by the half-space
`P₊ = {⟪w, e⟫ ≥ c}` then `g_1 ⋆ ν(σ y) ≤ g_1 ⋆ ν(y)` for a.e. `y ∈ P₊`, `σ` the reflection in
`⟪y, e⟫ = c`. Sketch: for `y, w ∈ P₊`, `|σ y - w|² = |y - w|² + 4(⟪y,e⟫ - c)(⟪w,e⟫ - c)`, so
S2a applies when `w ≠ y`; the atoms of `ν` are countable, hence Lebesgue-null, so for a.e. `y`
the exceptional point `w = y` is `ν`-null (our own detail: `g_1(0)` is never used)). -/
theorem measurePotential_reflect_le {e : Rd d} (he : ‖e‖ = 1) {c : ℝ}
    {ν : Measure (Rd d)} [IsFiniteMeasure ν] (hν : ∀ᵐ w ∂ν, c ≤ ⟪w, e⟫) :
    ∀ᵐ y, c ≤ ⟪y, e⟫ → measurePotential d 1 ν (y - (2 * (⟪y, e⟫ - c)) • e) ≤
      measurePotential d 1 ν y := by
  have : Nontrivial (Rd d) :=
    ⟨⟨e, 0, fun h => by rw [h, norm_zero] at he; exact zero_ne_one he⟩⟩
  -- step 1: the atoms of `ν` form a countable, hence Lebesgue-null, set
  have hA : (volume : Measure (Rd d)) {y | 0 < ν {y}} = 0 :=
    (Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν) (As := fun y : Rd d => {y})
      (fun _ => measurableSet_singleton _)
      (fun y z hyz => disjoint_singleton.2 hyz)).measure_zero _
  have hae : ∀ᵐ y : Rd d, ν {y} = 0 := by
    rw [ae_iff]; simpa only [← pos_iff_ne_zero] using hA
  filter_upwards [hae] with y hy hyc
  -- step 2: for `w ≠ y` in the half-space, `|y - w| ≤ |σ y - w|` and S2a
  unfold measurePotential
  have hne : ∀ᵐ w ∂ν, w ≠ y := by
    rw [ae_iff]; simpa only [not_not, ofPred_eq_eq_singleton] using hy
  refine lintegral_mono_ae ?_
  filter_upwards [hν, hne] with w hw hwy
  refine ENNReal.ofReal_le_ofReal
    (besselKernel_le_of_norm_le one_pos (sub_ne_zero.2 hwy.symm) ?_)
  have hxy : y - (2 * (⟪y, e⟫ - c)) • e - w = (y - w) - (2 * (⟪y, e⟫ - c)) • e := by abel
  have h2 : ‖y - w‖ ^ 2 ≤ ‖y - (2 * (⟪y, e⟫ - c)) • e - w‖ ^ 2 := by
    rw [hxy, norm_sub_sq_real (y - w) ((2 * (⟪y, e⟫ - c)) • e), norm_smul,
      real_inner_smul_right, he, inner_sub_left, Real.norm_eq_abs, mul_one, sq_abs]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- **Subgoal** (Lemma B.1 proof, AM route, S2e, the bisector step in the proof of [AM71]
Thm. 2.3, p. 884: if a finite `ν` is carried by `{w : |w - x'| ≤ |w - x|}` then
`g_1 ⋆ (g_1 ⋆ ν)(x) ≤ g_1 ⋆ (g_1 ⋆ ν)(x')`. Sketch: that set is the closed half-space on the
side of `x'` of the bisector `⟪y, e⟫ = c` of `x, x'`, `e = (x' - x)/|x' - x|`, whose
reflection `σ` sends `x'` to `x`; apply S2b (reflection) at `x'` with `f = g_1 ⋆ ν`,
whose hypothesis is S2d). -/
theorem lintegral_potential_le_of_nearer {ν : Measure (Rd d)} [IsFiniteMeasure ν]
    {x x' : Rd d} (hν : ∀ᵐ w ∂ν, ‖w - x'‖ ≤ ‖w - x‖) :
    ∫⁻ z, ENNReal.ofReal (besselKernel d 1 (x - z)) * measurePotential d 1 ν z ≤
      ∫⁻ z, ENNReal.ofReal (besselKernel d 1 (x' - z)) * measurePotential d 1 ν z := by
  rcases eq_or_ne x x' with rfl | hxx
  · exact le_rfl
  -- step 1: the bisector `⟪y, e⟫ = c` of `x, x'`, with `e = (x' - x)/|x' - x|`
  set r := ‖x' - x‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hxx.symm)
  set e : Rd d := r⁻¹ • (x' - x) with he
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, ← hr, inv_mul_cancel₀ hr0.ne']
  set c : ℝ := r⁻¹ * ((‖x'‖ ^ 2 - ‖x‖ ^ 2) / 2) with hc
  have hin : ∀ y, ⟪y, e⟫ = r⁻¹ * ⟪y, x' - x⟫ := fun y => by
    rw [he, real_inner_smul_right]
  -- step 2: `|w - x'| ≤ |w - x|` iff `w` lies on the side `⟪w, e⟫ ≥ c` of `x'`
  have hside : ∀ w : Rd d, ‖w - x'‖ ≤ ‖w - x‖ → c ≤ ⟪w, e⟫ := by
    intro w hw
    have h2 : ‖w - x'‖ ^ 2 ≤ ‖w - x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
    rw [norm_sub_sq_real, norm_sub_sq_real] at h2
    rw [hin, hc, inner_sub_right]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hr0.le)
  have hσx : x' - (2 * (⟪x', e⟫ - c)) • e = x := by
    have hk : 2 * (⟪x', e⟫ - c) = r := by
      rw [hin, hc, inner_sub_right, real_inner_self_eq_norm_sq]
      have h3 : ‖x' - x‖ ^ 2 = ‖x'‖ ^ 2 - 2 * ⟪x', x⟫ + ‖x‖ ^ 2 := norm_sub_sq_real _ _
      rw [← hr] at h3
      field_simp
      nlinarith [real_inner_comm x x']
    rw [hk, he, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]; abel
  have hgm : Measurable fun z : Rd d => ENNReal.ofReal (besselKernel d 1 z) :=
    (lowerSemicontinuous_besselKernel one_pos).measurable
  have hpm : Measurable (measurePotential d 1 ν) :=
    (hgm.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  -- step 3: S2b (reflection) at `x'`, fed by S2d
  have := lintegral_besselKernel_reflect_le one_pos he1 hpm
    (measurePotential_reflect_le he1 (hν.mono fun w hw => hside w hw))
    (hside x' (by rw [sub_self, norm_zero]; exact norm_nonneg _))
  rwa [hσx] at this

/-- **Subgoal** (Lemma B.1 proof, AM route, S2f, our own step for the closed cones used in the
proof of [AM71] Thm. 2.3, p. 884: the cone inequality of S2c passes to the closure,
`y, z ∈ closure C` gives `|z - y| ≤ max(|y|, |z|)`. Sketch: the symmetric form holds on `C × C`
by S2c and `le_total`, and is a closed condition; `closure (C × C) = closure C × closure C`). -/
theorem norm_sub_le_max_of_mem_closure {C : Set (Rd d)}
    (hC : ∀ y ∈ C, ∀ z ∈ C, ‖y‖ ≤ ‖z‖ → ‖z - y‖ ≤ ‖z‖) {y z : Rd d} (hy : y ∈ closure C)
    (hz : z ∈ closure C) : ‖z - y‖ ≤ max ‖y‖ ‖z‖ := by
  -- step 1: on `C × C` the symmetric form `|z - y| ≤ max(|y|, |z|)` holds
  set S : Set (Rd d × Rd d) := {p | ‖p.2 - p.1‖ ≤ max ‖p.1‖ ‖p.2‖} with hS
  have hSc : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have hCS : C ×ˢ C ⊆ S := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp only [hS, Set.mem_ofPred_eq]
    rcases le_total ‖a‖ ‖b‖ with hab | hab
    · exact (hC a ha b hb hab).trans (le_max_right _ _)
    · rw [norm_sub_rev]; exact (hC b hb a ha hab).trans (le_max_left _ _)
  -- step 2: pass to the closure, `closure (C × C) = closure C × closure C`
  have hyz : (y, z) ∈ closure (C ×ˢ C) := by rw [closure_prod_eq]; exact ⟨hy, hz⟩
  have hmem : (y, z) ∈ S := closure_minimal hCS hSc hyz
  simpa only [hS, Set.mem_ofPred_eq] using hmem

/-- **Subgoal** (Lemma B.1 proof, AM route, S2, the boundedness principle [AM71] Thm. 2.3,
pp. 883–884, at `p = 2`, `k_1 = k_2 = g_1`: there is `Q` depending only on `d` such that
`u = g_1 ⋆ (g_1 ⋆ ν) ≤ M` on `supp ν` gives `u ≤ Q M` everywhere. Sketch: at `x`, split `ν`
over the translated cones `x + C_i` (S2c); for each nonzero piece `ν_i` take `x_i ∈ supp ν_i`
nearest to `x`; the bisector of `x, x_i` leaves `supp ν_i` on the side of `x_i`, so
`g_1 ⋆ ν_i` is larger on that side (S2a) and the reflection lemma (S2b) gives
`u_i(x) ≤ u_i(x_i) ≤ u(x_i) ≤ M`; sum over the `N` cones, `Q = N`). -/
theorem lintegral_potential_le_of_le_on_support : ∃ Q : ℝ≥0, ∀ (ν : Measure (Rd d))
    [IsFiniteMeasure ν] (M : ℝ≥0∞),
    (∀ x ∈ ν.support,
      ∫⁻ z, ENNReal.ofReal (besselKernel d 1 (x - z)) * measurePotential d 1 ν z ≤ M) →
    ∀ x, ∫⁻ z, ENNReal.ofReal (besselKernel d 1 (x - z)) * measurePotential d 1 ν z ≤ Q * M := by
  obtain ⟨N, C, hCm, hCd, hCu, hCg⟩ := exists_cone_partition (d := d)
  refine ⟨N, fun ν _ M hM x => ?_⟩
  have hgm : Measurable fun z : Rd d => ENNReal.ofReal (besselKernel d 1 z) :=
    (lowerSemicontinuous_besselKernel one_pos).measurable
  have hpm : ∀ (ρ : Measure (Rd d)) [SFinite ρ], Measurable (measurePotential d 1 ρ) :=
    fun ρ _ => (hgm.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  -- step 1: split `ν` over the translated cones `T_i = x + C_i` (S2c)
  set T : Fin N → Set (Rd d) := fun i => (fun w => w - x) ⁻¹' C i with hT
  have hTm : ∀ i, MeasurableSet (T i) := fun i => (hCm i).preimage (measurable_id.sub_const x)
  have hTd : Pairwise (Function.onFun Disjoint T) := fun i j hij =>
    (hCd hij).preimage (fun w => w - x)
  have hTu : (⋃ i, T i) = univ := by
    simp only [hT, ← preimage_iUnion, hCu, preimage_univ]
  have hνsum : ν = Measure.sum fun i => ν.restrict (T i) := by
    rw [← Measure.restrict_iUnion hTd hTm, hTu, Measure.restrict_univ]
  have hpot : ∀ z, measurePotential d 1 ν z =
      ∑ i, measurePotential d 1 (ν.restrict (T i)) z := by
    intro z
    conv_lhs => rw [measurePotential, hνsum]
    rw [lintegral_sum_measure, tsum_fintype]; rfl
  have hsplit : ∫⁻ z, ENNReal.ofReal (besselKernel d 1 (x - z)) * measurePotential d 1 ν z =
      ∑ i, ∫⁻ z, ENNReal.ofReal (besselKernel d 1 (x - z)) *
        measurePotential d 1 (ν.restrict (T i)) z := by
    simp_rw [hpot, Finset.mul_sum]
    exact lintegral_finsetSum _ fun i _ =>
      (hgm.comp (measurable_const.sub measurable_id)).mul (hpm _)
  rw [hsplit]
  -- step 2: each piece is at most `M`
  have hpiece : ∀ i, ∫⁻ z, ENNReal.ofReal (besselKernel d 1 (x - z)) *
      measurePotential d 1 (ν.restrict (T i)) z ≤ M := by
    intro i
    set νi := ν.restrict (T i) with hνi
    by_cases hK : (T i ∩ ν.support).Nonempty
    · -- step 2a: a point `x'` of `K = closure (T_i ∩ supp ν)` nearest to `x`
      set K := closure (T i ∩ ν.support) with hKdef
      obtain ⟨x', hx'K, hx'⟩ := isClosed_closure.exists_infDist_eq_dist
        (hK.mono subset_closure) x
      have hKs : K ⊆ ν.support := closure_minimal inter_subset_right Measure.isClosed_support
      have hKc : K ⊆ (fun w => w - x) ⁻¹' closure (C i) :=
        closure_minimal (fun w hw => subset_closure hw.1)
          (isClosed_closure.preimage (continuous_id.sub continuous_const))
      -- step 2b: every `w ∈ K` is at least as close to `x'` as to `x` (S2f)
      have hnear : ∀ w ∈ K, ‖w - x'‖ ≤ ‖w - x‖ := by
        intro w hw
        have hd : ‖x' - x‖ ≤ ‖w - x‖ := by
          rw [← dist_eq_norm, ← dist_eq_norm, dist_comm x', dist_comm w, ← hx']
          exact Metric.infDist_le_dist_of_mem hw
        have := norm_sub_le_max_of_mem_closure (hCg i) (hKc hx'K) (hKc hw)
        rw [sub_sub_sub_cancel_right, max_eq_right hd] at this
        exact this
      have hae : ∀ᵐ w ∂νi, ‖w - x'‖ ≤ ‖w - x‖ := by
        have hs : ∀ᵐ w ∂ν, w ∈ ν.support := Measure.support_mem_ae
        filter_upwards [ae_restrict_of_ae hs, ae_restrict_mem (hTm i)] with w hws hwT
        exact hnear w (subset_closure ⟨hwT, hws⟩)
      -- step 2c: S2e, then `νi ≤ ν` and the hypothesis at `x' ∈ supp ν`
      refine (lintegral_potential_le_of_nearer hae).trans ((lintegral_mono fun z => ?_).trans
        (hM x' (hKs hx'K)))
      gcongr
      exact lintegral_mono' Measure.restrict_le_self le_rfl
    · -- step 2d: `T_i` misses `supp ν`, so `νi = 0`
      have h0 : νi = 0 := by
        rw [hνi, Measure.restrict_eq_zero]
        exact measure_mono_null (fun w hw => (fun hws => hK ⟨w, hw, hws⟩ : w ∉ ν.support))
          Measure.measure_compl_support
      simp [h0, measurePotential]
  -- step 3: sum over the `N` cones
  calc ∑ i, ∫⁻ z, ENNReal.ofReal (besselKernel d 1 (x - z)) *
        measurePotential d 1 (ν.restrict (T i)) z
      ≤ ∑ _i : Fin N, M := Finset.sum_le_sum fun i _ => hpiece i
    _ = ((N : ℝ≥0) : ℝ≥0∞) * M := by simp

/-- **Subgoal** (Lemma B.1 proof, AM route, S3a, [AM71] §1, p. 878 (`g_α` is continuous off
the origin), used for `ψ_ε ⋆ g_α → g_α` in Prop. 2.1: `g_α` is continuous at every `x ≠ 0`.
Sketch: for `|y| ≥ |x|/2` the subordination integrand is dominated by the slice at `x/2`,
which is integrable (`integrableOn_besselKernel_slice`); continuity of parametric integrals). -/
theorem continuousAt_besselKernel {α : ℝ} (hα : 0 < α) {x : Rd d} (hx : x ≠ 0) :
    ContinuousAt (besselKernel d α) x := by
  set F : Rd d → ℝ → ℝ := fun y δ => Real.exp (-Real.pi * ‖y‖ ^ 2 / δ) *
    Real.exp (-δ / (4 * Real.pi)) * δ ^ ((α - d) / 2) / δ with hF
  have hx2 : (2⁻¹ : ℝ) • x ≠ 0 := smul_ne_zero (by norm_num) hx
  -- step 1: near `x`, `|y| ≥ |x|/2`, so the slice at `x/2` dominates
  have hnear : ∀ᶠ y in 𝓝 x, ‖(2⁻¹ : ℝ) • x‖ ≤ ‖y‖ := by
    have hlt : ‖(2⁻¹ : ℝ) • x‖ < ‖x‖ := by
      rw [norm_smul]; have := norm_pos_iff.2 hx; norm_num; linarith
    filter_upwards [(continuous_norm.tendsto x).eventually (lt_mem_nhds hlt)] with y hy
    exact hy.le
  have hcont : ContinuousAt (fun y => ∫ δ in Ioi (0 : ℝ), F y δ) x := by
    refine continuousAt_of_dominated (bound := F ((2⁻¹ : ℝ) • x)) ?_ ?_
      (integrableOn_besselKernel_slice hα hx2) ?_
    · exact Eventually.of_forall fun y =>
        (by rw [hF]; fun_prop : Measurable (F y)).aestronglyMeasurable
    · filter_upwards [hnear] with y hy
      refine (ae_restrict_mem measurableSet_Ioi).mono fun δ hδ => ?_
      have hδ' : 0 < δ := hδ
      have hnn : 0 ≤ F y δ := div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (Real.exp_pos _).le) (Real.rpow_nonneg hδ'.le _)) hδ'.le
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, hF]
      dsimp only
      have h2 : ‖(2⁻¹ : ℝ) • x‖ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
      have hpi := Real.pi_pos
      have he : Real.exp (-Real.pi * ‖y‖ ^ 2 / δ) ≤
          Real.exp (-Real.pi * ‖(2⁻¹ : ℝ) • x‖ ^ 2 / δ) := by
        refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hδ'.le)
        nlinarith
      gcongr
    · exact Eventually.of_forall fun δ =>
        (by rw [hF]; fun_prop : Continuous fun y => F y δ).continuousAt
  -- step 2: multiply by the normalising constant
  exact (continuousAt_const.mul hcont)

/-- **Subgoal** (Lemma B.1 proof, AM route, S3b, the hypothesis of [AM71] Prop. 2.1 for
`k = g_α`, `k(r) ~ r^{-n} ∫_0^r k(t) t^{n-1} dt` as `r → 0` (p. 879), upper half, in volume
form: `∫_{B(0,R)} g_α ≤ Q₀ R^d g_α(R)` for `0 < R ≤ 1`. Sketch (our own derivation, uniform
in `α` vs `d`): by subordination and Tonelli, `∫_{B_R} g_α = c ∫_0^∞ e^{-δ/4π} δ^{(α-d)/2-1}
∫_{B_R} e^{-π|x|²/δ} dx dδ`; bound the inner integral by `δ^{d/2}` for `δ < R²` (Gaussian
integral) and by `|B_R| = |B_1| R^d` for `δ ≥ R²`. The first part is `≤ c R^α / (α/2)`, the
second `≤ e^π |B_1| R^d g_α(R)` since `e^{-πR²/δ} ≥ e^{-π}` there; and
`g_α(R) ≥ c e^{-π-1} R^{α-d} ∫_1^2 t^{(α-d)/2-1} dt` from `δ ∈ [R², 2R²]`). -/
theorem lintegral_ball_besselKernel_le {α : ℝ} (hα : 0 < α) : ∃ Q : ℝ≥0∞, Q ≠ ⊤ ∧
    ∀ w : Rd d, 0 < ‖w‖ → ‖w‖ ≤ 1 →
      ∫⁻ x in Metric.ball 0 ‖w‖, ENNReal.ofReal (besselKernel d α x) ≤
        Q * ENNReal.ofReal (‖w‖ ^ d) * ENNReal.ofReal (besselKernel d α w) := by
  set β : ℝ := (α - d) / 2 with hβ
  set c : ℝ := ((4 * Real.pi) ^ (α / 2) * Real.Gamma (α / 2))⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.Gamma_pos_of_pos (by linarith)))
  set K : Rd d → ℝ → ℝ := fun x δ => Real.exp (-Real.pi * ‖x‖ ^ 2 / δ) *
    Real.exp (-δ / (4 * Real.pi)) * δ ^ β / δ with hK
  set m : ℝ := min 1 (2 ^ (β - 1)) with hm
  have hm0 : 0 < m := lt_min one_pos (by positivity)
  set B : ℝ≥0∞ := volume (Metric.ball (0 : Rd d) 1) with hB
  set Q : ℝ≥0∞ := ENNReal.ofReal (2 / α * Real.exp (Real.pi + 1) / m) +
    ENNReal.ofReal (Real.exp Real.pi) * B with hQ
  refine ⟨Q, ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne⟩, fun w hw0 hw1 => ?_⟩
  set R := ‖w‖ with hR
  have hw : w ≠ 0 := norm_pos_iff.1 hw0
  have : Nontrivial (Rd d) := ⟨⟨w, 0, hw⟩⟩
  have hKm : Measurable (Function.uncurry fun x δ => ENNReal.ofReal (K x δ)) := by
    rw [hK]; fun_prop
  have hKnn : ∀ x, ∀ δ, 0 < δ → 0 ≤ K x δ := fun x δ hδ =>
    div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (Real.rpow_nonneg hδ.le _)) hδ.le
  -- step 1: subordination, `g_α(x) = c ∫_0^∞ K(x, δ) dδ` for `x ≠ 0`
  have hrep : ∀ x : Rd d, x ≠ 0 → ENNReal.ofReal (besselKernel d α x) =
      ENNReal.ofReal c * ∫⁻ δ in Ioi 0, ENNReal.ofReal (K x δ) := by
    intro x hx
    rw [besselKernel, ENNReal.ofReal_mul hc0.le, ofReal_integral_eq_lintegral_ofReal
      (integrableOn_besselKernel_slice hα hx)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun δ hδ => hKnn x δ hδ))]
  have hne : ∀ᵐ x : Rd d, x ≠ 0 := by
    rw [ae_iff]; simp only [not_not, ofPred_eq_eq_singleton]; exact measure_singleton 0
  -- step 2: Tonelli
  have hswap : ∫⁻ x in Metric.ball 0 R, ENNReal.ofReal (besselKernel d α x) =
      ENNReal.ofReal c * ∫⁻ δ in Ioi 0, ∫⁻ x in Metric.ball 0 R, ENNReal.ofReal (K x δ) := by
    have hIm : Measurable fun x => ∫⁻ δ in Ioi 0, ENNReal.ofReal (K x δ) :=
      hKm.lintegral_prod_right'
    rw [lintegral_congr_ae ((ae_restrict_of_ae hne).mono fun x hx => hrep x hx),
      lintegral_const_mul _ hIm, lintegral_lintegral_swap hKm.aemeasurable]
  -- step 3: the inner Gaussian integral, `≤ δ^{d/2}` and `≤ |B_R|`
  have hinner : ∀ δ, 0 < δ → ∫⁻ x in Metric.ball 0 R, ENNReal.ofReal (K x δ) ≤
      ENNReal.ofReal (Real.exp (-δ / (4 * Real.pi)) * δ ^ β / δ) *
        min (ENNReal.ofReal (δ ^ ((d : ℝ) / 2))) (volume (Metric.ball (0 : Rd d) R)) := by
    intro δ hδ
    have hsplit : ∀ x, ENNReal.ofReal (K x δ) =
        ENNReal.ofReal (Real.exp (-δ / (4 * Real.pi)) * δ ^ β / δ) *
          ENNReal.ofReal (Real.exp (-Real.pi * ‖x‖ ^ 2 / δ)) := fun x => by
      rw [← ENNReal.ofReal_mul (by positivity), hK]; congr 1; ring
    simp_rw [hsplit]
    rw [lintegral_const_mul _ (by fun_prop)]
    gcongr
    refine le_min ?_ ?_
    · have hg : Integrable (fun x : Rd d => Real.exp (-Real.pi * ‖x‖ ^ 2 / δ)) := by
        refine Integrable.of_integral_ne_zero ?_
        rw [besselKernel.integral_exp_slice hδ]
        exact (Real.rpow_pos_of_pos hδ _).ne'
      calc ∫⁻ x in Metric.ball (0 : Rd d) R, ENNReal.ofReal (Real.exp (-Real.pi * ‖x‖ ^ 2 / δ))
          ≤ ∫⁻ x : Rd d, ENNReal.ofReal (Real.exp (-Real.pi * ‖x‖ ^ 2 / δ)) :=
            setLIntegral_le_lintegral _ _
        _ = _ := by
          rw [← ofReal_integral_eq_lintegral_ofReal hg
            (Eventually.of_forall fun x => (Real.exp_pos _).le),
            besselKernel.integral_exp_slice hδ]
    · calc ∫⁻ x in Metric.ball (0 : Rd d) R, ENNReal.ofReal (Real.exp (-Real.pi * ‖x‖ ^ 2 / δ))
          ≤ ∫⁻ _x in Metric.ball (0 : Rd d) R, 1 := by
            refine lintegral_mono fun x => ?_
            rw [← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
            have := Real.pi_pos
            exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖x‖]) hδ.le
        _ = _ := by rw [setLIntegral_const, one_mul]
  -- step 4: split `δ < R²` / `δ ≥ R²`
  have hR2 : 0 < R ^ 2 := by positivity
  have hsmall : ∫⁻ δ in Ioc 0 (R ^ 2), ENNReal.ofReal (Real.exp (-δ / (4 * Real.pi)) *
      δ ^ β / δ) * ENNReal.ofReal (δ ^ ((d : ℝ) / 2)) ≤ ENNReal.ofReal (2 / α * R ^ α) := by
    calc _ ≤ ∫⁻ δ in Ioc 0 (R ^ 2), ENNReal.ofReal (δ ^ (α / 2 - 1)) := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun δ hδ => ?_)
          have hδ0 : 0 < δ := hδ.1
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have he : Real.exp (-δ / (4 * Real.pi)) ≤ 1 :=
            Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
          have hp : δ ^ β / δ * δ ^ ((d : ℝ) / 2) = δ ^ (α / 2 - 1) := by
            rw [div_mul_eq_mul_div, ← Real.rpow_add hδ0, Real.rpow_sub_one hδ0.ne', hβ]
            congr 2; ring
          calc Real.exp (-δ / (4 * Real.pi)) * δ ^ β / δ * δ ^ ((d : ℝ) / 2)
              = Real.exp (-δ / (4 * Real.pi)) * (δ ^ β / δ * δ ^ ((d : ℝ) / 2)) := by ring
            _ ≤ 1 * (δ ^ β / δ * δ ^ ((d : ℝ) / 2)) := by gcongr
            _ = _ := by rw [one_mul, hp]
      _ = ENNReal.ofReal (2 / α * R ^ α) := by
          have hint : IntervalIntegrable (fun δ : ℝ => δ ^ (α / 2 - 1)) volume 0 (R ^ 2) :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith)
          rw [← ofReal_integral_eq_lintegral_ofReal
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR2.le).1 hint)
            ((ae_restrict_mem measurableSet_Ioc).mono fun δ hδ =>
              Real.rpow_nonneg (le_of_lt hδ.1) _),
            ← intervalIntegral.integral_of_le hR2.le, integral_rpow (Or.inl (by linarith))]
          congr 1
          rw [show α / 2 - 1 + 1 = α / 2 by ring, Real.zero_rpow (by positivity), sub_zero,
            ← Real.rpow_natCast R 2, ← Real.rpow_mul hw0.le]
          push_cast
          rw [show (2 : ℝ) * (α / 2) = α by ring]
          field_simp
  have hlarge : ∫⁻ δ in Ioi (R ^ 2), ENNReal.ofReal (Real.exp (-δ / (4 * Real.pi)) *
      δ ^ β / δ) ≤ ENNReal.ofReal (Real.exp Real.pi) * ∫⁻ δ in Ioi 0, ENNReal.ofReal (K w δ) := by
    calc _ ≤ ∫⁻ δ in Ioi (R ^ 2), ENNReal.ofReal (Real.exp Real.pi) * ENNReal.ofReal (K w δ) := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun δ hδ => ?_)
          have hδ0 : 0 < δ := hR2.trans hδ
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 1 ≤ Real.exp Real.pi * Real.exp (-Real.pi * ‖w‖ ^ 2 / δ) := by
            rw [← Real.exp_add, Real.one_le_exp_iff, ← hR]
            have : R ^ 2 / δ ≤ 1 := (div_le_one hδ0).2 (le_of_lt hδ)
            have := Real.pi_pos
            have h3 : -Real.pi * R ^ 2 / δ = -(Real.pi * (R ^ 2 / δ)) := by ring
            rw [h3]; nlinarith
          have h0 : 0 ≤ Real.exp (-δ / (4 * Real.pi)) * δ ^ β / δ := by positivity
          calc Real.exp (-δ / (4 * Real.pi)) * δ ^ β / δ
              ≤ (Real.exp Real.pi * Real.exp (-Real.pi * ‖w‖ ^ 2 / δ)) *
                (Real.exp (-δ / (4 * Real.pi)) * δ ^ β / δ) := le_mul_of_one_le_left h0 h1
            _ = _ := by rw [hK]; ring
      _ ≤ ENNReal.ofReal (Real.exp Real.pi) * ∫⁻ δ in Ioi 0, ENNReal.ofReal (K w δ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
  -- step 5: lower bound `R^α ≤ e^{π+1} m⁻¹ R^d ∫_0^∞ K(w, δ) dδ` from `δ ∈ [R², 2R²]`
  have hlow : ENNReal.ofReal (m * R ^ α) ≤ ENNReal.ofReal (Real.exp (Real.pi + 1)) *
      ENNReal.ofReal (R ^ d) * ∫⁻ δ in Ioi 0, ENNReal.ofReal (K w δ) := by
    have hpt : ∀ δ ∈ Icc (R ^ 2) (2 * R ^ 2), ENNReal.ofReal (m * R ^ (α - d) / R ^ 2) ≤
        ENNReal.ofReal (Real.exp (Real.pi + 1)) * ENNReal.ofReal (K w δ) := by
      intro δ hδ
      have hδ0 : 0 < δ := hR2.trans_le hδ.1
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      set t := δ / R ^ 2 with ht
      have ht1 : 1 ≤ t := (le_div_iff₀ hR2).2 (by linarith [hδ.1])
      have ht2 : t ≤ 2 := (div_le_iff₀ hR2).2 hδ.2
      have hδt : δ = t * R ^ 2 := by rw [ht]; field_simp
      have hmt : m ≤ t ^ (β - 1) := by
        rcases le_or_gt 0 (β - 1) with hb | hb
        · exact (min_le_left _ _).trans (Real.one_le_rpow ht1 hb)
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by linarith) ht2 hb.le)
      have e1 : δ ^ β / δ = δ ^ (β - 1) := (Real.rpow_sub_one hδ0.ne' β).symm
      have e2 : (R ^ 2) ^ (β - 1) = R ^ (α - d) / R ^ 2 := by
        calc (R ^ 2) ^ (β - 1) = R ^ ((2 : ℝ) * (β - 1)) := by
              rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hw0.le]; norm_num
          _ = R ^ ((α - d) - 2) := by congr 1; rw [hβ]; ring
          _ = R ^ (α - d) / R ^ (2 : ℝ) := Real.rpow_sub hw0 _ _
          _ = _ := by rw [Real.rpow_two]
      have hpow : δ ^ β / δ = t ^ (β - 1) * (R ^ (α - d) / R ^ 2) := by
        rw [e1, hδt, Real.mul_rpow (by linarith) hR2.le, e2]
      have he : Real.exp (-(Real.pi + 1)) ≤ Real.exp (-Real.pi * ‖w‖ ^ 2 / δ) *
          Real.exp (-δ / (4 * Real.pi)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hpi := Real.pi_pos
        have h1 : Real.pi * R ^ 2 / δ ≤ Real.pi := by
          rw [div_le_iff₀ hδ0]; nlinarith [hδ.1]
        have h2 : δ / (4 * Real.pi) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : R ^ 2 ≤ 1 := by nlinarith
          nlinarith [hδ.2, Real.pi_gt_three]
        have h3 : -Real.pi * ‖w‖ ^ 2 / δ = -(Real.pi * R ^ 2 / δ) := by rw [hR]; ring
        have h4 : -δ / (4 * Real.pi) = -(δ / (4 * Real.pi)) := by ring
        rw [h3, h4]; linarith
      have hRp : 0 ≤ R ^ (α - d) / R ^ 2 := by positivity
      calc m * R ^ (α - d) / R ^ 2 = m * (R ^ (α - d) / R ^ 2) := by ring
        _ ≤ t ^ (β - 1) * (R ^ (α - d) / R ^ 2) := by gcongr
        _ = Real.exp (Real.pi + 1) * Real.exp (-(Real.pi + 1)) * (δ ^ β / δ) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, hpow]
        _ ≤ Real.exp (Real.pi + 1) * (Real.exp (-Real.pi * ‖w‖ ^ 2 / δ) *
            Real.exp (-δ / (4 * Real.pi))) * (δ ^ β / δ) := by gcongr
        _ = _ := by rw [hK]; ring
    calc ENNReal.ofReal (m * R ^ α)
        = ENNReal.ofReal (R ^ d) * (ENNReal.ofReal (m * R ^ (α - d) / R ^ 2) *
            volume (Icc (R ^ 2) (2 * R ^ 2))) := by
          rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.rpow_sub hw0, Real.rpow_natCast]
          field_simp
          ring
      _ = ENNReal.ofReal (R ^ d) * ∫⁻ _δ in Icc (R ^ 2) (2 * R ^ 2),
            ENNReal.ofReal (m * R ^ (α - d) / R ^ 2) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (R ^ d) * ∫⁻ δ in Icc (R ^ 2) (2 * R ^ 2),
            ENNReal.ofReal (Real.exp (Real.pi + 1)) * ENNReal.ofReal (K w δ) := by
          refine mul_le_mul' le_rfl ?_
          exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono hpt)
      _ ≤ ENNReal.ofReal (R ^ d) * (ENNReal.ofReal (Real.exp (Real.pi + 1)) *
            ∫⁻ δ in Ioi 0, ENNReal.ofReal (K w δ)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact fun δ (hδ : δ ∈ Icc (R ^ 2) (2 * R ^ 2)) => mem_Ioi.2 (hR2.trans_le hδ.1)
      _ = _ := by ring
  -- step 6: assemble
  have hBR : volume (Metric.ball (0 : Rd d) R) = ENNReal.ofReal (R ^ d) * B := by
    rw [Measure.addHaar_ball_of_pos _ _ hw0, finrank_euclideanSpace, Fintype.card_fin]
  set I := ∫⁻ δ in Ioi 0, ENNReal.ofReal (K w δ) with hI
  have hgw : ENNReal.ofReal (besselKernel d α w) = ENNReal.ofReal c * I := hrep w hw
  rw [hswap, hgw]
  have hfirst : ENNReal.ofReal (2 / α * R ^ α) ≤
      ENNReal.ofReal (2 / α * Real.exp (Real.pi + 1) / m) * ENNReal.ofReal (R ^ d) * I := by
    calc ENNReal.ofReal (2 / α * R ^ α)
        = ENNReal.ofReal (2 / α / m) * ENNReal.ofReal (m * R ^ α) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
      _ ≤ ENNReal.ofReal (2 / α / m) * (ENNReal.ofReal (Real.exp (Real.pi + 1)) *
            ENNReal.ofReal (R ^ d) * I) := mul_le_mul' le_rfl hlow
      _ = _ := by
          rw [show 2 / α * Real.exp (Real.pi + 1) / m = 2 / α / m * Real.exp (Real.pi + 1) by
            ring, ENNReal.ofReal_mul (by positivity)]
          ring
  calc ENNReal.ofReal c * ∫⁻ δ in Ioi 0, ∫⁻ x in Metric.ball 0 R, ENNReal.ofReal (K x δ)
      ≤ ENNReal.ofReal c * ∫⁻ δ in Ioi 0,
          ENNReal.ofReal (Real.exp (-δ / (4 * Real.pi)) * δ ^ β / δ) *
            min (ENNReal.ofReal (δ ^ ((d : ℝ) / 2))) (volume (Metric.ball (0 : Rd d) R)) := by
        gcongr ENNReal.ofReal c * ?_
        exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono hinner)
    _ ≤ ENNReal.ofReal c * ((∫⁻ δ in Ioc 0 (R ^ 2),
          ENNReal.ofReal (Real.exp (-δ / (4 * Real.pi)) * δ ^ β / δ) *
            ENNReal.ofReal (δ ^ ((d : ℝ) / 2))) +
          (∫⁻ δ in Ioi (R ^ 2), ENNReal.ofReal (Real.exp (-δ / (4 * Real.pi)) * δ ^ β / δ)) *
            volume (Metric.ball (0 : Rd d) R)) := by
        gcongr ENNReal.ofReal c * ?_
        rw [← Ioc_union_Ioi_eq_Ioi hR2.le]
        refine (lintegral_union_le _ _ _).trans ?_
        have h1 : ∫⁻ δ in Ioc 0 (R ^ 2), ENNReal.ofReal (Real.exp (-δ / (4 * Real.pi)) *
            δ ^ β / δ) * min (ENNReal.ofReal (δ ^ ((d : ℝ) / 2)))
              (volume (Metric.ball (0 : Rd d) R)) ≤
            ∫⁻ δ in Ioc 0 (R ^ 2), ENNReal.ofReal (Real.exp (-δ / (4 * Real.pi)) * δ ^ β / δ) *
              ENNReal.ofReal (δ ^ ((d : ℝ) / 2)) :=
          lintegral_mono fun δ => by gcongr; exact min_le_left _ _
        have h2 : ∫⁻ δ in Ioi (R ^ 2), ENNReal.ofReal (Real.exp (-δ / (4 * Real.pi)) *
            δ ^ β / δ) * min (ENNReal.ofReal (δ ^ ((d : ℝ) / 2)))
              (volume (Metric.ball (0 : Rd d) R)) ≤
            (∫⁻ δ in Ioi (R ^ 2), ENNReal.ofReal (Real.exp (-δ / (4 * Real.pi)) * δ ^ β / δ)) *
              volume (Metric.ball (0 : Rd d) R) := by
          rw [← lintegral_mul_const' _ _ (measure_ball_lt_top.ne)]
          exact lintegral_mono fun δ => by gcongr; exact min_le_right _ _
        exact add_le_add h1 h2
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (2 / α * Real.exp (Real.pi + 1) / m) *
          ENNReal.ofReal (R ^ d) * I +
          ENNReal.ofReal (Real.exp Real.pi) * I * (ENNReal.ofReal (R ^ d) * B)) := by
        rw [← hBR]
        gcongr ENNReal.ofReal c * ?_
        exact add_le_add (hfirst.trans' hsmall) (mul_le_mul' hlarge le_rfl)
    _ = Q * ENNReal.ofReal (R ^ d) * (ENNReal.ofReal c * I) := by rw [hQ]; ring

/-- **Subgoal** (Lemma B.1 proof, AM route, S3c, the doubling step in the proof of [AM71]
Prop. 2.1, p. 880, `k(r) ≤ n r^{-n} ∫_0^r k(t) t^{n-1} dt ≤ Q k(2r)` for small `r`: there is
`Q` with `g_α(y) ≤ Q g_α(w)` whenever `y, w ≠ 0`, `|w| ≤ 1` and `|w| ≤ 2|y|`. Sketch: if
`|y| ≥ |w|` use S2a; else `g_α(y) |B_{|w|/2}| ≤ ∫_{B_{|w|/2}} g_α ≤ ∫_{B_{|w|}} g_α` (S2a,
radial monotonicity) and S3b, with `|B_{|w|/2}| = 2^{-d} |B_1| |w|^d`). -/
theorem besselKernel_le_mul_of_norm_le_two_mul {α : ℝ} (hα : 0 < α) : ∃ Q : ℝ, 0 < Q ∧
    ∀ y w : Rd d, y ≠ 0 → w ≠ 0 → ‖w‖ ≤ 1 → ‖w‖ ≤ 2 * ‖y‖ →
      besselKernel d α y ≤ Q * besselKernel d α w := by
  obtain ⟨Q₀, hQ₀, hb⟩ := lintegral_ball_besselKernel_le (d := d) hα
  set B : ℝ≥0∞ := volume (Metric.ball (0 : Rd d) 1) with hB
  set C : ℝ≥0∞ := Q₀ * ENNReal.ofReal (2 ^ d) * B⁻¹ with hC
  refine ⟨C.toReal + 1, by positivity, fun y w hy hw hw1 hwy => ?_⟩
  have hgn : ∀ z, 0 ≤ besselKernel d α z := besselKernel.nonneg hα
  rcases le_or_gt ‖w‖ ‖y‖ with hle | hlt
  · -- `|w| ≤ |y|`: radial monotonicity (S2a)
    calc besselKernel d α y ≤ besselKernel d α w := besselKernel_le_of_norm_le hα hw hle
      _ ≤ _ := le_mul_of_one_le_left (hgn w) (by linarith [ENNReal.toReal_nonneg (a := C)])
  -- `|y| < |w| ≤ 2|y|`: average over `B(0, |w|/2)` and S3b
  have : Nontrivial (Rd d) := ⟨⟨w, 0, hw⟩⟩
  set R := ‖w‖ with hR
  have hR0 : 0 < R := norm_pos_iff.2 hw
  have hB0 : B ≠ 0 := (Metric.measure_ball_pos volume (0 : Rd d) one_pos).ne'
  have hBt : B ≠ ⊤ := measure_ball_lt_top.ne
  have hne : ∀ᵐ x : Rd d, x ≠ 0 := by
    rw [ae_iff]; simp only [not_not, ofPred_eq_eq_singleton]; exact measure_singleton 0
  have hlow : ENNReal.ofReal (besselKernel d α y) * volume (Metric.ball (0 : Rd d) (R / 2)) ≤
      ∫⁻ x in Metric.ball 0 R, ENNReal.ofReal (besselKernel d α x) := by
    calc ENNReal.ofReal (besselKernel d α y) * volume (Metric.ball (0 : Rd d) (R / 2))
        = ∫⁻ _x in Metric.ball (0 : Rd d) (R / 2), ENNReal.ofReal (besselKernel d α y) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Metric.ball (0 : Rd d) (R / 2), ENNReal.ofReal (besselKernel d α x) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
            ae_restrict_of_ae hne] with x hx hx0
          refine ENNReal.ofReal_le_ofReal (besselKernel_le_of_norm_le hα hx0 ?_)
          rw [Metric.mem_ball, dist_zero_right] at hx
          linarith
      _ ≤ _ := lintegral_mono_set (Metric.ball_subset_ball (by linarith))
  have hvol : volume (Metric.ball (0 : Rd d) (R / 2)) = ENNReal.ofReal ((R / 2) ^ d) * B := by
    rw [Measure.addHaar_ball_of_pos _ _ (by positivity), finrank_euclideanSpace,
      Fintype.card_fin]
  have hkey : ENNReal.ofReal (besselKernel d α y) ≤ C * ENNReal.ofReal (besselKernel d α w) := by
    have h1 := hlow.trans (hb w hR0 hw1)
    rw [hvol] at h1
    have hRd : ENNReal.ofReal (R ^ d) = ENNReal.ofReal (2 ^ d) * ENNReal.ofReal ((R / 2) ^ d) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]; ring_nf
    have hpos : ENNReal.ofReal ((R / 2) ^ d) * B ≠ 0 :=
      mul_ne_zero (by simpa using pow_pos (half_pos hR0) d) hB0
    have hfin : ENNReal.ofReal ((R / 2) ^ d) * B ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt
    rw [← ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl hfin)] at h1
    refine h1.trans (le_of_eq ?_)
    have hr0 : ENNReal.ofReal ((R / 2) ^ d) ≠ 0 := by simpa using pow_pos (half_pos hR0) d
    have hrt : ENNReal.ofReal ((R / 2) ^ d) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [hRd, hC, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hr0) (Or.inl hrt)]
    calc (ENNReal.ofReal ((R / 2) ^ d))⁻¹ * B⁻¹ *
          (Q₀ * (ENNReal.ofReal (2 ^ d) * ENNReal.ofReal ((R / 2) ^ d)) *
            ENNReal.ofReal (besselKernel d α w))
        = ((ENNReal.ofReal ((R / 2) ^ d))⁻¹ * ENNReal.ofReal ((R / 2) ^ d)) *
          (Q₀ * ENNReal.ofReal (2 ^ d) * B⁻¹ * ENNReal.ofReal (besselKernel d α w)) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hr0 hrt, one_mul]
  have hCt : C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hQ₀ ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.2 hB0)
  rw [← ENNReal.ofReal_toReal hCt, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (hgn w))] at hkey
  exact hkey.trans (mul_le_mul_of_nonneg_right (by linarith) (hgn w))

/-- **Subgoal** (Lemma B.1 proof, AM route, S3d, the decay of `g_α` at infinity, [AM71] §1,
p. 878, `g_α(x) ~ |x|^{(α-n-1)/2} e^{-|x|}` as `|x| → ∞`, in the ratio form needed for
dominated convergence in Prop. 2.1 away from the vertex: there is `Q` with
`g_α(y) ≤ Q g_α(w)` whenever `|w| ≥ 1` and `|w - y| ≤ 1/2`. Sketch: by S2a it suffices to
compare radii `s` and `s + 1/2`, `s ≥ 1/2`. Substituting `δ = 2πs t`,
`g_α(s) = c (2πs)^β H(s)`, `β = (α-d)/2`, `H(s) = ∫_0^∞ e^{-s c(t)} t^{β-1} dt`,
`c(t) = (t + 1/t)/2 ≥ 1`. On `{c ≤ 2}`, `e^{-c/2} ≥ e^{-1}`; on `{c > 2}`,
`e^{-s c} ≤ e^{-2s} e^{-(c-2)/2}` while `∫_{c ≤ 3/2} e^{-s c} t^{β-1} ≥ m e^{-3s/2}`; so
`H(s) ≤ Q' H(s + 1/2)` and `((s+1/2)/s)^{|β|} ≤ 2^{|β|}` (our own derivation of the ratio
bound from the subordination formula)). -/
theorem besselKernel_le_mul_of_one_le_norm {α : ℝ} (hα : 0 < α) : ∃ Q : ℝ, 0 < Q ∧
    ∀ y w : Rd d, 1 ≤ ‖w‖ → ‖w - y‖ ≤ 1 / 2 → besselKernel d α y ≤ Q * besselKernel d α w := by
  set β : ℝ := (α - d) / 2 with hβ
  set c : ℝ := ((4 * Real.pi) ^ (α / 2) * Real.Gamma (α / 2))⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.Gamma_pos_of_pos (by linarith)))
  have hpi := Real.pi_pos
  set k : ℝ → ℝ → ℝ := fun r δ => Real.exp (-Real.pi * r ^ 2 / δ) *
    Real.exp (-δ / (4 * Real.pi)) * δ ^ β / δ with hk
  set J : ℝ → ℝ≥0∞ := fun r => ∫⁻ δ in Ioi 0, ENNReal.ofReal (k r δ) with hJ
  have hknn : ∀ r δ, 0 < δ → 0 ≤ k r δ := fun r δ hδ =>
    div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (Real.rpow_nonneg hδ.le _)) hδ.le
  -- step 1: subordination, `g_α(x) = c J(|x|)` for `x ≠ 0`
  have hrep : ∀ x : Rd d, x ≠ 0 → ENNReal.ofReal (besselKernel d α x) =
      ENNReal.ofReal c * J ‖x‖ := by
    intro x hx
    rw [besselKernel, ENNReal.ofReal_mul hc0.le, ofReal_integral_eq_lintegral_ofReal
      (integrableOn_besselKernel_slice hα hx)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun δ hδ => hknn _ δ hδ))]
  -- step 2: `J` is nonincreasing
  have hJmono : ∀ r r' : ℝ, 0 ≤ r → r ≤ r' → J r' ≤ J r := by
    intro r r' hr hrr
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun δ hδ => ?_)
    have hδ0 : (0 : ℝ) < δ := hδ
    refine ENNReal.ofReal_le_ofReal ?_
    have he : Real.exp (-Real.pi * r' ^ 2 / δ) ≤ Real.exp (-Real.pi * r ^ 2 / δ) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right
        (by have := pow_le_pow_left₀ hr hrr 2; nlinarith) hδ0.le)
    simp only [hk]
    gcongr
  -- step 3: constants: the tail sup `C₂`, the window minimum `m`
  set n : ℕ := ⌈1 - β⌉₊ with hn
  have hnβ : 0 ≤ (n : ℝ) + (β - 1) := by have := Nat.le_ceil (1 - β); linarith
  set C₂ : ℝ := n.factorial * (8 / Real.pi) ^ n * (Real.pi / 2) ^ ((n : ℝ) + (β - 1)) with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  have hsup : ∀ v : ℝ, 0 < v → v ≤ Real.pi / 2 →
      Real.exp (-(Real.pi / (8 * v))) * v ^ (β - 1) ≤ C₂ := by
    intro v hv hv2
    have hx : 0 < Real.pi / (8 * v) := by positivity
    have he : Real.exp (-(Real.pi / (8 * v))) ≤ n.factorial * (8 / Real.pi) ^ n * v ^ n := by
      rw [Real.exp_neg]
      have h1 := Real.pow_div_factorial_le_exp (Real.pi / (8 * v)) hx.le n
      have h2 : 0 < (Real.pi / (8 * v)) ^ n / n.factorial := by positivity
      calc (Real.exp (Real.pi / (8 * v)))⁻¹ ≤ ((Real.pi / (8 * v)) ^ n / n.factorial)⁻¹ :=
            inv_anti₀ h2 h1
        _ = _ := by
          rw [inv_div, div_pow, div_pow, mul_pow]
          field_simp
    calc Real.exp (-(Real.pi / (8 * v))) * v ^ (β - 1)
        ≤ n.factorial * (8 / Real.pi) ^ n * v ^ n * v ^ (β - 1) := by gcongr
      _ = n.factorial * (8 / Real.pi) ^ n * v ^ ((n : ℝ) + (β - 1)) := by
          rw [Real.rpow_add hv, Real.rpow_natCast]; ring
      _ ≤ C₂ := by
          rw [hC₂]; gcongr
  set m : ℝ := min (2 ^ (β - 1)) (3 ^ (β - 1)) with hm
  have hm0 : 0 < m := lt_min (by positivity) (by positivity)
  set C₃ : ℝ := C₂ / (2 * Real.pi ^ (β - 1) * m) with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  -- step 4: `J(s) ≤ e³ (1 + C₃) J(s + 1/2)` for `s ≥ 1/2`
  have hratio : ∀ s : ℝ, 1 / 2 ≤ s →
      J s ≤ ENNReal.ofReal (Real.exp 3 * (1 + C₃)) * J (s + 1 / 2) := by
    intro s hs
    have hs0 : 0 < s := by linarith
    set a := Real.pi * s / 2 with ha
    have ha0 : 0 < a := by positivity
    -- (i) on `δ > a`, `k(s, δ) ≤ e³ k(s + 1/2, δ)`
    have hfar : ∀ δ, a < δ → k s δ ≤ Real.exp 3 * k (s + 1 / 2) δ := by
      intro δ hδ
      have hδ0 : 0 < δ := ha0.trans hδ
      have h1 : Real.exp (-Real.pi * s ^ 2 / δ) ≤
          Real.exp 3 * Real.exp (-Real.pi * (s + 1 / 2) ^ 2 / δ) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h2 : Real.pi * (s + 1 / 4) / δ ≤ 3 := by
          rw [div_le_iff₀ hδ0]
          have : Real.pi * s / 2 < δ := hδ
          nlinarith
        have h3 : -Real.pi * s ^ 2 / δ = -Real.pi * (s + 1 / 2) ^ 2 / δ +
            Real.pi * (s + 1 / 4) / δ := by field_simp; ring
        linarith
      simp only [hk]
      have h0 : 0 ≤ Real.exp (-δ / (4 * Real.pi)) * δ ^ β / δ := by positivity
      calc Real.exp (-Real.pi * s ^ 2 / δ) * Real.exp (-δ / (4 * Real.pi)) * δ ^ β / δ
          = Real.exp (-Real.pi * s ^ 2 / δ) * (Real.exp (-δ / (4 * Real.pi)) * δ ^ β / δ) := by
            ring
        _ ≤ (Real.exp 3 * Real.exp (-Real.pi * (s + 1 / 2) ^ 2 / δ)) *
            (Real.exp (-δ / (4 * Real.pi)) * δ ^ β / δ) := by gcongr
        _ = _ := by ring
    have hfarI : ∀ S : Set ℝ, S ⊆ Ioi a → MeasurableSet S →
        ∫⁻ δ in S, ENNReal.ofReal (k s δ) ≤ ENNReal.ofReal (Real.exp 3) * J (s + 1 / 2) := by
      intro S hS hSm
      calc ∫⁻ δ in S, ENNReal.ofReal (k s δ)
          ≤ ∫⁻ δ in S, ENNReal.ofReal (Real.exp 3) * ENNReal.ofReal (k (s + 1 / 2) δ) := by
            refine lintegral_mono_ae ((ae_restrict_mem hSm).mono fun δ hδ => ?_)
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
            exact ENNReal.ofReal_le_ofReal (hfar δ (hS hδ))
        _ = ENNReal.ofReal (Real.exp 3) * ∫⁻ δ in S, ENNReal.ofReal (k (s + 1 / 2) δ) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := mul_le_mul' le_rfl
            (lintegral_mono_set fun δ hδ => mem_Ioi.2 (ha0.trans (hS hδ)))
    -- (ii) the tail `δ ≤ a`: `k(s, δ) ≤ e^{-3s/2} s^{β-1} C₂`
    have htail : ∀ δ ∈ Ioc 0 a, k s δ ≤ Real.exp (-(3 / 2 * s)) * s ^ (β - 1) * C₂ := by
      intro δ hδ
      obtain ⟨hδ0, hδa⟩ := hδ
      set v := δ / s with hv
      have hv0 : 0 < v := div_pos hδ0 hs0
      have hv2 : v ≤ Real.pi / 2 := by rw [hv, div_le_iff₀ hs0]; linarith
      have hδv : δ = s * v := by rw [hv]; field_simp
      have he1 : Real.exp (-Real.pi * s ^ 2 / δ) ≤
          Real.exp (-(3 / 2 * s)) * Real.exp (-(Real.pi / (8 * v))) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        rw [hδv]
        have hq : Real.pi * s / (s * v) = Real.pi / v := by field_simp
        have h1 : 2 ≤ Real.pi / v := by rw [le_div_iff₀ hv0]; linarith
        have h2 : Real.pi / (8 * v) ≤ s * (Real.pi / v) / 4 := by
          rw [show Real.pi / (8 * v) = Real.pi / v / 8 by rw [div_div, mul_comm]]
          have : 0 < Real.pi / v := by positivity
          nlinarith
        have h3 : -Real.pi * s ^ 2 / (s * v) = -(s * (Real.pi / v)) := by field_simp
        rw [h3]; nlinarith
      have hpow : δ ^ β / δ = s ^ (β - 1) * v ^ (β - 1) := by
        rw [← Real.rpow_sub_one hδ0.ne', hδv, Real.mul_rpow hs0.le hv0.le]
      have hexp : Real.exp (-δ / (4 * Real.pi)) ≤ 1 :=
        Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      simp only [hk]
      calc Real.exp (-Real.pi * s ^ 2 / δ) * Real.exp (-δ / (4 * Real.pi)) * δ ^ β / δ
          = Real.exp (-Real.pi * s ^ 2 / δ) * Real.exp (-δ / (4 * Real.pi)) * (δ ^ β / δ) := by
            ring
        _ ≤ (Real.exp (-(3 / 2 * s)) * Real.exp (-(Real.pi / (8 * v)))) * 1 *
            (s ^ (β - 1) * v ^ (β - 1)) := by rw [hpow]; gcongr
        _ = Real.exp (-(3 / 2 * s)) * s ^ (β - 1) *
            (Real.exp (-(Real.pi / (8 * v))) * v ^ (β - 1)) := by ring
        _ ≤ _ := by gcongr; exact hsup v hv0 hv2
    -- (iii) the window `δ ∈ [2πs, 3πs]`: `k(s, δ) ≥ e^{-5s/4} (πs)^{β-1} m`
    have hwin : ∀ δ ∈ Icc (2 * Real.pi * s) (3 * Real.pi * s),
        Real.exp (-(5 / 4 * s)) * (Real.pi * s) ^ (β - 1) * m ≤ k s δ := by
      intro δ hδ
      obtain ⟨h1, h2⟩ := hδ
      have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) h1
      set t := δ / (Real.pi * s) with ht
      have hps : 0 < Real.pi * s := by positivity
      have ht2 : 2 ≤ t := by rw [ht, le_div_iff₀ hps]; linarith
      have ht3 : t ≤ 3 := by rw [ht, div_le_iff₀ hps]; linarith
      have hδt : δ = Real.pi * s * t := by rw [ht]; field_simp
      have hmt : m ≤ t ^ (β - 1) := by
        rcases le_or_gt 0 (β - 1) with hb | hb
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) ht2 hb)
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by linarith) ht3 hb.le)
      have hpow : δ ^ β / δ = (Real.pi * s) ^ (β - 1) * t ^ (β - 1) := by
        rw [← Real.rpow_sub_one hδ0.ne', hδt, Real.mul_rpow hps.le (by linarith)]
      have he : Real.exp (-(5 / 4 * s)) ≤
          Real.exp (-Real.pi * s ^ 2 / δ) * Real.exp (-δ / (4 * Real.pi)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have e1 : Real.pi * s ^ 2 / δ ≤ s / 2 := by
          rw [div_le_iff₀ hδ0]; nlinarith
        have e2 : δ / (4 * Real.pi) ≤ 3 / 4 * s := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        have e3 : -Real.pi * s ^ 2 / δ = -(Real.pi * s ^ 2 / δ) := by ring
        have e4 : -δ / (4 * Real.pi) = -(δ / (4 * Real.pi)) := by ring
        rw [e3, e4]; linarith
      simp only [hk]
      calc Real.exp (-(5 / 4 * s)) * (Real.pi * s) ^ (β - 1) * m
          ≤ (Real.exp (-Real.pi * s ^ 2 / δ) * Real.exp (-δ / (4 * Real.pi))) *
            ((Real.pi * s) ^ (β - 1) * t ^ (β - 1)) := by
            rw [mul_assoc]; gcongr
        _ = _ := by rw [← hpow]; ring
    -- (iv) assemble: tail `≤ C₃ ·` window `≤ C₃ e³ J(s + 1/2)`
    have hT : ∫⁻ δ in Ioc 0 a, ENNReal.ofReal (k s δ) ≤
        ENNReal.ofReal C₃ * ∫⁻ δ in Icc (2 * Real.pi * s) (3 * Real.pi * s),
          ENNReal.ofReal (k s δ) := by
      calc ∫⁻ δ in Ioc 0 a, ENNReal.ofReal (k s δ)
          ≤ ∫⁻ _δ in Ioc 0 a, ENNReal.ofReal (Real.exp (-(3 / 2 * s)) * s ^ (β - 1) * C₂) :=
            lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun δ hδ =>
              ENNReal.ofReal_le_ofReal (htail δ hδ))
        _ = ENNReal.ofReal (Real.exp (-(3 / 2 * s)) * s ^ (β - 1) * C₂ * a) := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
              ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (C₃ * (Real.exp (-(5 / 4 * s)) * (Real.pi * s) ^ (β - 1) * m *
              (Real.pi * s))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hee : Real.exp (-(3 / 2 * s)) ≤ Real.exp (-(5 / 4 * s)) :=
              Real.exp_le_exp.2 (by linarith)
            have hps : (Real.pi * s) ^ (β - 1) = Real.pi ^ (β - 1) * s ^ (β - 1) :=
              Real.mul_rpow hpi.le hs0.le
            rw [hps, hC₃, ha]
            have hpb : 0 < Real.pi ^ (β - 1) := by positivity
            have hsb : 0 < s ^ (β - 1) := by positivity
            calc Real.exp (-(3 / 2 * s)) * s ^ (β - 1) * C₂ * (Real.pi * s / 2)
                ≤ Real.exp (-(5 / 4 * s)) * s ^ (β - 1) * C₂ * (Real.pi * s / 2) := by gcongr
              _ = _ := by field_simp
        _ = ENNReal.ofReal C₃ * ∫⁻ _δ in Icc (2 * Real.pi * s) (3 * Real.pi * s),
              ENNReal.ofReal (Real.exp (-(5 / 4 * s)) * (Real.pi * s) ^ (β - 1) * m) := by
            rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul hC₃0.le]
            congr 1; ring
        _ ≤ _ := by
            gcongr ENNReal.ofReal C₃ * ?_
            exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun δ hδ =>
              ENNReal.ofReal_le_ofReal (hwin δ hδ))
    have hwinI := hfarI (Icc (2 * Real.pi * s) (3 * Real.pi * s))
      (fun δ hδ => mem_Ioi.2 (lt_of_lt_of_le (by rw [ha]; nlinarith) hδ.1)) measurableSet_Icc
    have hfarI' := hfarI (Ioi a) subset_rfl measurableSet_Ioi
    calc J s ≤ (∫⁻ δ in Ioc 0 a, ENNReal.ofReal (k s δ)) +
          ∫⁻ δ in Ioi a, ENNReal.ofReal (k s δ) := by
          simp only [hJ]
          rw [← Ioc_union_Ioi_eq_Ioi ha0.le]
          exact lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal C₃ * (ENNReal.ofReal (Real.exp 3) * J (s + 1 / 2)) +
          ENNReal.ofReal (Real.exp 3) * J (s + 1 / 2) :=
          add_le_add (hT.trans (mul_le_mul' le_rfl hwinI)) hfarI'
      _ = _ := by
          rw [show Real.exp 3 * (1 + C₃) = C₃ * Real.exp 3 + Real.exp 3 by ring,
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul hC₃0.le]
          ring
  -- step 5: compare `|y| ≥ |w| - 1/2` with `|w|`
  set Q := Real.exp 3 * (1 + C₃) with hQ
  refine ⟨Q, by positivity, fun y w hw hwy => ?_⟩
  have hyn : ‖w‖ - 1 / 2 ≤ ‖y‖ := by
    have := norm_sub_norm_le w y; linarith
  have hy : y ≠ 0 := fun h0 => by rw [h0, norm_zero] at hyn; linarith
  have hw0 : w ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw; linarith
  have key : ENNReal.ofReal (besselKernel d α y) ≤
      ENNReal.ofReal (Q * besselKernel d α w) := by
    rw [hrep y hy, ENNReal.ofReal_mul (by positivity), hrep w hw0]
    have h1 := hJmono (‖w‖ - 1 / 2) ‖y‖ (by linarith) hyn
    have h2 := hratio (‖w‖ - 1 / 2) (by linarith)
    rw [sub_add_cancel] at h2
    calc ENNReal.ofReal c * J ‖y‖ ≤ ENNReal.ofReal c * (ENNReal.ofReal Q * J ‖w‖) :=
          mul_le_mul' le_rfl (h1.trans h2)
      _ = _ := by ring
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (besselKernel.nonneg hα w))).1 key

/-- **Subgoal** (Lemma B.1 proof, AM route, S3e, the bound `ψ_ε ⋆ g_α ≤ Q g_α` in the proof of
[AM71] Prop. 2.1, p. 880, for `Γ_ε = ε Γ` with `Γ ⊆ B(0,1)` of positive measure (in
particular a truncated right circular cone with vertex `0`):
`∫_{εΓ} g_α(w + h) dh ≤ Q |εΓ| g_α(w)` for `0 < ε ≤ 1/4`, `w ≠ 0`. Sketch: AM's three
ranges. `|w| ≤ 2ε`: `w + εΓ ⊆ B(0, 3ε)`, S3b and `g_α(3ε) ≤ g_α(w)` (S2a), with
`|εΓ| = ε^d |Γ|`. `2ε < |w| ≤ 1`: `|w + h| ≥ |w|/2`, S3c. `|w| > 1`: `|h| ≤ 1/2`, S3d
(AM only treat `|w| < r₀`; the decay range is our completion of their dominated convergence
step)). -/
theorem lintegral_smul_besselKernel_le {α : ℝ} (hα : 0 < α) {Γ : Set (Rd d)}
    (hΓm : MeasurableSet Γ) (hΓ : Γ ⊆ Metric.ball 0 1) (hΓ0 : volume Γ ≠ 0) :
    ∃ Q : ℝ≥0∞, Q ≠ ⊤ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∀ w : Rd d, w ≠ 0 →
      ∫⁻ h in (ε • ·) '' Γ, ENNReal.ofReal (besselKernel d α (w + h)) ≤
        Q * volume ((ε • ·) '' Γ) * ENNReal.ofReal (besselKernel d α w) := by
  obtain ⟨Q₀, hQ₀, hb⟩ := lintegral_ball_besselKernel_le (d := d) hα
  obtain ⟨Qc, hQc, hc⟩ := besselKernel_le_mul_of_norm_le_two_mul (d := d) hα
  obtain ⟨Qd, hQd, hdd⟩ := besselKernel_le_mul_of_one_le_norm (d := d) hα
  have hΓt : volume Γ ≠ ⊤ := (measure_mono hΓ |>.trans_lt measure_ball_lt_top).ne
  set QA : ℝ≥0∞ := Q₀ * ENNReal.ofReal (3 ^ d) * (volume Γ)⁻¹ with hQA
  have hQAt : QA ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hQ₀ ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.2 hΓ0)
  refine ⟨QA + ENNReal.ofReal Qc + ENNReal.ofReal Qd,
    ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hQAt, ENNReal.ofReal_ne_top⟩,
      ENNReal.ofReal_ne_top⟩, fun ε hε hε4 w hw => ?_⟩
  set S := (ε • ·) '' Γ with hS
  set F : Rd d → ℝ≥0∞ := fun y => ENNReal.ofReal (besselKernel d α y) with hF
  have hgm : Measurable F := (lowerSemicontinuous_besselKernel hα).measurable
  have hSm : MeasurableSet S := (MeasurableEquiv.smul₀ ε hε.ne').measurableSet_image.2 hΓm
  have hvol : volume S = ENNReal.ofReal (ε ^ d) * volume Γ := by
    show volume ((ε • ·) '' Γ) = _
    open scoped Pointwise in
    rw [Set.image_smul, Measure.addHaar_smul, finrank_euclideanSpace, Fintype.card_fin,
      abs_of_pos (pow_pos hε d)]
  have hball : ∀ h ∈ S, ‖h‖ < ε := by
    rintro _ ⟨k, hk, rfl⟩
    have hk1 : ‖k‖ < 1 := by simpa using hΓ hk
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    nlinarith [norm_nonneg k]
  -- a pointwise bound `g_α(w + h) ≤ c g_α(w)` on `S` gives the claim with `Q ≥ c`
  have hpt : ∀ c : ℝ≥0∞, (∀ h ∈ S, F (w + h) ≤ c * F w) →
      ∫⁻ h in S, F (w + h) ≤ c * volume S * F w := by
    intro c hc'
    calc ∫⁻ h in S, F (w + h) ≤ ∫⁻ _h in S, c * F w :=
          lintegral_mono_ae ((ae_restrict_mem hSm).mono fun h hh => hc' h hh)
      _ = c * volume S * F w := by rw [setLIntegral_const]; ring
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  rcases le_or_gt ‖w‖ (2 * ε) with hA | hB
  · -- range `|w| ≤ 2ε`: `w + S ⊆ B(0, 3ε)`, S3b at radius `3ε` and S2a
    set w' : Rd d := (3 * ε / ‖w‖) • w with hw'
    have hw'n : ‖w'‖ = 3 * ε := by
      rw [hw', norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp
    have hsub : ∫⁻ h in S, F (w + h) ≤ ∫⁻ y in Metric.ball 0 ‖w'‖, F y := by
      calc ∫⁻ h in S, F (w + h)
          ≤ ∫⁻ h in S, (Metric.ball (0 : Rd d) ‖w'‖).indicator F (w + h) := by
            refine lintegral_mono_ae ((ae_restrict_mem hSm).mono fun h hh => ?_)
            rw [indicator_of_mem]
            rw [Metric.mem_ball, dist_zero_right, hw'n]
            calc ‖w + h‖ ≤ ‖w‖ + ‖h‖ := norm_add_le _ _
              _ < 2 * ε + ε := by linarith [hball h hh]
              _ = 3 * ε := by ring
        _ ≤ ∫⁻ h, (Metric.ball (0 : Rd d) ‖w'‖).indicator F (w + h) :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ y, (Metric.ball (0 : Rd d) ‖w'‖).indicator F y :=
            lintegral_add_left_eq_self _ w
        _ = _ := lintegral_indicator Metric.isOpen_ball.measurableSet _
    have h3 : ‖w'‖ ≤ 1 := by rw [hw'n]; linarith
    have hmono : F w' ≤ F w := ENNReal.ofReal_le_ofReal
      (besselKernel_le_of_norm_le hα hw (by rw [hw'n]; linarith))
    calc ∫⁻ h in S, F (w + h) ≤ Q₀ * ENNReal.ofReal (‖w'‖ ^ d) * F w' :=
          hsub.trans (hb w' (by rw [hw'n]; positivity) h3)
      _ ≤ QA * volume S * F w := by
          rw [hvol, hQA, hw'n, mul_pow, ENNReal.ofReal_mul (by positivity)]
          calc Q₀ * (ENNReal.ofReal (3 ^ d) * ENNReal.ofReal (ε ^ d)) * F w'
              ≤ Q₀ * (ENNReal.ofReal (3 ^ d) * ENNReal.ofReal (ε ^ d)) * F w := by gcongr
            _ = Q₀ * ENNReal.ofReal (3 ^ d) * (volume Γ)⁻¹ *
                (ENNReal.ofReal (ε ^ d) * volume Γ) * F w := by
                rw [mul_assoc _ (volume Γ)⁻¹, ← mul_assoc (volume Γ)⁻¹, mul_comm (volume Γ)⁻¹,
                  mul_assoc _ (volume Γ)⁻¹, ENNReal.inv_mul_cancel hΓ0 hΓt, mul_one]
                ring
      _ ≤ _ := by gcongr; exact le_self_add.trans le_self_add
  rcases le_or_gt ‖w‖ 1 with hC | hD
  · -- range `2ε < |w| ≤ 1`: `|w + h| ≥ |w|/2`, S3c
    have hle : ENNReal.ofReal Qc ≤ QA + ENNReal.ofReal Qc + ENNReal.ofReal Qd :=
      le_add_self.trans le_self_add
    refine (hpt (ENNReal.ofReal Qc) fun h hh => ?_).trans (by gcongr)
    have hh' := hball h hh
    have hy : ‖w‖ ≤ 2 * ‖w + h‖ := by
      have := norm_sub_norm_le w (-h)
      rw [sub_neg_eq_add, norm_neg] at this
      linarith
    have hy0 : w + h ≠ 0 := fun h0 => by rw [h0, norm_zero] at hy; linarith
    rw [hF, ← ENNReal.ofReal_mul hQc.le]
    exact ENNReal.ofReal_le_ofReal (hc _ _ hy0 hw hC hy)
  · -- range `|w| > 1`: `|h| ≤ 1/2`, S3d
    refine (hpt (ENNReal.ofReal Qd) fun h hh => ?_).trans (by gcongr; exact le_add_self)
    have hh' := hball h hh
    rw [hF, ← ENNReal.ofReal_mul hQd.le]
    refine ENNReal.ofReal_le_ofReal (hdd _ _ hD.le ?_)
    rw [sub_add_cancel_left, norm_neg]; linarith

/-- **Subgoal** (Lemma B.1 proof, AM route, S3f, `ψ_ε ⋆ g_α(x) → g_α(x)` for `x ≠ 0` in the
proof of [AM71] Prop. 2.1, p. 880: for `Γ ⊆ B(0,1)` of positive measure and `w ≠ 0`,
`|εΓ|⁻¹ ∫_{εΓ} g_α(w + h) dh → g_α(w)` as `ε → 0⁺`. Sketch: continuity of `g_α` at `w`
(S3a): for `|h| < ε` small, `|g_α(w + h) - g_α(w)| < η`, so the average is within `η`). -/
theorem tendsto_lintegral_smul_besselKernel {α : ℝ} (hα : 0 < α) {Γ : Set (Rd d)}
    (hΓm : MeasurableSet Γ) (hΓ : Γ ⊆ Metric.ball 0 1) (hΓ0 : volume Γ ≠ 0) {w : Rd d}
    (hw : w ≠ 0) :
    Tendsto (fun ε : ℝ => (volume ((ε • ·) '' Γ))⁻¹ *
      ∫⁻ h in (ε • ·) '' Γ, ENNReal.ofReal (besselKernel d α (w + h))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (besselKernel d α w))) := by
  set a := ENNReal.ofReal (besselKernel d α w) with ha
  have hΓt : volume Γ ≠ ⊤ :=
    (measure_mono hΓ |>.trans_lt measure_ball_lt_top).ne
  -- step 1: `εΓ` is measurable with `0 < |εΓ| < ∞`, and `εΓ ⊆ B(0, ε)`
  have hSm : ∀ ε : ℝ, 0 < ε → MeasurableSet ((ε • ·) '' Γ) := fun ε hε =>
    (MeasurableEquiv.smul₀ ε hε.ne').measurableSet_image.2 hΓm
  have hvol : ∀ ε : ℝ, 0 < ε → volume ((ε • ·) '' Γ) = ENNReal.ofReal (ε ^ d) * volume Γ := by
    intro ε hε
    open scoped Pointwise in
    rw [Set.image_smul, Measure.addHaar_smul, finrank_euclideanSpace, Fintype.card_fin,
      abs_of_pos (pow_pos hε d)]
  have hV0 : ∀ ε : ℝ, 0 < ε → volume ((ε • ·) '' Γ) ≠ 0 := fun ε hε => by
    rw [hvol ε hε]
    exact mul_ne_zero (by simpa using pow_pos hε d) hΓ0
  have hVt : ∀ ε : ℝ, 0 < ε → volume ((ε • ·) '' Γ) ≠ ⊤ := fun ε hε => by
    rw [hvol ε hε]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΓt
  have hball : ∀ ε : ℝ, 0 < ε → ∀ h ∈ (ε • ·) '' Γ, ‖h‖ < ε := by
    rintro ε hε _ ⟨k, hk, rfl⟩
    have hk1 : ‖k‖ < 1 := by simpa using hΓ hk
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    nlinarith [norm_nonneg k]
  -- step 2: continuity of `g_α` at `w` (S3a) traps the averages
  have hc : ContinuousAt (fun y => ENNReal.ofReal (besselKernel d α y)) w :=
    ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_besselKernel hα hw)
  rw [ENNReal.tendsto_nhds ENNReal.ofReal_ne_top]
  intro η hη
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1
    (hc (ENNReal.Icc_mem_nhds ENNReal.ofReal_ne_top hη.ne'))
  filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε
  obtain ⟨hε0, hερ⟩ := hε
  have hin : ∀ h ∈ (ε • ·) '' Γ, ENNReal.ofReal (besselKernel d α (w + h)) ∈
      Icc (a - η) (a + η) := by
    intro h hh
    refine hρs ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (hball ε hε0 h hh).trans hερ
  set V := volume ((ε • ·) '' Γ)
  have hcancel : ∀ c : ℝ≥0∞, V⁻¹ * (c * V) = c := fun c => by
    rw [mul_comm c, ← mul_assoc, ENNReal.inv_mul_cancel (hV0 ε hε0) (hVt ε hε0), one_mul]
  constructor
  · calc a - η = V⁻¹ * ((a - η) * V) := (hcancel _).symm
      _ ≤ _ := by
        gcongr
        rw [← setLIntegral_const]
        exact lintegral_mono_ae ((ae_restrict_mem (hSm ε hε0)).mono fun h hh => (hin h hh).1)
  · calc _ ≤ V⁻¹ * ((a + η) * V) := by
          gcongr
          rw [← setLIntegral_const]
          exact lintegral_mono_ae ((ae_restrict_mem (hSm ε hε0)).mono fun h hh => (hin h hh).2)
      _ = a + η := hcancel _

/-- **Subgoal** (Lemma B.1 proof, AM route, S3, the cone lemma [AM71] Prop. 2.1, pp. 879–880:
if `g_α ⋆ f ≥ 1` a.e. on an open set `U` (`f ≥ 0`), then `g_α ⋆ f ≥ 1` everywhere on `U`.
Sketch (AM's proof): at `x₀ ∈ U` with `g_α ⋆ f(x₀) < ∞` take the truncated right circular
cone `Γ = {h : |h| < 1, |h| < 2⟪h, v⟫}` and `Γ_ε = εΓ`, so `x₀ + Γ_ε ⊆ U` for small `ε`;
with `ψ_ε = |Γ_ε|⁻¹ 1_{Γ_ε}`, `1 ≤ ψ_ε ⋆ (g_α ⋆ f)(x₀) = ∫ (ψ_ε ⋆ g_α)(x₀ - z) f(z) dz`
(Tonelli). `ψ_ε ⋆ g_α → g_α` off `0` (S3f) and `ψ_ε ⋆ g_α ≤ Q g_α` (S3e, from the
asymptotics S3b–S3d of `g_α` near `0` and at `∞`), so dominated convergence gives
`g_α ⋆ f(x₀) ≥ 1`). -/
theorem one_le_lintegral_besselKernel_of_ae {α : ℝ} (hα : 0 < α) {f : Rd d → ℝ≥0∞}
    (hf : Measurable f) {U : Set (Rd d)} (hU : IsOpen U)
    (h : ∀ᵐ x, x ∈ U → 1 ≤ ∫⁻ z, ENNReal.ofReal (besselKernel d α (x - z)) * f z) :
    ∀ x ∈ U, 1 ≤ ∫⁻ z, ENNReal.ofReal (besselKernel d α (x - z)) * f z := by
  intro x₀ hx₀
  set u : Rd d → ℝ≥0∞ := fun x => ∫⁻ z, ENNReal.ofReal (besselKernel d α (x - z)) * f z
    with hu
  show 1 ≤ u x₀
  have hgm : Measurable fun z : Rd d => ENNReal.ofReal (besselKernel d α z) :=
    (lowerSemicontinuous_besselKernel hα).measurable
  -- step 0: `d = 0`, a single point of positive measure
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · by_contra hlt
    have h0 : volume ({x₀} : Set (Rd 0)) = 0 :=
      measure_mono_null (fun y hy => by
        rw [mem_singleton_iff.1 hy]; exact fun hP => hlt (hP hx₀)) (ae_iff.1 h)
    have : ({x₀} : Set (Rd 0)) = univ := eq_univ_of_forall fun y => Subsingleton.elim y x₀
    rw [this] at h0
    exact (isOpen_univ.measure_pos volume univ_nonempty).ne' h0
  rcases eq_or_ne (u x₀) ⊤ with htop | hfin
  · rw [htop]; exact le_top
  -- step 1: the truncated right circular cone `Γ = {|h| < 1, |h| < 2⟪h, v⟫}`
  set v : Rd d := EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1 with hv
  have hv1 : ‖v‖ = 1 := by simp [hv]
  set Γ : Set (Rd d) := {h | ‖h‖ < 1 ∧ ‖h‖ < 2 * ⟪h, v⟫} with hΓ
  have hΓm : MeasurableSet Γ :=
    (measurableSet_lt measurable_norm measurable_const).inter
      (measurableSet_lt measurable_norm (measurable_const.mul
        (measurable_id.inner measurable_const)))
  have hΓb : Γ ⊆ Metric.ball 0 1 := fun h hh => by simpa using hh.1
  have hΓ0 : volume Γ ≠ 0 := by
    refine (lt_of_lt_of_le (Metric.measure_ball_pos volume ((2⁻¹ : ℝ) • v)
      (by norm_num : (0 : ℝ) < 8⁻¹)) (measure_mono fun h hh => ?_)).ne'
    rw [Metric.mem_ball, dist_eq_norm] at hh
    have hk := abs_real_inner_le_norm (h - (2⁻¹ : ℝ) • v) v
    rw [hv1, mul_one] at hk
    have hin : ⟪h, v⟫ = ⟪h - (2⁻¹ : ℝ) • v, v⟫ + 2⁻¹ := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv1]; ring
    have hn : ‖h‖ ≤ ‖h - (2⁻¹ : ℝ) • v‖ + 2⁻¹ := by
      calc ‖h‖ = ‖(h - (2⁻¹ : ℝ) • v) + (2⁻¹ : ℝ) • v‖ := by rw [sub_add_cancel]
        _ ≤ _ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, hv1]; norm_num
    refine ⟨by linarith, ?_⟩
    rw [hin]
    linarith [(abs_le.1 hk).1]
  -- step 2: the cone averages, `εΓ ⊆ U - x₀` for `ε < r`
  obtain ⟨Q, hQ, hdom⟩ := lintegral_smul_besselKernel_le hα hΓm hΓb hΓ0
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  set S : ℝ → Set (Rd d) := fun ε => (ε • ·) '' Γ with hS
  have hΓt : volume Γ ≠ ⊤ := (measure_mono hΓb |>.trans_lt measure_ball_lt_top).ne
  have hSm : ∀ ε : ℝ, 0 < ε → MeasurableSet (S ε) := fun ε hε =>
    (MeasurableEquiv.smul₀ ε hε.ne').measurableSet_image.2 hΓm
  have hvol : ∀ ε : ℝ, 0 < ε → volume (S ε) = ENNReal.ofReal (ε ^ d) * volume Γ := by
    intro ε hε
    show volume ((ε • ·) '' Γ) = _
    open scoped Pointwise in
    rw [Set.image_smul, Measure.addHaar_smul, finrank_euclideanSpace, Fintype.card_fin,
      abs_of_pos (pow_pos hε d)]
  have hV0 : ∀ ε : ℝ, 0 < ε → volume (S ε) ≠ 0 := fun ε hε => by
    rw [hvol ε hε]
    exact mul_ne_zero (by simpa using pow_pos hε d) hΓ0
  have hVt : ∀ ε : ℝ, 0 < ε → volume (S ε) ≠ ⊤ := fun ε hε => by
    rw [hvol ε hε]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΓt
  have hball : ∀ ε : ℝ, 0 < ε → ∀ h ∈ S ε, ‖h‖ < ε := by
    rintro ε hε _ ⟨k, hk, rfl⟩
    have hk1 : ‖k‖ < 1 := by simpa using hΓb hk
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    nlinarith [norm_nonneg k]
  set ε : ℕ → ℝ := fun n => min (1 / 4) (r / 2) / (n + 1) with hε
  have hm0 : 0 < min (1 / 4 : ℝ) (r / 2) := lt_min (by norm_num) (by linarith)
  have hε0 : ∀ n, 0 < ε n := fun n => div_pos hm0 (by positivity)
  have hεle : ∀ n, ε n ≤ min (1 / 4 : ℝ) (r / 2) := fun n =>
    div_le_self hm0.le (by have := n.cast_nonneg (α := ℝ); linarith)
  have hε4 : ∀ n, ε n ≤ 1 / 4 := fun n => (hεle n).trans (min_le_left _ _)
  have hεr : ∀ n, ε n < r := fun n => ((hεle n).trans (min_le_right _ _)).trans_lt
    (by linarith)
  have hεt : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hε0⟩
    simpa using tendsto_const_div_atTop_nhds_zero_nat (min (1 / 4 : ℝ) (r / 2)) |>.comp
      (tendsto_add_atTop_nat 1) |>.congr fun n => by simp [hε]
  set A : ℕ → Rd d → ℝ≥0∞ := fun n z => (volume (S (ε n)))⁻¹ *
    ∫⁻ h in S (ε n), ENNReal.ofReal (besselKernel d α (x₀ - z + h)) with hA
  -- step 3: `1 ≤ ψ_ε ⋆ u(x₀) = ∫ (ψ_ε ⋆ g_α)(x₀ - z) f(z) dz` (Tonelli)
  have hmeas2 : Measurable fun p : Rd d × Rd d =>
      ENNReal.ofReal (besselKernel d α (x₀ - p.1 + p.2)) :=
    hgm.comp ((measurable_const.sub measurable_fst).add measurable_snd)
  have hAm : ∀ n, Measurable fun z => A n z * f z := fun n =>
    (measurable_const.mul hmeas2.lintegral_prod_right').mul hf
  have hone : ∀ n, 1 ≤ ∫⁻ z, A n z * f z := by
    intro n
    set V := volume (S (ε n))
    have hae : ∀ᵐ h ∂(volume.restrict (S (ε n))), 1 ≤ u (x₀ + h) := by
      have h1 := (measurePreserving_add_left volume x₀).quasiMeasurePreserving.ae h
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem (hSm _ (hε0 n))] with h hh hS'
      refine hh (hrU ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact (hball _ (hε0 n) h hS').trans (hεr n)
    have hswap : ∫⁻ z, A n z * f z = V⁻¹ * ∫⁻ h in S (ε n), u (x₀ + h) := by
      have hG : ∀ z, Measurable fun h => ENNReal.ofReal (besselKernel d α (x₀ - z + h)) :=
        fun z => hgm.comp (measurable_const.add measurable_id)
      have hGf : Measurable fun z =>
          (∫⁻ h in S (ε n), ENNReal.ofReal (besselKernel d α (x₀ - z + h))) * f z :=
        (hmeas2.lintegral_prod_right' : Measurable fun z =>
          ∫⁻ h in S (ε n), ENNReal.ofReal (besselKernel d α (x₀ - z + h))).mul hf
      simp only [hA, hu, mul_assoc]
      rw [lintegral_const_mul _ hGf]
      congr 1
      have hmc : ∀ z, (∫⁻ h in S (ε n), ENNReal.ofReal (besselKernel d α (x₀ - z + h))) * f z =
          ∫⁻ h in S (ε n), ENNReal.ofReal (besselKernel d α (x₀ - z + h)) * f z :=
        fun z => (lintegral_mul_const _ (hG z)).symm
      simp_rw [hmc]
      rw [lintegral_lintegral_swap ((hmeas2.mul (hf.comp measurable_fst)).aemeasurable)]
      refine lintegral_congr fun h => lintegral_congr fun z => by rw [sub_add_eq_add_sub]
    rw [hswap]
    calc (1 : ℝ≥0∞) = V⁻¹ * (1 * V) := by
          rw [one_mul, ENNReal.inv_mul_cancel (hV0 _ (hε0 n)) (hVt _ (hε0 n))]
      _ ≤ _ := by
        gcongr
        rw [← setLIntegral_const]
        exact lintegral_mono_ae hae
  -- step 4: domination (S3e) and convergence (S3f) off `z = x₀`
  have : Nontrivial (Rd d) :=
    ⟨⟨v, 0, fun h0 => by rw [h0, norm_zero] at hv1; exact zero_ne_one hv1⟩⟩
  have hne : ∀ᵐ z : Rd d, z ≠ x₀ := by
    rw [ae_iff]; simp only [not_not, ofPred_eq_eq_singleton]; exact measure_singleton x₀
  have hAle : ∀ n z, z ≠ x₀ → A n z ≤ Q * ENNReal.ofReal (besselKernel d α (x₀ - z)) := by
    intro n z hz
    have := hdom (ε n) (hε0 n) (hε4 n) (x₀ - z) (sub_ne_zero.2 hz.symm)
    calc A n z ≤ (volume (S (ε n)))⁻¹ *
          (Q * volume (S (ε n)) * ENNReal.ofReal (besselKernel d α (x₀ - z))) := by
          simp only [hA]
          gcongr
      _ = _ := by
        rw [mul_comm Q, mul_assoc, ← mul_assoc _ (volume _),
          ENNReal.inv_mul_cancel (hV0 _ (hε0 n)) (hVt _ (hε0 n)), one_mul]
  have hfinQ : ∫⁻ z, Q * ENNReal.ofReal (besselKernel d α (x₀ - z)) * f z ≠ ⊤ := by
    simp_rw [mul_assoc]
    rw [lintegral_const_mul' _ _ hQ]
    exact ENNReal.mul_ne_top hQ hfin
  have hfz : ∀ᵐ z, ENNReal.ofReal (besselKernel d α (x₀ - z)) * f z < ⊤ :=
    ae_lt_top ((hgm.comp (measurable_const.sub measurable_id)).mul hf) hfin
  have hlim := tendsto_lintegral_of_dominated_convergence
    (f := fun z => ENNReal.ofReal (besselKernel d α (x₀ - z)) * f z)
    (fun z => Q * ENNReal.ofReal (besselKernel d α (x₀ - z)) * f z) hAm
    (fun n => hne.mono fun z hz => mul_le_mul_left (hAle n z hz) _) hfinQ
    (by
      filter_upwards [hne, hfz] with z hz hzf
      have hT := (tendsto_lintegral_smul_besselKernel hα hΓm hΓb hΓ0
        (sub_ne_zero.2 hz.symm)).comp hεt
      by_cases hft : f z = ⊤
      · have hg0 : ENNReal.ofReal (besselKernel d α (x₀ - z)) = 0 := by
          by_contra hg; rw [hft, ENNReal.mul_top hg] at hzf; exact lt_irrefl _ hzf
        have : ∀ n, A n z * f z = 0 := fun n => by
          have := hAle n z hz; rw [hg0, mul_zero] at this
          rw [le_zero_iff.1 this, zero_mul]
        simp only [this, hg0, zero_mul]; exact tendsto_const_nhds
      · exact ENNReal.Tendsto.mul_const hT (Or.inr hft))
  exact ge_of_tendsto' hlim hone

/-- **Subgoal** (Lemma B.1 proof, AM route, S4a, after Meyers 1970, proof of Thm. 13
(p. 272; AM Prop. 1.8): probability measures carried by a compact set `L` are sequentially
compact for weak convergence, and limits are carried by `L`. Sketch: tightness and Prokhorov
(Meyers: weak compactness of test measures in `𝓛_1⁺`); `L` closed and the portmanteau theorem
keep the limit on `L`). -/
theorem exists_tendsto_probabilityMeasure_of_isCompact {L : Set (Rd d)} (hL : IsCompact L)
    (ν : ℕ → ProbabilityMeasure (Rd d)) (hν : ∀ n, (ν n : Measure (Rd d)) Lᶜ = 0) :
    ∃ (μ : ProbabilityMeasure (Rd d)) (φ : ℕ → ℕ), (μ : Measure (Rd d)) Lᶜ = 0 ∧
      StrictMono φ ∧ Tendsto (fun n => ν (φ n)) atTop (𝓝 μ) := by
  -- step 1: the sequence is tight (every `ν n` lives on `L`), so Prokhorov applies
  have htight : IsTightMeasureSet
      {((ρ : ProbabilityMeasure (Rd d)) : Measure (Rd d)) | ρ ∈ range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨L, hL, ?_⟩
    rintro _ ⟨ρ, ⟨n, rfl⟩, rfl⟩
    rw [hν n]; exact zero_le
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  -- step 2: sequential compactness (the weak topology is metrizable, Lévy–Prokhorov)
  obtain ⟨μ, -, φ, hφ, hlim⟩ :=
    hcomp.tendsto_subseq fun n => subset_closure (mem_range_self n)
  -- step 3: the limit lives on `L`: `Lᶜ` is open, portmanteau
  refine ⟨μ, φ, ?_, hφ, hlim⟩
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hL.isClosed.isOpen_compl
  simpa [Function.comp_def, hν] using h

/-- **Subgoal** (Lemma B.1 proof, AM route, S4b, after Meyers 1970, Lemma 1 (p. 259: `k(ν, μ)` is
lower semicontinuous on `𝓜⁺ × 𝓜⁺`): the energy `‖g_β ⋆ μ‖_2²` is lower semicontinuous for
weak convergence. Sketch: `y ↦ g_β(z - y)` is lower semicontinuous and `≥ 0`, so
`g_β ⋆ μ(z) ≤ liminf g_β ⋆ ν_n(z)` for every `z` (portmanteau); then Fatou). -/
theorem energy_le_liminf {β : ℝ} (hβ : 0 < β) {ν : ℕ → ProbabilityMeasure (Rd d)}
    {μ : ProbabilityMeasure (Rd d)} (h : Tendsto ν atTop (𝓝 μ)) :
    ∫⁻ z, measurePotential d β μ z ^ 2 ≤
      liminf (fun n => ∫⁻ z, measurePotential d β (ν n) z ^ 2) atTop := by
  have hlsc := lowerSemicontinuous_besselKernel (d := d) hβ
  have hgm : Measurable fun z : Rd d => ENNReal.ofReal (besselKernel d β z) := hlsc.measurable
  have hpm : ∀ (ρ : Measure (Rd d)) [SFinite ρ], Measurable (measurePotential d β ρ) :=
    fun ρ _ => (hgm.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  -- step 1: portmanteau for the lower semicontinuous `y ↦ g_β(z - y)` (layer cake)
  have hpt : ∀ z, measurePotential d β μ z ≤
      liminf (fun n => measurePotential d β (ν n) z) atTop := by
    intro z
    have hnn : ∀ y, 0 ≤ besselKernel d β (z - y) := fun y => besselKernel.nonneg hβ _
    have hm : Measurable fun y => besselKernel d β (z - y) := by
      have : Measurable (besselKernel d β) := by
        have h1 : Measurable fun x => (ENNReal.ofReal (besselKernel d β x)).toReal :=
          hgm.ennreal_toReal
        simpa [ENNReal.toReal_ofReal (besselKernel.nonneg hβ _)] using h1
      exact this.comp (measurable_const.sub measurable_id)
    have hopen : ∀ t : ℝ, 0 < t → IsOpen {y | t < besselKernel d β (z - y)} := by
      intro t ht
      have := (hlsc.isOpen_preimage (ENNReal.ofReal t)).preimage
        (continuous_const.sub continuous_id : Continuous fun y : Rd d => z - y)
      convert this using 1
      ext y
      simp [ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
    simp only [measurePotential]
    rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hnn) hm.aemeasurable]
    simp_rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hnn) hm.aemeasurable]
    calc ∫⁻ t in Ioi 0, (μ : Measure (Rd d)) {a | t < besselKernel d β (z - a)}
        ≤ ∫⁻ t in Ioi 0, liminf (fun n => (ν n : Measure (Rd d))
            {a | t < besselKernel d β (z - a)}) atTop := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
          exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto h (hopen t ht)
      _ ≤ _ := lintegral_liminf_le fun n => Antitone.measurable fun s t hst =>
            measure_mono fun ω hω => lt_of_le_of_lt hst hω
  -- step 2: square and Fatou
  have hmono : Monotone fun x : ℝ≥0∞ => x ^ 2 := fun a b hab => pow_le_pow_left' hab 2
  calc ∫⁻ z, measurePotential d β μ z ^ 2
      ≤ ∫⁻ z, liminf (fun n => measurePotential d β (ν n) z ^ 2) atTop := by
        refine lintegral_mono fun z => ?_
        calc measurePotential d β μ z ^ 2
            ≤ liminf (fun n => measurePotential d β (ν n) z) atTop ^ 2 := hmono (hpt z)
          _ = _ := hmono.map_liminf_of_continuousAt (fun n => measurePotential d β (ν n) z)
              (ENNReal.continuous_pow 2).continuousAt
    _ ≤ _ := lintegral_liminf_le fun n => (hpm _).pow_const 2

/-- **Subgoal** (Lemma B.1 proof, AM route, S4c, our own argument (Meyers 1970 Thm. 15, p. 275,
characterizes compact sets of infinite capacity instead): a compact set of positive volume
carries a probability measure of finite energy. Sketch: normalized Lebesgue measure on `L`;
Young gives `‖g_β ⋆ μ‖_2 ≤ ‖g_β‖_1 |L|^{-1/2}`). -/
theorem exists_probabilityMeasure_energy_lt_top {β : ℝ} (hβ : 0 < β) {L : Set (Rd d)}
    (hL : IsCompact L) (hvol : 0 < volume L) :
    ∃ ν : Measure (Rd d), IsProbabilityMeasure ν ∧ ν Lᶜ = 0 ∧
      ∫⁻ z, measurePotential d β ν z ^ 2 < ⊤ := by
  have hgm : Measurable fun z : Rd d => ENNReal.ofReal (besselKernel d β z) :=
    (lowerSemicontinuous_besselKernel hβ).measurable
  set K := ∫⁻ z, ENNReal.ofReal (besselKernel d β z) with hK
  have hKfin : K < ⊤ := (besselKernel.integrable (d := d) hβ).lintegral_lt_top
  have hLfin : volume L ≠ ⊤ := hL.measure_lt_top.ne
  set c : ℝ≥0∞ := (volume L)⁻¹ with hc
  have hcfin : c < ⊤ := ENNReal.inv_lt_top.2 hvol
  -- step 1: normalized Lebesgue measure on `L`
  refine ⟨c • volume.restrict L, ⟨?_⟩, ?_, ?_⟩
  · simp only [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      smul_eq_mul, hc]
    exact ENNReal.inv_mul_cancel hvol.ne' hLfin
  · simp [Measure.restrict_apply' hL.measurableSet]
  -- step 2: the potential is bounded by `c K` and has integral `c |L| K`
  set u := measurePotential d β (c • volume.restrict L) with hu
  have hum : Measurable u :=
    (hgm.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  have hub : ∀ z, u z ≤ c * K := fun z => by
    simp only [hu, measurePotential, lintegral_smul_measure, smul_eq_mul]
    gcongr
    calc ∫⁻ y in L, ENNReal.ofReal (besselKernel d β (z - y))
        ≤ ∫⁻ y, ENNReal.ofReal (besselKernel d β (z - y)) := setLIntegral_le_lintegral _ _
      _ = K := lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (besselKernel d β y)) z
  have hint : ∫⁻ z, u z = c * (volume L * K) := by
    simp only [hu, measurePotential, lintegral_smul_measure, smul_eq_mul]
    have hm : Measurable fun z => ∫⁻ y in L, ENNReal.ofReal (besselKernel d β (z - y)) :=
      (hgm.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
    rw [lintegral_const_mul _ hm, lintegral_lintegral_swap
      (f := fun z y => ENNReal.ofReal (besselKernel d β (z - y)))
      ((hgm.comp (measurable_fst.sub measurable_snd)).aemeasurable)]
    congr 1
    calc ∫⁻ y in L, ∫⁻ z, ENNReal.ofReal (besselKernel d β (z - y))
        = ∫⁻ _ in L, K := lintegral_congr fun y =>
          lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (besselKernel d β z)) y
      _ = volume L * K := by rw [setLIntegral_const, mul_comm]
  -- step 3: `u² ≤ c K u`, so the energy is at most `c K · c |L| K < ∞`
  calc ∫⁻ z, u z ^ 2 ≤ ∫⁻ z, c * K * u z := lintegral_mono fun z => by
        rw [pow_two]; gcongr; exact hub z
    _ = c * K * (c * (volume L * K)) := by rw [lintegral_const_mul _ hum, hint]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hcfin hKfin)
        (ENNReal.mul_lt_top hcfin (ENNReal.mul_lt_top hL.measure_lt_top hKfin))

/-- **Subgoal** (Lemma B.1 proof, AM route, S4d, after Meyers 1970, the variational inequality of
Thm. 9 (p. 264) and the saddle point of Thm. 16(ii) (p. 276; AM Prop. 1.9), first variation:
if `μ` minimizes the energy `W = ‖g_β ⋆ μ‖_2² < ∞` among probability measures on `L`, then
`W ≤ ∫ g_β ⋆ (g_β ⋆ μ) dν` for every probability measure `ν` on `L` of finite energy. Sketch:
`t ↦ ‖g_β ⋆ ((1-t)μ + tν)‖_2²` is a quadratic with minimum at `t = 0`; its derivative there
is `2(∫ g_β ⋆ μ · g_β ⋆ ν - W)`, and by Tonelli and `g_β(-z) = g_β(z)` the cross term is
`∫ g_β ⋆ (g_β ⋆ μ) dν`). -/
theorem energy_le_lintegral_of_isMin {β : ℝ} (hβ : 0 < β) {L : Set (Rd d)}
    {μ : Measure (Rd d)} [IsProbabilityMeasure μ] (hμL : μ Lᶜ = 0)
    (hmin : ∀ ν : Measure (Rd d), IsProbabilityMeasure ν → ν Lᶜ = 0 →
      ∫⁻ z, measurePotential d β μ z ^ 2 ≤ ∫⁻ z, measurePotential d β ν z ^ 2)
    (hfin : ∫⁻ z, measurePotential d β μ z ^ 2 < ⊤)
    {ν : Measure (Rd d)} [IsProbabilityMeasure ν] (hνL : ν Lᶜ = 0)
    (hνfin : ∫⁻ z, measurePotential d β ν z ^ 2 < ⊤) :
    ∫⁻ z, measurePotential d β μ z ^ 2 ≤
      ∫⁻ x, (∫⁻ z, ENNReal.ofReal (besselKernel d β (x - z)) * measurePotential d β μ z) ∂ν := by
  have hgm : Measurable fun z : Rd d => ENNReal.ofReal (besselKernel d β z) :=
    (lowerSemicontinuous_besselKernel hβ).measurable
  have hpm : ∀ (ρ : Measure (Rd d)) [SFinite ρ], Measurable (measurePotential d β ρ) :=
    fun ρ _ => (hgm.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  have hsym : ∀ z : Rd d, besselKernel d β (-z) = besselKernel d β z := fun z => by
    simp only [besselKernel, norm_neg]
  set u := measurePotential d β μ with hu
  set v := measurePotential d β ν with hv
  have hum : Measurable u := hpm μ
  have hvm : Measurable v := hpm ν
  -- step 1: the cross term `∫ g_β ⋆ μ · g_β ⋆ ν` is `∫ g_β ⋆ (g_β ⋆ μ) dν` (Tonelli, symmetry)
  have hX : ∫⁻ z, u z * v z =
      ∫⁻ x, (∫⁻ z, ENNReal.ofReal (besselKernel d β (x - z)) * u z) ∂ν := by
    calc ∫⁻ z, u z * v z
        = ∫⁻ z, ∫⁻ x, ENNReal.ofReal (besselKernel d β (x - z)) * u z ∂ν := by
          refine lintegral_congr fun z => ?_
          have hm : Measurable fun y => ENNReal.ofReal (besselKernel d β (z - y)) :=
            hgm.comp (measurable_const.sub measurable_id)
          rw [hv, measurePotential, mul_comm (u z), ← lintegral_mul_const (u z) hm]
          refine lintegral_congr fun x => ?_
          rw [← neg_sub, hsym]
      _ = ∫⁻ x, (∫⁻ z, ENNReal.ofReal (besselKernel d β (x - z)) * u z) ∂ν :=
          lintegral_lintegral_swap ((hgm.comp (measurable_snd.sub measurable_fst)).mul
            (hum.comp measurable_fst)).aemeasurable
  rw [← hX]
  -- step 2: the cross term is finite, `u v ≤ u² + v²`
  have huv : ∀ z, u z * v z ≤ u z ^ 2 + v z ^ 2 := fun z => by
    rcases le_total (u z) (v z) with h | h
    · calc u z * v z ≤ v z * v z := by gcongr
        _ ≤ u z ^ 2 + v z ^ 2 := by rw [← pow_two]; exact le_add_self
    · calc u z * v z ≤ u z * u z := by gcongr
        _ ≤ u z ^ 2 + v z ^ 2 := by rw [← pow_two]; exact le_self_add
  have hXfin : ∫⁻ z, u z * v z < ⊤ := by
    refine (lintegral_mono huv).trans_lt ?_
    rw [lintegral_add_left (hum.pow_const 2)]
    exact ENNReal.add_lt_top.2 ⟨hfin, hνfin⟩
  -- step 3: energy of the mixture `(1 - t) μ + t ν`
  have hmix : ∀ t : ℝ≥0, t ≤ 1 →
      ∫⁻ z, u z ^ 2 ≤ ((1 - t : ℝ≥0) : ℝ≥0∞) ^ 2 * (∫⁻ z, u z ^ 2) +
        2 * ((1 - t : ℝ≥0) : ℝ≥0∞) * t * (∫⁻ z, u z * v z) + (t : ℝ≥0∞) ^ 2 * ∫⁻ z, v z ^ 2 := by
    intro t ht
    set a : ℝ≥0∞ := ((1 - t : ℝ≥0) : ℝ≥0∞)
    set ρ : Measure (Rd d) := a • μ + (t : ℝ≥0∞) • ν
    have hρ : IsProbabilityMeasure ρ := ⟨by
      simp only [ρ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, a]
      rw [← ENNReal.coe_add, tsub_add_cancel_of_le ht, ENNReal.coe_one]⟩
    have hρL : ρ Lᶜ = 0 := by simp [ρ, hμL, hνL]
    have hpot : ∀ z, measurePotential d β ρ z = a * u z + t * v z := fun z => by
      simp only [measurePotential, ρ, lintegral_add_measure, lintegral_smul_measure, hu, hv,
        smul_eq_mul]
    have h := hmin ρ hρ hρL
    simp only [hpot] at h
    refine h.trans (le_of_eq ?_)
    have he : ∀ z, (a * u z + t * v z) ^ 2 =
        a ^ 2 * u z ^ 2 + (2 * a * t * (u z * v z) + (t : ℝ≥0∞) ^ 2 * v z ^ 2) :=
      fun z => by ring
    simp only [he]
    rw [lintegral_add_left ((hum.pow_const 2).const_mul (a ^ 2)), lintegral_add_left
      (show Measurable fun z => 2 * a * t * (u z * v z) from
        (hum.mul hvm).const_mul _), lintegral_const_mul _ (hum.pow_const 2),
      lintegral_const_mul _ (show Measurable fun z => u z * v z from hum.mul hvm),
      lintegral_const_mul _ (show Measurable fun z => v z ^ 2 from hvm.pow_const 2), add_assoc]
  -- step 4: first variation, letting `t → 0`
  obtain ⟨w, hw⟩ : ∃ w : ℝ≥0, ∫⁻ z, u z ^ 2 = w := ⟨_, (ENNReal.coe_toNNReal hfin.ne).symm⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ≥0, ∫⁻ z, u z * v z = x := ⟨_, (ENNReal.coe_toNNReal hXfin.ne).symm⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ≥0, ∫⁻ z, v z ^ 2 = y := ⟨_, (ENNReal.coe_toNNReal hνfin.ne).symm⟩
  rw [hw, hx, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  have hreal : ∀ t : ℝ≥0, t ≤ 1 →
      (w : ℝ) ≤ (1 - (t : ℝ)) ^ 2 * w + 2 * (1 - (t : ℝ)) * t * x + (t : ℝ) ^ 2 * y := by
    intro t ht1
    have h := hmix t ht1
    rw [hw, hx, hy] at h
    have h' : (w : ℝ≥0∞) ≤ (((1 - t) ^ 2 * w + 2 * (1 - t) * t * x + t ^ 2 * y : ℝ≥0) : ℝ≥0∞) := by
      push_cast; exact h
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at h'
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat,
      NNReal.coe_sub ht1, NNReal.coe_one] at h'
    exact h'
  by_contra hlt
  push Not at hlt
  set t : ℝ := min 1 (((w : ℝ) - x) / (w + y + 1)) with htdef
  have hwx : 0 < (w : ℝ) - x := by linarith
  have hden : 0 < (w : ℝ) + y + 1 := by positivity
  have ht0 : 0 < t := lt_min one_pos (div_pos hwx hden)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htle : t * ((w : ℝ) + y + 1) ≤ (w : ℝ) - x :=
    (le_div_iff₀ hden).1 (min_le_right _ _)
  have h := hreal ⟨t, ht0.le⟩ (by exact_mod_cast ht1)
  change (w : ℝ) ≤ (1 - t) ^ 2 * w + 2 * (1 - t) * t * x + t ^ 2 * y at h
  have hx0 : (0 : ℝ) ≤ x := x.2
  have hy0 : (0 : ℝ) ≤ y := y.2
  have hw0 : (0 : ℝ) ≤ w := w.2
  have key : t * (2 * ((w : ℝ) - x)) ≤ t * (t * ((w : ℝ) + y)) := by nlinarith
  have key2 : 2 * ((w : ℝ) - x) ≤ t * ((w : ℝ) + y) := le_of_mul_le_mul_left key ht0
  nlinarith

/-- **Subgoal** (Lemma B.1 proof, AM route, S4e, after Meyers 1970, Thm. 16(ii) (p. 276: the
capacitary potential is `≥ 1` on `A` `C_{k,p}`-a.e., proved by testing against the capacitary
distribution of a compact subset); here a.e. for Lebesgue measure, which suffices with S3:
for an energy minimizer, `g_β ⋆ (g_β ⋆ μ) ≥ W` a.e. on `L`. Sketch: if
`E = {x ∈ L : g_β ⋆ (g_β ⋆ μ)(x) < W}` had positive volume, normalized Lebesgue measure on
`E` has finite energy (as in S4c) and contradicts S4d). -/
theorem le_lintegral_ae_of_isMin {β : ℝ} (hβ : 0 < β) {L : Set (Rd d)} (hL : IsCompact L)
    {μ : Measure (Rd d)} [IsProbabilityMeasure μ] (hμL : μ Lᶜ = 0)
    (hmin : ∀ ν : Measure (Rd d), IsProbabilityMeasure ν → ν Lᶜ = 0 →
      ∫⁻ z, measurePotential d β μ z ^ 2 ≤ ∫⁻ z, measurePotential d β ν z ^ 2)
    (hfin : ∫⁻ z, measurePotential d β μ z ^ 2 < ⊤) :
    ∀ᵐ x, x ∈ L → ∫⁻ z, measurePotential d β μ z ^ 2 ≤
      ∫⁻ z, ENNReal.ofReal (besselKernel d β (x - z)) * measurePotential d β μ z := by
  have hgm : Measurable fun z : Rd d => ENNReal.ofReal (besselKernel d β z) :=
    (lowerSemicontinuous_besselKernel hβ).measurable
  set u := measurePotential d β μ with hu
  set W := ∫⁻ z, u z ^ 2 with hW
  have hum : Measurable u := (hgm.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  set P : Rd d → ℝ≥0∞ := fun x => ∫⁻ z, ENNReal.ofReal (besselKernel d β (x - z)) * u z with hP
  have hPm : Measurable P :=
    ((hgm.comp (measurable_fst.sub measurable_snd)).mul
      (hum.comp measurable_snd)).lintegral_prod_right'
  -- step 1: the bad set `E = {x ∈ L : P x < W}`
  by_contra hne
  rw [ae_iff] at hne
  set E := {x | ¬(x ∈ L → W ≤ P x)} with hE
  have hEeq : E = L ∩ {x | P x < W} := by
    ext x; simp [hE, not_le]
  have hEm : MeasurableSet E :=
    hEeq ▸ hL.measurableSet.inter (measurableSet_lt hPm measurable_const)
  have hEL : E ⊆ L := hEeq ▸ inter_subset_left
  -- step 2: a compact `K ⊆ E` of positive volume (inner regularity)
  obtain ⟨K, hKE, hK, hKpos⟩ := hEm.exists_lt_isCompact_of_ne_top
    ((measure_mono hEL).trans_lt hL.measure_lt_top).ne (pos_iff_ne_zero.2 hne)
  -- step 3: a probability measure `ν` on `K` of finite energy (S4c), tested in S4d
  obtain ⟨ν, hνp, hνK, hνfin⟩ := exists_probabilityMeasure_energy_lt_top hβ hK hKpos
  have hνL : ν Lᶜ = 0 := measure_mono_null (compl_subset_compl.2 (hKE.trans hEL)) hνK
  have h1 := energy_le_lintegral_of_isMin hβ hμL hmin hfin hνL hνfin
  -- step 4: but `P < W` `ν`-a.e., so `∫ P dν < W`
  have hlt : ∀ᵐ x ∂ν, P x < W := by
    have : ∀ᵐ x ∂ν, x ∈ K := mem_ae_iff.2 hνK
    filter_upwards [this] with x hx
    have := hKE hx
    rw [hEeq] at this
    exact this.2
  have hWfin : W ≠ ⊤ := hfin.ne
  have h2 : ∫⁻ x, P x ∂ν < ∫⁻ _, W ∂ν := by
    refine lintegral_strict_mono (IsProbabilityMeasure.ne_zero ν) aemeasurable_const ?_ hlt
    refine ne_top_of_le_ne_top (b := ∫⁻ _, W ∂ν) ?_ (lintegral_mono_ae (hlt.mono fun x hx => hx.le))
    simp [hWfin]
  simp only [lintegral_const, measure_univ, mul_one] at h2
  exact absurd (h1.trans_lt h2) (lt_irrefl _)

/-- **Subgoal** (Lemma B.1 proof, AM route, S4f, the inequality of Meyers 1970, Corollary to
Thm. 16 (p. 278; AM Prop. 1.9(iii)): for an energy minimizer, `g_β ⋆ (g_β ⋆ μ) ≤ W` on
`supp μ`. Meyers obtains it by approximation through compact sets and Lemma 1; our own
argument is a direct variation: the potential `u` is lower semicontinuous, so `u(x₀) > W` at
`x₀ ∈ supp μ` gives `u > W + η` on a ball `B` with `μ(B) > 0`; since `∫ u dμ = W`,
`A = {u ≤ W}` has `μ(A) > 0`; moving mass `t μ|_B` to `t μ(B)/μ(A) μ|_A` lowers the energy at
first order by `2t(∫_B u dμ - μ(B)/μ(A) ∫_A u dμ) ≥ 2tημ(B) > 0`, contradicting
minimality). -/
theorem lintegral_le_of_mem_support_of_isMin {β : ℝ} (hβ : 0 < β) {L : Set (Rd d)}
    {μ : Measure (Rd d)} [IsProbabilityMeasure μ] (hμL : μ Lᶜ = 0)
    (hmin : ∀ ν : Measure (Rd d), IsProbabilityMeasure ν → ν Lᶜ = 0 →
      ∫⁻ z, measurePotential d β μ z ^ 2 ≤ ∫⁻ z, measurePotential d β ν z ^ 2)
    (hfin : ∫⁻ z, measurePotential d β μ z ^ 2 < ⊤) :
    ∀ x ∈ μ.support, ∫⁻ z, ENNReal.ofReal (besselKernel d β (x - z)) *
      measurePotential d β μ z ≤ ∫⁻ z, measurePotential d β μ z ^ 2 := by
  have hgm : Measurable fun z : Rd d => ENNReal.ofReal (besselKernel d β z) :=
    (lowerSemicontinuous_besselKernel hβ).measurable
  have hpm : ∀ (ρ : Measure (Rd d)) [SFinite ρ], Measurable (measurePotential d β ρ) :=
    fun ρ _ => (hgm.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  have hsym : ∀ z : Rd d, besselKernel d β (-z) = besselKernel d β z := fun z => by
    simp only [besselKernel, norm_neg]
  set u := measurePotential d β μ with hu
  have hum : Measurable u := hpm μ
  set W := ∫⁻ z, u z ^ 2 with hW
  set P : Rd d → ℝ≥0∞ := fun x => ∫⁻ z, ENNReal.ofReal (besselKernel d β (x - z)) * u z with hP
  have hPm : Measurable P := ((hgm.comp (measurable_fst.sub measurable_snd)).mul
      (hum.comp measurable_snd)).lintegral_prod_right'
  -- step 1: Tonelli and symmetry, `∫ u · (g_β ⋆ ρ) = ∫ P dρ`
  have hT : ∀ (ρ : Measure (Rd d)) [SFinite ρ],
      ∫⁻ z, u z * measurePotential d β ρ z = ∫⁻ x, P x ∂ρ := by
    intro ρ _
    calc ∫⁻ z, u z * measurePotential d β ρ z
        = ∫⁻ z, ∫⁻ x, ENNReal.ofReal (besselKernel d β (x - z)) * u z ∂ρ := by
          refine lintegral_congr fun z => ?_
          have hm : Measurable fun y => ENNReal.ofReal (besselKernel d β (z - y)) :=
            hgm.comp (measurable_const.sub measurable_id)
          rw [measurePotential, mul_comm (u z), ← lintegral_mul_const (u z) hm]
          refine lintegral_congr fun x => ?_
          rw [← neg_sub, hsym]
      _ = ∫⁻ x, P x ∂ρ :=
          lintegral_lintegral_swap (f := fun z x => ENNReal.ofReal (besselKernel d β (x - z)) * u z)
            ((hgm.comp (measurable_snd.sub measurable_fst)).mul
            (hum.comp measurable_fst)).aemeasurable
  have hWP : ∫⁻ x, P x ∂μ = W := by
    rw [← hT μ]; exact lintegral_congr fun z => (pow_two _).symm
  -- step 2: `P` is lower semicontinuous (`u < ∞` a.e., Definition 2.7 LSC)
  have hufin : ∀ᵐ z, u z ≠ ⊤ := by
    filter_upwards [ae_lt_top (hum.pow_const 2) hfin.ne] with z hz
    intro h; rw [h] at hz; simp at hz
  have hPeq : P = BesselSpace.nonnegPotential d β (fun z => (u z).toReal) := by
    funext x
    simp only [hP, BesselSpace.nonnegPotential, hβ.ne', ite_false]
    refine lintegral_congr_ae ?_
    filter_upwards [hufin] with z hz
    rw [ENNReal.ofReal_toReal hz]
  have hPlsc : LowerSemicontinuous P := hPeq ▸
    lowerSemicontinuous_nonnegPotential hβ hum.ennreal_toReal (fun z => ENNReal.toReal_nonneg)
  -- step 3: the sets `B = {P > W'}` (open, `μ B > 0`) and `A = {P ≤ W}` (`μ A > 0`)
  intro x0 hx0
  by_contra hlt
  rw [not_le] at hlt
  have hWfin : W ≠ ⊤ := hfin.ne
  obtain ⟨W', hW'1, hW'2⟩ := exists_between hlt
  have hW'fin : W' ≠ ⊤ := ne_top_of_lt hW'2
  set B := {x | W' < P x} with hB
  have hBo : IsOpen B := hPlsc.isOpen_preimage W'
  have hBm : MeasurableSet B := hBo.measurableSet
  have hBpos : 0 < μ B := (Measure.mem_support_iff_forall x0).1 hx0 B (hBo.mem_nhds hW'2)
  set A := {x | P x ≤ W} with hA
  have hAm : MeasurableSet A := measurableSet_le hPm measurable_const
  have hAB : A ⊆ Bᶜ := fun x hxA hxB => by
    have h1 : P x ≤ W := hxA
    have h2 : W' < P x := hxB
    exact lt_irrefl _ ((h1.trans_lt hW'1).trans h2)
  have hApos : 0 < μ A := by
    rw [pos_iff_ne_zero]; intro hA0
    have hgt : ∀ᵐ x ∂μ, W < P x := by
      filter_upwards [compl_mem_ae_iff.2 hA0] with x hx
      have hx' : ¬ P x ≤ W := hx
      exact not_le.1 hx'
    have := lintegral_strict_mono (μ := μ) (f := fun _ => W) (g := P)
      (IsProbabilityMeasure.ne_zero μ) hPm.aemeasurable (by simp [hWfin]) hgt
    simp only [lintegral_const, measure_univ, mul_one, hWP] at this
    exact lt_irrefl _ this
  -- step 4: the potentials of `μ|_B`, `μ|_{Bᶜ}`, `μ|_A`; `u = a + b`, `e ≤ b`
  have hBfin : μ B ≠ ⊤ := measure_ne_top μ B
  have hAfin : μ A ≠ ⊤ := measure_ne_top μ A
  set c : ℝ≥0∞ := μ B / μ A with hc
  have hcA : c * μ A = μ B := ENNReal.div_mul_cancel hApos.ne' hAfin
  have hcfin : c ≠ ⊤ := ENNReal.div_ne_top hBfin hApos.ne'
  set a := measurePotential d β (μ.restrict B) with ha
  set b := measurePotential d β (μ.restrict Bᶜ) with hb
  set e := measurePotential d β (μ.restrict A) with he
  have ham : Measurable a := hpm _
  have hbm : Measurable b := hpm _
  have hem : Measurable e := hpm _
  have hab : ∀ z, u z = a z + b z := fun z => by
    simp only [hu, ha, hb, measurePotential]
    rw [← lintegral_add_measure, Measure.restrict_add_restrict_compl hBm]
  have heb : ∀ z, e z ≤ b z := fun z => lintegral_mono_set hAB
  have hau : ∀ z, a z ≤ u z := fun z => by rw [hab]; exact le_self_add
  have hbu : ∀ z, b z ≤ u z := fun z => by rw [hab]; exact le_add_self
  have heu : ∀ z, e z ≤ u z := fun z => (heb z).trans (hbu z)
  -- step 5: the six cross energies, all finite
  have hfin2 : ∀ f g : Rd d → ℝ≥0∞, (∀ z, f z ≤ u z) → (∀ z, g z ≤ u z) →
      ∫⁻ z, f z * g z ≠ ⊤ := fun f g hf hg =>
    ne_top_of_le_ne_top hWfin (lintegral_mono fun z => by
      rw [pow_two]; exact mul_le_mul' (hf z) (hg z))
  obtain ⟨xaa, haa⟩ : ∃ x : ℝ≥0, ∫⁻ z, a z * a z = x :=
    ⟨_, (ENNReal.coe_toNNReal (hfin2 a a hau hau)).symm⟩
  obtain ⟨xbb, hbb⟩ : ∃ x : ℝ≥0, ∫⁻ z, b z * b z = x :=
    ⟨_, (ENNReal.coe_toNNReal (hfin2 b b hbu hbu)).symm⟩
  obtain ⟨xee, hee⟩ : ∃ x : ℝ≥0, ∫⁻ z, e z * e z = x :=
    ⟨_, (ENNReal.coe_toNNReal (hfin2 e e heu heu)).symm⟩
  obtain ⟨xab, habI⟩ : ∃ x : ℝ≥0, ∫⁻ z, a z * b z = x :=
    ⟨_, (ENNReal.coe_toNNReal (hfin2 a b hau hbu)).symm⟩
  obtain ⟨xae, haeI⟩ : ∃ x : ℝ≥0, ∫⁻ z, a z * e z = x :=
    ⟨_, (ENNReal.coe_toNNReal (hfin2 a e hau heu)).symm⟩
  obtain ⟨xbe, hbeI⟩ : ∃ x : ℝ≥0, ∫⁻ z, b z * e z = x :=
    ⟨_, (ENNReal.coe_toNNReal (hfin2 b e hbu heu)).symm⟩
  obtain ⟨w, hw⟩ : ∃ x : ℝ≥0, W = x := ⟨_, (ENNReal.coe_toNNReal hWfin).symm⟩
  obtain ⟨w', hw'⟩ : ∃ x : ℝ≥0, W' = x := ⟨_, (ENNReal.coe_toNNReal hW'fin).symm⟩
  obtain ⟨pb, hpb⟩ : ∃ x : ℝ≥0, μ B = x := ⟨_, (ENNReal.coe_toNNReal hBfin).symm⟩
  obtain ⟨pa, hpa⟩ : ∃ x : ℝ≥0, μ A = x := ⟨_, (ENNReal.coe_toNNReal hAfin).symm⟩
  obtain ⟨cc, hcc⟩ : ∃ x : ℝ≥0, c = x := ⟨_, (ENNReal.coe_toNNReal hcfin).symm⟩
  -- step 6: `W = ∫ (a + b)²`, `∫ u a = ∫_B P dμ ≥ W' μ(B)`, `∫ u e = ∫_A P dμ ≤ W μ(A)`
  have hWexp : W = (∫⁻ z, a z * a z) + (∫⁻ z, b z * b z) + 2 * (∫⁻ z, a z * b z) := by
    rw [hW]
    calc ∫⁻ z, u z ^ 2 = ∫⁻ z, (a z * a z + b z * b z + 2 * (a z * b z)) :=
          lintegral_congr fun z => by rw [hab]; ring
      _ = _ := by
          rw [lintegral_add_left ?_, lintegral_add_left ?_, lintegral_const_mul _ ?_]
          all_goals fun_prop
  have hBI : W' * μ B ≤ (∫⁻ z, a z * a z) + (∫⁻ z, a z * b z) := by
    rw [← lintegral_add_left (by fun_prop : Measurable fun z => a z * a z)]
    have h1 : ∫⁻ z, (a z * a z + a z * b z) = ∫⁻ x in B, P x ∂μ := by
      rw [← hT (μ.restrict B)]; exact lintegral_congr fun z => by rw [hab]; ring
    rw [h1, ← setLIntegral_const]
    exact setLIntegral_mono hPm fun x hx => (show W' < P x from hx).le
  have hAI : (∫⁻ z, a z * e z) + (∫⁻ z, b z * e z) ≤ W * μ A := by
    rw [← lintegral_add_left (by fun_prop : Measurable fun z => a z * e z)]
    have h1 : ∫⁻ z, (a z * e z + b z * e z) = ∫⁻ x in A, P x ∂μ := by
      rw [← hT (μ.restrict A)]; exact lintegral_congr fun z => by rw [hab]; ring
    rw [h1, ← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun x hx => (show P x ≤ W from hx)
  -- step 7: the competitor `ν_t = (1 - t) μ|_B + μ|_{Bᶜ} + t c μ|_A`
  have hmix : ∀ t : ℝ≥0, t ≤ 1 → W ≤ ((1 - t : ℝ≥0) : ℝ≥0∞) ^ 2 * (∫⁻ z, a z * a z) +
      (∫⁻ z, b z * b z) + ((t : ℝ≥0∞) * c) ^ 2 * (∫⁻ z, e z * e z) +
      2 * ((1 - t : ℝ≥0) : ℝ≥0∞) * (∫⁻ z, a z * b z) +
      2 * ((1 - t : ℝ≥0) : ℝ≥0∞) * ((t : ℝ≥0∞) * c) * (∫⁻ z, a z * e z) +
      2 * ((t : ℝ≥0∞) * c) * (∫⁻ z, b z * e z) := by
    intro t ht
    set k : ℝ≥0∞ := ((1 - t : ℝ≥0) : ℝ≥0∞)
    set m : ℝ≥0∞ := (t : ℝ≥0∞) * c
    set ν : Measure (Rd d) := k • μ.restrict B + μ.restrict Bᶜ + m • μ.restrict A
    have hν : IsProbabilityMeasure ν := ⟨by
      simp only [ν, Measure.add_apply, Measure.smul_apply, Measure.restrict_apply
        MeasurableSet.univ, univ_inter, smul_eq_mul, m, k]
      rw [mul_assoc, hcA, add_right_comm, ← add_mul, ← ENNReal.coe_add,
        tsub_add_cancel_of_le ht, ENNReal.coe_one, one_mul, measure_add_measure_compl hBm,
        measure_univ]⟩
    have hz : ∀ S, μ.restrict S Lᶜ = 0 := fun S =>
      le_antisymm ((Measure.restrict_apply_le S Lᶜ).trans_eq hμL) zero_le
    have hνL : ν Lᶜ = 0 := by simp [ν, hz]
    have hpot : ∀ z, measurePotential d β ν z = k * a z + b z + m * e z := fun z => by
      simp only [measurePotential, ν, lintegral_add_measure, lintegral_smul_measure,
        smul_eq_mul, ha, hb, he]
    have h := hmin ν hν hνL
    simp only [hpot] at h
    refine h.trans (le_of_eq ?_)
    have hexp : ∀ z, (k * a z + b z + m * e z) ^ 2 = k ^ 2 * (a z * a z) + b z * b z +
        m ^ 2 * (e z * e z) + 2 * k * (a z * b z) + 2 * k * m * (a z * e z) +
        2 * m * (b z * e z) := fun z => by ring
    simp only [hexp]
    rw [lintegral_add_left ?_, lintegral_add_left ?_, lintegral_add_left ?_,
      lintegral_add_left ?_, lintegral_add_left ?_, lintegral_const_mul _ ?_,
      lintegral_const_mul _ ?_, lintegral_const_mul _ ?_, lintegral_const_mul _ ?_,
      lintegral_const_mul _ ?_]
    all_goals fun_prop
  -- step 8: first variation in `t`: `0 ≤ E(t) - W ≤ -2t μ(B)(W' - W) + t² K`, impossible
  rw [hw] at hWexp hW'1 hAI
  rw [hw'] at hBI hW'1
  rw [haa, hbb, habI] at hWexp
  rw [haa, habI, hpb] at hBI
  rw [haeI, hbeI, hpa] at hAI
  rw [hcc, hpa, hpb] at hcA
  have hW1 : (w : ℝ) = xaa + xbb + 2 * xab := by
    have : w = xaa + xbb + 2 * xab := by exact_mod_cast hWexp
    exact_mod_cast congrArg (fun x : ℝ≥0 => (x : ℝ)) this
  have hB1 : (w' : ℝ) * pb ≤ xaa + xab := by
    have : w' * pb ≤ xaa + xab := by exact_mod_cast hBI
    exact_mod_cast this
  have hA1 : (xae : ℝ) + xbe ≤ w * pa := by
    have : xae + xbe ≤ w * pa := by exact_mod_cast hAI
    exact_mod_cast this
  have hc1 : (cc : ℝ) * pa = pb := by
    have : cc * pa = pb := by exact_mod_cast hcA
    exact_mod_cast congrArg (fun x : ℝ≥0 => (x : ℝ)) this
  have hww' : (w : ℝ) < w' := by
    have : w < w' := by exact_mod_cast hW'1
    exact_mod_cast this
  have hpb0 : (0 : ℝ) < pb := by
    rw [hpb] at hBpos
    exact_mod_cast hBpos
  have hreal : ∀ t : ℝ≥0, t ≤ 1 → (w : ℝ) ≤ (1 - (t : ℝ)) ^ 2 * xaa + xbb +
      ((t : ℝ) * cc) ^ 2 * xee + 2 * (1 - (t : ℝ)) * xab +
      2 * (1 - (t : ℝ)) * ((t : ℝ) * cc) * xae + 2 * ((t : ℝ) * cc) * xbe := by
    intro t ht1
    have h := hmix t ht1
    rw [hw, haa, hbb, hee, habI, haeI, hbeI, hcc] at h
    have h' : (w : ℝ≥0∞) ≤ (((1 - t) ^ 2 * xaa + xbb + (t * cc) ^ 2 * xee + 2 * (1 - t) * xab +
        2 * (1 - t) * (t * cc) * xae + 2 * (t * cc) * xbe : ℝ≥0) : ℝ≥0∞) := by
      push_cast; exact h
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at h'
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat,
      NNReal.coe_sub ht1, NNReal.coe_one] at h'
    exact h'
  set δ : ℝ := (pb : ℝ) * (w' - w) with hδ
  have hδ0 : 0 < δ := mul_pos hpb0 (by linarith)
  set K : ℝ := (xaa : ℝ) + (cc : ℝ) ^ 2 * xee with hK
  have hK0 : 0 ≤ K := by positivity
  set t : ℝ := min 1 (δ / (K + 1)) with htdef
  have ht0 : 0 < t := lt_min one_pos (div_pos hδ0 (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htK : t * (K + 1) ≤ δ := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  have h := hreal ⟨t, ht0.le⟩ (by exact_mod_cast ht1)
  change (w : ℝ) ≤ (1 - t) ^ 2 * xaa + xbb + (t * cc) ^ 2 * xee + 2 * (1 - t) * xab +
      2 * (1 - t) * (t * cc) * xae + 2 * (t * cc) * xbe at h
  have hx : ∀ x : ℝ≥0, (0 : ℝ) ≤ x := fun x => x.2
  have hcc0 := hx cc
  have hae0 := hx xae
  have hbe0 := hx xbe
  -- first-order coefficient
  have h1 : t * (xaa + xab) ≥ t * (w' * pb) := mul_le_mul_of_nonneg_left hB1 ht0.le
  have h2 : t * cc * (xae + xbe) ≤ t * cc * (w * pa) :=
    mul_le_mul_of_nonneg_left hA1 (mul_nonneg ht0.le hcc0)
  have h3 : 0 ≤ t ^ 2 * cc * xae := by positivity
  have hkey : 2 * t * δ ≤ t ^ 2 * K := by
    have e1 : t * cc * (w * pa) = t * w * pb := by rw [← hc1]; ring
    nlinarith
  have hkey2 : 2 * δ ≤ t * K := by
    have : t * (2 * δ) ≤ t * (t * K) := by nlinarith
    exact le_of_mul_le_mul_left this ht0
  nlinarith

/-- **Subgoal** (Lemma B.1 proof, AM route, S4, Gauss–Frostman after Meyers 1970: existence of the
`c_{k,p}`-capacitary distribution, Thm. 13 (p. 272; AM Prop. 1.8), and its properties,
Thm. 16 and Corollary (pp. 276–278; AM Prop. 1.9), at `p = 2`, `k = g_β`, with the measure
normalized to mass 1 (Meyers maximizes `‖ν‖_1` subject to `‖g_β ⋆ ν‖_2 ≤ 1`; we minimize
`‖g_β ⋆ μ‖_2²` over probability measures, the same problem after scaling): a compact `L` with
`|L| > 0` carries a probability measure `μ` of minimal energy `W = ‖g_β ⋆ μ‖_2² ∈ (0, ∞)` with
`g_β ⋆ (g_β ⋆ μ) ≥ W` a.e. on `L` and `≤ W` on `supp μ`. Sketch: a minimizing sequence (finite
infimum by S4c) has a weakly convergent subsequence (S4a); the limit minimizes by S4b; `W > 0`
as `g_β > 0`; then S4e and S4f). -/
theorem exists_equilibrium {β : ℝ} (hβ : 0 < β) {L : Set (Rd d)} (hL : IsCompact L)
    (hvol : 0 < volume L) :
    ∃ (μ : Measure (Rd d)) (W : ℝ≥0∞), IsProbabilityMeasure μ ∧ μ Lᶜ = 0 ∧ 0 < W ∧ W < ⊤ ∧
      ∫⁻ z, measurePotential d β μ z ^ 2 = W ∧
      (∀ᵐ x, x ∈ L →
        W ≤ ∫⁻ z, ENNReal.ofReal (besselKernel d β (x - z)) * measurePotential d β μ z) ∧
      ∀ x ∈ μ.support,
        ∫⁻ z, ENNReal.ofReal (besselKernel d β (x - z)) * measurePotential d β μ z ≤ W := by
  classical
  set S : Set ℝ≥0∞ := {e | ∃ ν : Measure (Rd d), IsProbabilityMeasure ν ∧ ν Lᶜ = 0 ∧
    ∫⁻ z, measurePotential d β ν z ^ 2 = e} with hS
  obtain ⟨ν0, hν0p, hν0L, hν0f⟩ := exists_probabilityMeasure_energy_lt_top hβ hL hvol
  have hSne : S.Nonempty := ⟨_, ν0, hν0p, hν0L, rfl⟩
  -- a minimizing sequence
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sInf hSne (OrderBot.bddBelow S)
  choose ν hνp hνL hνE using huS
  let νP : ℕ → ProbabilityMeasure (Rd d) := fun n => ⟨ν n, hνp n⟩
  obtain ⟨μ, φ, hμL, hφ, hlim⟩ :=
    exists_tendsto_probabilityMeasure_of_isCompact hL νP (fun n => hνL n)
  have hle := energy_le_liminf hβ hlim
  have hliminf : liminf (fun n => ∫⁻ z, measurePotential d β (νP (φ n)) z ^ 2) atTop =
      sInf S := by
    have : (fun n => ∫⁻ z, measurePotential d β (νP (φ n)) z ^ 2) = u ∘ φ :=
      funext fun n => hνE (φ n)
    rw [this]; exact (hu.comp hφ.tendsto_atTop).liminf_eq
  have hmS : sInf S ≤ ∫⁻ z, measurePotential d β μ z ^ 2 :=
    sInf_le (show _ ∈ S from ⟨μ, inferInstance, hμL, rfl⟩)
  have hEμ : ∫⁻ z, measurePotential d β μ z ^ 2 = sInf S :=
    le_antisymm (hle.trans hliminf.le) hmS
  have hmin : ∀ ν' : Measure (Rd d), IsProbabilityMeasure ν' → ν' Lᶜ = 0 →
      ∫⁻ z, measurePotential d β μ z ^ 2 ≤ ∫⁻ z, measurePotential d β ν' z ^ 2 :=
    fun ν' hp hL' => hEμ.le.trans (sInf_le (show _ ∈ S from ⟨ν', hp, hL', rfl⟩))
  have hfin : ∫⁻ z, measurePotential d β μ z ^ 2 < ⊤ :=
    hEμ.le.trans_lt ((sInf_le (show _ ∈ S from ⟨ν0, hν0p, hν0L, rfl⟩)).trans_lt hν0f)
  refine ⟨μ, _, inferInstance, hμL, ?_, hfin, rfl,
    le_lintegral_ae_of_isMin hβ hL hμL hmin hfin,
    lintegral_le_of_mem_support_of_isMin hβ hμL hmin hfin⟩
  -- `W > 0`: otherwise `g_β ⋆ μ = 0` a.e., but `∫ g_β ⋆ μ = μ(ℝ^d) ∫ g_β = 1`
  have hint : ∫ x, besselKernel d β x = 1 := by
    have h := besselKernel.fourier_eq (d := d) hβ 0
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, neg_zero, zero_mul,
      Complex.exp_zero, one_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Real.one_rpow, Complex.ofReal_one] at h
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  have hGm : Measurable fun z : Rd d => ENNReal.ofReal (besselKernel d β z) :=
    (lowerSemicontinuous_besselKernel (d := d) hβ).measurable
  have hmeas : Measurable (Function.uncurry fun (z y : Rd d) =>
      ENNReal.ofReal (besselKernel d β (z - y))) := hGm.comp (measurable_fst.sub measurable_snd)
  have hPm : Measurable (measurePotential d β (μ : Measure (Rd d))) :=
    hmeas.lintegral_prod_right'
  have hone : ∫⁻ z, measurePotential d β (μ : Measure (Rd d)) z = 1 := by
    unfold measurePotential
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    have : ∀ y : Rd d, ∫⁻ z, ENNReal.ofReal (besselKernel d β (z - y)) = 1 := fun y => by
      rw [lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (besselKernel d β z)) y,
        ← ofReal_integral_eq_lintegral_ofReal (besselKernel.integrable hβ)
          (Eventually.of_forall fun x => besselKernel.nonneg hβ x), hint, ENNReal.ofReal_one]
    simp only [this, lintegral_const, measure_univ, one_mul]
  rw [pos_iff_ne_zero]
  intro h0
  have hae := (lintegral_eq_zero_iff (hPm.pow_const 2)).1 h0
  have : ∫⁻ z, measurePotential d β (μ : Measure (Rd d)) z = 0 := by
    rw [lintegral_eq_zero_iff hPm]
    filter_upwards [hae] with z hz
    simpa using hz
  rw [hone] at this
  exact one_ne_zero this

/-- **Subgoal** (Lemma B.1 proof, AM route, S5b: a finite measure on `ℝ^d`, `d ≥ 1`, has
Lebesgue-null set of atoms. Sketch: the atoms are disjoint singletons of positive mass, so
at most countably many, and singletons are Lebesgue-null). -/
theorem ae_measure_singleton_eq_zero (hd : 0 < d) (ν : Measure (Rd d)) [IsFiniteMeasure ν] :
    ∀ᵐ y : Rd d, ν {y} = 0 := by
  have : Nontrivial (Rd d) :=
    ⟨⟨EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1, 0, by simp⟩⟩
  have hc : Set.Countable {y : Rd d | 0 < ν {y}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun y => measurableSet_singleton y)
      (fun y z hyz => disjoint_singleton.2 hyz)
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) (hc.measure_zero volume)
  exact pos_iff_ne_zero.2 hy

/-- **Subgoal** (Lemma B.1 proof, AM route, S5e: Lebesgue measure on the point `ℝ⁰` has total
mass `1`). -/
theorem volume_univ_dim_zero : volume (univ : Set (Rd 0)) = 1 := by
  have h := (PiLp.volume_preserving_ofLp (ι := Fin 0)).measure_preimage
    (s := (univ : Set (Fin 0 → ℝ))) MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at h
  rw [h, MeasureTheory.volume_pi, Measure.pi_univ]
  simp

/-- **Subgoal** (Lemma B.1 proof, AM route, S5c: on the point `ℝ⁰`, `g_α ≡ 1`, since
`∫ g_α = ĝ_α(0) = 1` and `|ℝ⁰| = 1` (S5e)). -/
theorem besselKernel_dim_zero {α : ℝ} (hα : 0 < α) (x : Rd 0) : besselKernel 0 α x = 1 := by
  have h := besselKernel.fourier_eq (d := 0) hα 0
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, neg_zero, zero_mul,
    Complex.exp_zero, one_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Real.one_rpow, Complex.ofReal_one] at h
  rw [integral_complex_ofReal] at h
  have hint : ∫ y : Rd 0, besselKernel 0 α y = 1 := by exact_mod_cast h
  have hc : (fun y : Rd 0 => besselKernel 0 α y) = fun _ => besselKernel 0 α x :=
    funext fun y => by rw [Subsingleton.elim y x]
  have hv : (volume : Measure (Rd 0)).real univ = 1 := by
    rw [Measure.real, volume_univ_dim_zero, ENNReal.toReal_one]
  rw [hc, integral_const, hv, one_smul] at hint
  exact hint

/-- **Subgoal** (Lemma B.1 proof, AM route, S5d: the empty set has `(α, 2)`-capacity `0`,
witnessed by `h = 0`). -/
theorem besselCapacity_empty_two (α : ℝ) : besselCapacity d α 2 ∅ = 0 := by
  refine le_antisymm (iInf_le_of_le 0 (iInf_le_of_le measurable_const (iInf_le_of_le le_rfl
    (iInf_le_of_le (fun x hx => absurd hx (notMem_empty x)) ?_)))) zero_le
  simp

/-- **Subgoal** (Lemma B.1 proof, AM route, S5a, Tonelli and S0: off the atoms of `ν`,
`g_2 ⋆ ν = g_1 ⋆ (g_1 ⋆ ν)`. Sketch: swap the integrals,
`∫ g_1(y - z) (g_1 ⋆ ν)(z) dz = ∫ (∫ g_1(y - z) g_1(z - x) dz) dν(x)`; the inner integral is
`g_2(y - x) = g_2(x - y)` for `x ≠ y` by S0 (translate `z = x + w`), and `{x = y}` is
`ν`-null; in dimension `0` the inner identity holds at every point (S5c, S5e)). -/
theorem lintegral_besselKernel_two_eq {ν : Measure (Rd d)} [IsFiniteMeasure ν] {y : Rd d}
    (hy : d = 0 ∨ ν {y} = 0) :
    ∫⁻ x, ENNReal.ofReal (besselKernel d 2 (x - y)) ∂ν =
      ∫⁻ z, ENNReal.ofReal (besselKernel d 1 (y - z)) * measurePotential d 1 ν z := by
  have hgm : Measurable fun z : Rd d => ENNReal.ofReal (besselKernel d 1 z) :=
    (lowerSemicontinuous_besselKernel one_pos).measurable
  have hmeas : Measurable (Function.uncurry fun (z x : Rd d) =>
      ENNReal.ofReal (besselKernel d 1 (y - z)) * ENNReal.ofReal (besselKernel d 1 (z - x))) :=
    (hgm.comp (measurable_const.sub measurable_fst)).mul
      (hgm.comp (measurable_fst.sub measurable_snd))
  have hinner : ∀ x, d = 0 ∨ x ≠ y → ∫⁻ z, ENNReal.ofReal (besselKernel d 1 (y - z)) *
      ENNReal.ofReal (besselKernel d 1 (z - x)) = ENNReal.ofReal (besselKernel d 2 (x - y)) := by
    intro x hx
    rw [← lintegral_add_right_eq_self (μ := volume)
      (fun z => ENNReal.ofReal (besselKernel d 1 (y - z)) *
        ENNReal.ofReal (besselKernel d 1 (z - x))) x]
    have e : ∀ w, y - (w + x) = (y - x) - w := fun w => by abel
    simp only [add_sub_cancel_right, e]
    have hs : besselKernel d 2 (x - y) = besselKernel d 2 (y - x) := by
      simp only [besselKernel, norm_sub_rev]
    rw [hs]
    rcases hx with rfl | hx
    · simp only [besselKernel_dim_zero one_pos, besselKernel_dim_zero two_pos,
        ENNReal.ofReal_one, mul_one, lintegral_const, volume_univ_dim_zero]
    · exact besselKernel_conv_eq_of_ne (sub_ne_zero.2 hx.symm)
  symm
  unfold measurePotential
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  rcases hy with hd | hy
  · exact lintegral_congr fun x => hinner x (Or.inl hd)
  · refine lintegral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hy] with x hx
    exact hinner x (Or.inr hx)

/-- **Subgoal** (Lemma B.1 proof, AM route, S5, the comparison on bounded open sets, after
[AM71] Cor. 2.2 (p. 885) at `p = 2`, `k = g_1`, and the proof of Thm. 2.1 (pp. 881–882):
`B_{1,2}(G) ≤ Q · B_{2,1}(cl G)`. Sketch: if `|cl G| = 0` then `G = ∅`. Otherwise let `μ, W`
be the equilibrium of `L = cl G` for `β = 1` (S4) and `ν = W⁻¹ μ`, `u = g_1 ⋆ (g_1 ⋆ ν)`.
Then `u ≥ 1` a.e. on `G`, hence everywhere on `G` (S3), so `h = g_1 ⋆ ν` tests `B_{1,2}(G)`
with `‖h‖_2² = W⁻¹`. And `u ≤ 1` on `supp ν`, so `u ≤ Q` everywhere (S2); by S0,
`g_2 ⋆ ν = u ≤ Q` a.e., and S1 gives `W⁻¹ = ν(ℝ^d) ≤ Q B_{2,1}(cl G)`). -/
theorem besselCapacity_one_two_le_two_one : ∃ Q : ℝ≥0, ∀ G : Set (Rd d), IsOpen G →
    Bornology.IsBounded G → besselCapacity d 1 2 G ≤ Q * besselCapacity d 2 1 (closure G) := by
  obtain ⟨Q, hQ⟩ := lintegral_potential_le_of_le_on_support (d := d)
  refine ⟨Q, fun G hG hb => ?_⟩
  have hLc : IsCompact (closure G) := hb.isCompact_closure
  -- `|cl G| = 0` forces `G = ∅`
  rcases eq_zero_or_pos (volume (closure G)) with h0 | hpos
  · have : G = ∅ := (hG.measure_eq_zero_iff volume).1 (measure_mono_null subset_closure h0)
    rw [this, besselCapacity_empty_two]
    exact zero_le
  -- the equilibrium `μ, W` of `cl G` (S4) and `ν = W⁻¹ μ`
  obtain ⟨μ, W, hμP, hμL, hW0, hWt, hE, hge, hle⟩ := exists_equilibrium one_pos hLc hpos
  have hWi : W⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hW0.ne'
  set c : ℝ≥0 := (W⁻¹).toNNReal with hc
  have hcW : (c : ℝ≥0∞) = W⁻¹ := ENNReal.coe_toNNReal hWi
  set ν : Measure (Rd d) := c • μ with hν
  have hPν : ∀ z, measurePotential d 1 ν z = W⁻¹ * measurePotential d 1 μ z := fun z => by
    simp only [measurePotential, hν, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, hcW]
  set u : Rd d → ℝ≥0∞ := fun x =>
    ∫⁻ z, ENNReal.ofReal (besselKernel d 1 (x - z)) * measurePotential d 1 μ z with hu
  have huν : ∀ x, ∫⁻ z, ENNReal.ofReal (besselKernel d 1 (x - z)) * measurePotential d 1 ν z =
      W⁻¹ * u x := fun x => by
    simp only [hPν, hu]
    rw [← lintegral_const_mul' _ _ hWi]
    congr 1 with z
    ring
  have hGm : Measurable fun z : Rd d => ENNReal.ofReal (besselKernel d 1 z) :=
    (lowerSemicontinuous_besselKernel one_pos).measurable
  have hPm : Measurable (measurePotential d 1 ν) :=
    (hGm.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  -- the energy of `ν` is `W⁻¹`, so `g_1 ⋆ ν < ∞` a.e.
  have hEν : ∫⁻ z, measurePotential d 1 ν z ^ 2 = W⁻¹ := by
    simp only [hPν, mul_pow]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hWi), hE, pow_two, mul_assoc,
      ENNReal.inv_mul_cancel hW0.ne' hWt.ne, mul_one]
  have hfin : ∀ᵐ z, measurePotential d 1 ν z < ⊤ := by
    have := ae_lt_top' (hPm.pow_const 2).aemeasurable (by rw [hEν]; exact hWi)
    filter_upwards [this] with z hz
    exact lt_top_iff_ne_top.2 fun h => by simp [h] at hz
  set h : Rd d → ℝ := fun z => (measurePotential d 1 ν z).toReal with hh
  have hofh : ∀ᵐ z, ENNReal.ofReal (h z) = measurePotential d 1 ν z :=
    hfin.mono fun z hz => ENNReal.ofReal_toReal hz.ne
  -- `g_1 ⋆ (g_1 ⋆ ν) ≥ 1` a.e. on `G`, hence everywhere on `G` (S3)
  have hone : ∀ x ∈ G,
      1 ≤ ∫⁻ z, ENNReal.ofReal (besselKernel d 1 (x - z)) * measurePotential d 1 ν z := by
    refine one_le_lintegral_besselKernel_of_ae one_pos hPm hG ?_
    filter_upwards [hge] with x hx hxG
    rw [huν, ← ENNReal.inv_mul_cancel hW0.ne' hWt.ne]
    gcongr
    exact hx (subset_closure hxG)
  -- so `h = g_1 ⋆ ν` tests `B_{1,2}(G)`, with `‖h‖_2² = W⁻¹`
  have hcap : besselCapacity d 1 2 G ≤ W⁻¹ := by
    refine iInf_le_of_le h (iInf_le_of_le hPm.ennreal_toReal (iInf_le_of_le
      (fun z => ENNReal.toReal_nonneg) (iInf_le_of_le ?_ ?_)))
    · intro x hx
      simp only [BesselSpace.nonnegPotential, one_ne_zero, ite_false]
      rw [lintegral_congr_ae (hofh.mono fun z hz => by rw [hz])]
      exact hone x hx
    · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
        ← ENNReal.rpow_mul]
      simp only [ENNReal.toReal_ofNat]
      rw [show (1 / 2 * 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one, ← hEν]
      refine (lintegral_congr_ae ?_).le
      filter_upwards [hofh] with z hz
      rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, hz, ENNReal.rpow_two]
      exact hPm.ennreal_toReal.aestronglyMeasurable
  -- `g_1 ⋆ (g_1 ⋆ ν) ≤ 1` on `supp ν`, so `≤ Q` everywhere (S2)
  have hup : ∀ y,
      ∫⁻ z, ENNReal.ofReal (besselKernel d 1 (y - z)) * measurePotential d 1 ν z ≤ Q := by
    intro y
    rw [huν]
    calc W⁻¹ * u y ≤ W⁻¹ * (Q * W) := by gcongr; exact hQ μ W hle y
      _ = Q := by rw [mul_left_comm, ENNReal.inv_mul_cancel hW0.ne' hWt.ne, mul_one]
  have hνL : ν (closure G)ᶜ = 0 := by simp [hν, hμL]
  have hνu : ν univ = W⁻¹ := by simp [hν, hcW]
  have hat : ∀ᵐ y : Rd d, d = 0 ∨ ν {y} = 0 := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · exact Eventually.of_forall fun _ => Or.inl hd
    · exact (ae_measure_singleton_eq_zero hd ν).mono fun _ h => Or.inr h
  -- S0 and S1: `g_2 ⋆ ν ≤ Q` a.e., so `W⁻¹ = ν(ℝ^d) ≤ Q B_{2,1}(cl G)`
  calc besselCapacity d 1 2 G ≤ W⁻¹ := hcap
    _ = ν univ := hνu.symm
    _ ≤ Q * besselCapacity d 2 1 (closure G) := by
        refine mass_le_mul_besselCapacity_two_one hνL ENNReal.coe_ne_top ?_
        filter_upwards [hat] with y hy
        rw [lintegral_besselKernel_two_eq hy]
        exact hup y

/-- **Subgoal** (Lemma B.1 proof, AM route, S6a, Meyers 1970 Thm. 2 (p. 260), the capacitary
Chebyshev bound at `k = g_1`, `p = 2`: `B_{1,2}{g_1 ⋆ h ≥ a} ≤ a^{-2} ‖h‖_2²` for measurable
`h ≥ 0` and `0 < a < ∞`. Sketch: `a⁻¹ h` is a test function for the superlevel set). -/
theorem besselCapacity_one_two_superlevel_le {h : Rd d → ℝ} (hm : Measurable h) (h0 : 0 ≤ h)
    {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) :
    besselCapacity d 1 2 {x | a ≤ BesselSpace.nonnegPotential d 1 h x} ≤
      a⁻¹ ^ (2 : ℝ) * eLpNorm h 2 volume ^ (2 : ℝ) := by
  set c := a.toReal with hcdef
  have hc : 0 < c := ENNReal.toReal_pos ha0 hat
  have hca : ENNReal.ofReal c⁻¹ = a⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hc, hcdef, ENNReal.ofReal_toReal hat]
  set g : Rd d → ℝ := fun y => c⁻¹ * h y with hg
  have hpot : ∀ x, BesselSpace.nonnegPotential d 1 g x =
      a⁻¹ * BesselSpace.nonnegPotential d 1 h x := by
    intro x
    simp only [BesselSpace.nonnegPotential, one_ne_zero, ↓reduceIte, hg]
    rw [← hca, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]; ring
  have hgn : eLpNorm g 2 volume = a⁻¹ * eLpNorm h 2 volume := by
    have : g = c⁻¹ • h := by funext y; simp [hg, smul_eq_mul]
    rw [this, eLpNorm_const_smul, ← hca, Real.enorm_eq_ofReal (inv_nonneg.2 hc.le)]
  refine iInf_le_of_le g (iInf_le_of_le (hm.const_mul _) (iInf_le_of_le
    (fun y => mul_nonneg (inv_nonneg.2 hc.le) (h0 y)) (iInf_le_of_le ?_ ?_)))
  · intro x hx
    rw [hpot, ← ENNReal.inv_mul_cancel ha0 hat]
    gcongr
    exact hx
  · rw [hgn, ENNReal.toReal_ofNat, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

/-- **Subgoal** (Lemma B.1 proof, AM route, S6b, the parallelogram law in `L^2` (behind the
uniqueness in Meyers 1970 Thm. 9, p. 264), in midpoint form:
`‖u - v‖_2² + 4 ‖(u + v)/2‖_2² = 2 ‖u‖_2² + 2 ‖v‖_2²`. Sketch: integrate the pointwise
identity `(a - b)² + 4((a + b)/2)² = 2a² + 2b²`). -/
theorem eLpNorm_sub_sq_add_four_mul_eLpNorm_midpoint_sq {u v : Rd d → ℝ} (hu : Measurable u)
    (hv : Measurable v) :
    eLpNorm (u - v) 2 volume ^ (2 : ℝ) +
        4 * eLpNorm (fun x => (u x + v x) / 2) 2 volume ^ (2 : ℝ) =
      2 * eLpNorm u 2 volume ^ (2 : ℝ) + 2 * eLpNorm v 2 volume ^ (2 : ℝ) := by
  have e : ∀ w : Rd d → ℝ, Measurable w →
      eLpNorm w 2 volume ^ (2 : ℝ) = ∫⁻ y, ENNReal.ofReal (w y ^ 2) := by
    intro w hw
    have := eLpNorm_rpow_eq (p := 2) (by norm_num) hw
    rw [ENNReal.toReal_ofNat] at this
    rw [this]
    refine lintegral_congr fun y => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  have hm : ∀ w : Rd d → ℝ, Measurable w → Measurable fun y => ENNReal.ofReal (w y ^ 2) :=
    fun w hw => (hw.pow_const 2).ennreal_ofReal
  rw [e _ (hu.sub hv), e (fun x => (u x + v x) / 2) ((hu.add hv).div_const 2), e _ hu, e _ hv,
    ← lintegral_const_mul _ (hm (fun x => (u x + v x) / 2) ((hu.add hv).div_const 2)),
    ← lintegral_const_mul _ (hm _ hu), ← lintegral_const_mul _ (hm _ hv),
    ← lintegral_add_left (hm _ (hu.sub hv)), ← lintegral_add_left ((hm _ hu).const_mul _)]
  refine lintegral_congr fun y => ?_
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [Pi.sub_apply]
  ring

/-- **Subgoal** (Lemma B.1 proof, AM route, S6c, the minimal-norm argument (Meyers 1970
Thm. 9, p. 264, and its second Corollary, p. 265, in Hilbert-space form): along increasing
sets `G_j` with `L = sup_j B_{1,2}(G_j) < ∞` there are test functions `h_j` for `G_j` with
`‖h_j‖_2² ≤ B_{1,2}(G_j) + 1/(j+1)` forming a Cauchy sequence in `L^2`. Sketch: for
`i, j ≥ N` the midpoint `(h_i + h_j)/2` tests `G_N`, so `4 B_{1,2}(G_N) ≤ 4‖(h_i+h_j)/2‖_2²`
and the parallelogram law (S6b) gives
`‖h_i - h_j‖_2² ≤ 4 (L - B_{1,2}(G_N)) + 4/(N+1) → 0`). -/
theorem exists_test_functions_cauchy {G : ℕ → Set (Rd d)} (hmono : Monotone G)
    (hL : ⨆ j, besselCapacity d 1 2 (G j) ≠ ⊤) :
    ∃ h : ℕ → Rd d → ℝ, (∀ j, Measurable (h j) ∧ 0 ≤ h j ∧
        (∀ x ∈ G j, 1 ≤ BesselSpace.nonnegPotential d 1 (h j) x) ∧
        eLpNorm (h j) 2 volume ^ (2 : ℝ) ≤
          besselCapacity d 1 2 (G j) + ((j : ℝ≥0∞) + 1)⁻¹) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ i j, N ≤ i → N ≤ j → eLpNorm (h i - h j) 2 volume < ε := by
  set c : ℕ → ℝ≥0∞ := fun j => besselCapacity d 1 2 (G j) with hcdef
  set L := ⨆ j, c j with hLdef
  have hcL : ∀ j, c j ≤ L := le_iSup c
  have hcfin : ∀ j, c j ≠ ⊤ := fun j => ne_top_of_le_ne_top hL (hcL j)
  have hmc : Monotone c := fun i j hij => mono (hmono hij)
  have hδ : ∀ j : ℕ, (0 : ℝ≥0∞) < ((j : ℝ≥0∞) + 1)⁻¹ := fun j =>
    ENNReal.inv_pos.2 (by simp)
  have hδa : Antitone fun j : ℕ => ((j : ℝ≥0∞) + 1)⁻¹ := fun i j hij =>
    ENNReal.inv_le_inv.2 (by gcongr)
  have hex : ∀ j, ∃ h : Rd d → ℝ, Measurable h ∧ 0 ≤ h ∧
      (∀ x ∈ G j, 1 ≤ BesselSpace.nonnegPotential d 1 h x) ∧
      eLpNorm h 2 volume ^ (2 : ℝ≥0∞).toReal < c j + ((j : ℝ≥0∞) + 1)⁻¹ := fun j =>
    exists_feasible_lt (ENNReal.lt_add_right (hcfin j) (hδ j).ne')
  choose h hm h0 hG hlt using hex
  have hle : ∀ j, eLpNorm (h j) 2 volume ^ (2 : ℝ) ≤ c j + ((j : ℝ≥0∞) + 1)⁻¹ := fun j => by
    have := (hlt j).le; rwa [ENNReal.toReal_ofNat] at this
  refine ⟨h, fun j => ⟨hm j, h0 j, hG j, hle j⟩, fun ε hε => ?_⟩
  -- reduce to a finite `ε`
  obtain ⟨e, he0, heε⟩ : ∃ e : ℝ≥0, 0 < e ∧ (e : ℝ≥0∞) ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toNNReal, ENNReal.toNNReal_pos hε.ne' hεt, (ENNReal.coe_toNNReal hεt).le⟩
  set η : ℝ≥0 := e ^ 2 / 16 with hηdef
  have hη0 : 0 < η := by positivity
  have h8η : (8 : ℝ≥0∞) * η < (e : ℝ≥0∞) ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two]
    have : (8 * η : ℝ≥0) < e ^ 2 := by
      rw [hηdef]
      have : (0 : ℝ) < (e : ℝ) := e.coe_pos.2 he0
      exact NNReal.coe_lt_coe.1 (by push_cast; nlinarith)
    exact_mod_cast this
  -- `N` with `L ≤ c N + η` and `1/(N+1) ≤ η`
  obtain ⟨N1, hN1⟩ : ∃ N1, L ≤ c N1 + η := by
    rcases eq_or_ne L 0 with hL0 | hL0
    · exact ⟨0, by rw [hL0]; exact zero_le⟩
    · obtain ⟨N1, hN1⟩ := lt_iSup_iff.1 (ENNReal.sub_lt_self hL hL0
        (ENNReal.coe_pos.2 hη0).ne')
      exact ⟨N1, tsub_le_iff_right.1 hN1.le⟩
  obtain ⟨N2, hN2⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_pos.2 hη0).ne'
  refine ⟨max N1 N2, fun i j hi hj => ?_⟩
  set N := max N1 N2 with hNdef
  have hLN : L ≤ c N + η := hN1.trans (by gcongr; exact hmc (le_max_left _ _))
  have hδN : ((N : ℝ≥0∞) + 1)⁻¹ ≤ η := by
    refine le_trans ?_ hN2.le
    exact ENNReal.inv_le_inv.2 ((Nat.cast_le.2 (le_max_right N1 N2)).trans le_self_add)
  -- the midpoint tests `G N`
  set m : Rd d → ℝ := fun x => (h i x + h j x) / 2 with hmdef
  have hmm : Measurable m := ((hm i).add (hm j)).div_const 2
  have hm0 : 0 ≤ m := fun x => div_nonneg (add_nonneg (h0 i x) (h0 j x)) zero_le_two
  have hmG : ∀ x ∈ G N, 1 ≤ BesselSpace.nonnegPotential d 1 m x := by
    intro x hx
    have h1 := hG i x (hmono hi hx)
    have h2 := hG j x (hmono hj hx)
    simp only [BesselSpace.nonnegPotential, one_ne_zero, ↓reduceIte] at h1 h2 ⊢
    have e2 : ∀ y, ENNReal.ofReal (besselKernel d 1 (x - y)) * ENNReal.ofReal (m y) =
        2⁻¹ * (ENNReal.ofReal (besselKernel d 1 (x - y)) * ENNReal.ofReal (h i y) +
          ENNReal.ofReal (besselKernel d 1 (x - y)) * ENNReal.ofReal (h j y)) := by
      intro y
      simp only [hmdef]
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (add_nonneg (h0 i y) (h0 j y)),
        ENNReal.ofReal_add (h0 i y) (h0 j y), ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
      ring
    simp_rw [e2]
    rw [lintegral_const_mul' _ _ (by norm_num)]
    calc (1 : ℝ≥0∞) = 2⁻¹ * (1 + 1) := by
          rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
      _ ≤ _ := by gcongr; exact (add_le_add h1 h2).trans (le_lintegral_add _ _)
  have hcN : c N ≤ eLpNorm m 2 volume ^ (2 : ℝ) := by
    have : besselCapacity d 1 2 (G N) ≤ eLpNorm m 2 volume ^ (2 : ℝ≥0∞).toReal :=
      iInf_le_of_le m (iInf_le_of_le hmm (iInf_le_of_le hm0 (iInf_le_of_le hmG le_rfl)))
    rwa [ENNReal.toReal_ofNat] at this
  -- parallelogram
  have hpar := eLpNorm_sub_sq_add_four_mul_eLpNorm_midpoint_sq (hm i) (hm j)
  have hiL : eLpNorm (h i) 2 volume ^ (2 : ℝ) ≤ L + η :=
    (hle i).trans (add_le_add (hcL i) ((hδa hi).trans hδN))
  have hjL : eLpNorm (h j) 2 volume ^ (2 : ℝ) ≤ L + η :=
    (hle j).trans (add_le_add (hcL j) ((hδa hj).trans hδN))
  have hA : eLpNorm (h i - h j) 2 volume ^ (2 : ℝ) + 4 * c N ≤ 8 * η + 4 * c N := by
    calc eLpNorm (h i - h j) 2 volume ^ (2 : ℝ) + 4 * c N
        ≤ eLpNorm (h i - h j) 2 volume ^ (2 : ℝ) + 4 * eLpNorm m 2 volume ^ (2 : ℝ) := by
          gcongr
      _ = 2 * eLpNorm (h i) 2 volume ^ (2 : ℝ) + 2 * eLpNorm (h j) 2 volume ^ (2 : ℝ) := hpar
      _ ≤ 2 * (L + η) + 2 * (L + η) := by gcongr
      _ ≤ 2 * (c N + η + η) + 2 * (c N + η + η) := by gcongr
      _ = 8 * η + 4 * c N := by ring
  have hA' : eLpNorm (h i - h j) 2 volume ^ (2 : ℝ) < (e : ℝ≥0∞) ^ (2 : ℝ) :=
    ((ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (by norm_num) (hcfin N))).1 hA).trans_lt
      h8η
  exact ((ENNReal.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 hA').trans_le heε

/-- **Subgoal** (Lemma B.1 proof, AM route, S6d, completeness of `L^2` (Meyers 1970 Thm. 4,
p. 261, uses a fast subsequence): a Cauchy sequence of measurable `h_j ≥ 0` in `L^2` has a
subsequence converging at rate `‖h_{φ k} - f‖_2 ≤ 4^{-k}` to a measurable `f ≥ 0`. Sketch:
pick `φ` strictly increasing with `‖h_i - h_j‖_2 < 4^{-k}` for `i, j ≥ φ k`; Riesz–Fischer
(`cauchy_complete_eLpNorm`) gives a limit, the triangle inequality the rate, and replacing the
limit by its measurable positive part only decreases `|h_{φ k} - f|` as `h_{φ k} ≥ 0`). -/
theorem exists_fast_limit {h : ℕ → Rd d → ℝ} (hm : ∀ j, Measurable (h j)) (h0 : ∀ j, 0 ≤ h j)
    (hmem : ∀ j, MemLp (h j) 2 volume)
    (hcau : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ i j, N ≤ i → N ≤ j →
      eLpNorm (h i - h j) 2 volume < ε) :
    ∃ (f : Rd d → ℝ) (φ : ℕ → ℕ), Measurable f ∧ 0 ≤ f ∧ StrictMono φ ∧
      ∀ k, eLpNorm (h (φ k) - f) 2 volume ≤ 4⁻¹ ^ k := by
  have hq : ∀ k : ℕ, (0 : ℝ≥0∞) < 4⁻¹ ^ k := fun k =>
    ENNReal.pow_pos (ENNReal.inv_pos.2 (by norm_num)) k
  choose N hN using fun k : ℕ => hcau _ (hq (k + 1))
  set φ : ℕ → ℕ := fun k => k + ∑ m ∈ Finset.range (k + 1), N m with hφdef
  have hφ : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    simp only [hφdef, Finset.sum_range_succ _ (k + 1)]
    omega
  have hNφ : ∀ K n, K ≤ n → N K ≤ φ n := fun K n hKn =>
    (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le le_rfl))).trans
      ((Nat.le_add_left _ K).trans (hφ.monotone hKn))
  have hsum : ∑' k, (4⁻¹ : ℝ≥0∞) ^ k ≠ ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt (by norm_num)).ne'
  have hle1 : ∀ k : ℕ, (4⁻¹ : ℝ≥0∞) ^ (k + 1) ≤ 4⁻¹ ^ k := fun k =>
    pow_le_pow_of_le_one (by norm_num) (ENNReal.inv_le_one.2 (by norm_num)) (Nat.le_succ k)
  obtain ⟨g, hg, hlim⟩ := Lp.cauchy_complete_eLpNorm (p := 2) (by norm_num)
    (f := fun n => h (φ n)) (fun n => hmem _) hsum fun K n m hn hm' =>
      (hN K _ _ (hNφ K n hn) (hNφ K m hm')).trans_le (hle1 K)
  have hrate : ∀ k, eLpNorm (h (φ k) - g) 2 volume ≤ 4⁻¹ ^ (k + 1) := by
    intro k
    have ht : Tendsto (fun m => (4⁻¹ : ℝ≥0∞) ^ (k + 1) + eLpNorm (h (φ m) - g) 2 volume) atTop
        (𝓝 (4⁻¹ ^ (k + 1))) := by
      simpa using tendsto_const_nhds.add hlim
    refine ge_of_tendsto ht (eventually_atTop.2 ⟨k, fun m hmk => ?_⟩)
    calc eLpNorm (h (φ k) - g) 2 volume
        = eLpNorm ((h (φ k) - h (φ m)) + (h (φ m) - g)) 2 volume := by
          rw [sub_add_sub_cancel]
      _ ≤ eLpNorm (h (φ k) - h (φ m)) 2 volume + eLpNorm (h (φ m) - g) 2 volume :=
          eLpNorm_add_le (by norm_num)
      _ ≤ _ := by
          gcongr
          exact (hN k _ _ (hNφ k k le_rfl) (hNφ k m hmk)).le
  set g' := hg.aestronglyMeasurable.mk g with hg'def
  have hg' : g =ᵐ[volume] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hg'm : Measurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  refine ⟨fun x => max (g' x) 0, φ, hg'm.max measurable_const, fun x => le_max_right _ _, hφ,
    fun k => ?_⟩
  calc eLpNorm (h (φ k) - fun x => max (g' x) 0) 2 volume
      ≤ eLpNorm (h (φ k) - g') 2 volume := by
        refine eLpNorm_mono ((hm _).sub (hg'm.max measurable_const)).aestronglyMeasurable
          fun x => ?_
        simp only [Pi.sub_apply, Real.norm_eq_abs]
        have ha := h0 (φ k) x
        rcases le_total 0 (g' x) with hb | hb
        · rw [max_eq_left hb]
        · rw [max_eq_right hb, sub_zero, abs_of_nonneg ha]
          exact (le_abs_self _).trans' (by linarith)
    _ = eLpNorm (h (φ k) - g) 2 volume := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [hg'] with x hx
        simp [hx]
    _ ≤ 4⁻¹ ^ k := (hrate k).trans (hle1 k)

/-- **Subgoal** (Lemma B.1 proof, AM route, S6e, the exceptional set (Meyers 1970 Thm. 4,
p. 261: strong convergence gives convergence of potentials off sets of small capacity): if
`‖u_k‖_2 ≤ 4^{-k}` then `E_K = ⋃_{k ≥ K} {g_1 ⋆ |u_k| ≥ 2^{-k}}` has
`B_{1,2}(E_K) ≤ ∑_{k ≥ K} 4^{-k}`. Sketch: S6a on each set (`4^k · 16^{-k} = 4^{-k}`) and
countable subadditivity). -/
theorem besselCapacity_exceptional_le {u : ℕ → Rd d → ℝ} (hm : ∀ k, Measurable (u k))
    (hu : ∀ k, eLpNorm (u k) 2 volume ≤ 4⁻¹ ^ k) (K : ℕ) :
    besselCapacity d 1 2 (⋃ k ≥ K, {x | 2⁻¹ ^ k ≤
        BesselSpace.nonnegPotential d 1 (fun y => |u k y|) x}) ≤ ∑' k, 4⁻¹ ^ (k + K) := by
  set E : ℕ → Set (Rd d) := fun k => {x | 2⁻¹ ^ k ≤
    BesselSpace.nonnegPotential d 1 (fun y => |u k y|) x} with hEdef
  have hE : ∀ k, besselCapacity d 1 2 (E k) ≤ 4⁻¹ ^ k := by
    intro k
    have hc := besselCapacity_one_two_superlevel_le (d := d) (h := fun y => |u k y|)
      (hm k).abs (fun y => abs_nonneg _) (a := 2⁻¹ ^ k) (by simp) (by simp)
    have hn : eLpNorm (fun y => |u k y|) 2 volume = eLpNorm (u k) 2 volume := by
      have : (fun y => |u k y|) = fun y => ‖u k y‖ := by funext y; simp [Real.norm_eq_abs]
      rw [this, eLpNorm_norm]
      exact (hm k).aestronglyMeasurable
    refine hc.trans ?_
    rw [hn]
    calc ((2 : ℝ≥0∞)⁻¹ ^ k)⁻¹ ^ (2 : ℝ) * eLpNorm (u k) 2 volume ^ (2 : ℝ)
        ≤ ((2 : ℝ≥0∞)⁻¹ ^ k)⁻¹ ^ (2 : ℝ) * ((4 : ℝ≥0∞)⁻¹ ^ k) ^ (2 : ℝ) := by
          gcongr; exact hu k
      _ = (2 ^ k) ^ 2 * ((4 : ℝ≥0∞)⁻¹ ^ k) ^ 2 := by
          rw [ENNReal.rpow_two, ENNReal.rpow_two,
            show ((2 : ℝ≥0∞)⁻¹ ^ k)⁻¹ = 2 ^ k by rw [ENNReal.inv_pow, inv_inv]]
      _ = 4 ^ k * 4⁻¹ ^ k * 4⁻¹ ^ k := by
          rw [← pow_mul, mul_comm k 2, pow_mul, sq ((4 : ℝ≥0∞)⁻¹ ^ k)]
          norm_num
          ring
      _ = 4⁻¹ ^ k := by
          rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
  have hU : (⋃ k ≥ K, E k) = ⋃ i, E (i + K) := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, hk, hx⟩
      exact ⟨k - K, by rwa [Nat.sub_add_cancel hk]⟩
    · rintro ⟨i, hx⟩
      exact ⟨i + K, Nat.le_add_left K i, hx⟩
  rw [show (⋃ k ≥ K, {x | 2⁻¹ ^ k ≤
      BesselSpace.nonnegPotential d 1 (fun y => |u k y|) x}) = ⋃ k ≥ K, E k from rfl, hU]
  exact (iUnion_le _ _ _).trans (ENNReal.tsum_le_tsum fun i => hE (i + K))

/-- **Subgoal** (Lemma B.1 proof, AM route, S6f, the limit tests the union off the exceptional
set (Meyers 1970 Thm. 6, p. 262, via Thm. 5): if `h_k` tests `G_{φ k}` and `f ≥ 0`, then
`g_1 ⋆ f ≥ 1` at every `x ∈ ⋃_j G_j` outside `⋃_{k ≥ K} {g_1 ⋆ |h_k - f| ≥ 2^{-k}}`.
Sketch: `x ∈ G_{φ k}` for all large `k`, and
`1 ≤ g_1 ⋆ h_k(x) ≤ g_1 ⋆ f(x) + g_1 ⋆ |h_k - f|(x) < g_1 ⋆ f(x) + 2^{-k}`). -/
theorem one_le_potential_of_not_mem_exceptional {G : ℕ → Set (Rd d)} (hmono : Monotone G)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {h : ℕ → Rd d → ℝ} (_hm : ∀ k, Measurable (h k))
    (hG : ∀ k, ∀ x ∈ G (φ k), 1 ≤ BesselSpace.nonnegPotential d 1 (h k) x)
    {f : Rd d → ℝ} (hf : Measurable f) (K : ℕ) {x : Rd d} (hx : x ∈ ⋃ j, G j)
    (hxE : x ∉ ⋃ k ≥ K, {x | 2⁻¹ ^ k ≤
        BesselSpace.nonnegPotential d 1 (fun y => |h k y - f y|) x}) :
    1 ≤ BesselSpace.nonnegPotential d 1 f x := by
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hxE
  have hGm : Measurable fun z : Rd d => ENNReal.ofReal (besselKernel d 1 z) :=
    (lowerSemicontinuous_besselKernel (d := d) one_pos).measurable
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨k0, hk0⟩ := ENNReal.exists_inv_two_pow_lt (ne_of_gt (ENNReal.coe_pos.2 hε))
  set k := max (max K n) k0 with hkdef
  have hKk : K ≤ k := (le_max_left K n).trans (le_max_left _ _)
  have hnk : n ≤ φ k := ((le_max_right K n).trans (le_max_left _ _)).trans (hφ.id_le k)
  have h1 := hG k x (hmono hnk hn)
  have hsplit : BesselSpace.nonnegPotential d 1 (h k) x ≤ BesselSpace.nonnegPotential d 1 f x +
      BesselSpace.nonnegPotential d 1 (fun y => |h k y - f y|) x := by
    simp only [BesselSpace.nonnegPotential, one_ne_zero, ↓reduceIte]
    have hmeas : Measurable fun y =>
        ENNReal.ofReal (besselKernel d 1 (x - y)) * ENNReal.ofReal (f y) :=
      (hGm.comp (measurable_const.sub measurable_id)).mul hf.ennreal_ofReal
    rw [← lintegral_add_left hmeas]
    refine lintegral_mono fun y => ?_
    rw [← mul_add]
    gcongr
    calc ENNReal.ofReal (h k y) ≤ ENNReal.ofReal (f y + |h k y - f y|) :=
          ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (h k y - f y)])
      _ ≤ _ := ENNReal.ofReal_add_le
  have hsmall : (2⁻¹ : ℝ≥0∞) ^ k ≤ ε := by
    refine le_trans ?_ hk0.le
    exact pow_le_pow_of_le_one (by norm_num) (ENNReal.inv_le_one.2 one_le_two)
      (le_max_right (max K n) k0)
  calc (1 : ℝ≥0∞) ≤ _ := h1
    _ ≤ _ := hsplit
    _ ≤ BesselSpace.nonnegPotential d 1 f x + ε := by
        gcongr; exact (hxE k hKk).le.trans hsmall

/-- **Subgoal** (Lemma B.1 proof, AM route, S6, Meyers 1970, Thm. 6 (p. 262: `A_i ↑ A` gives
`C_{k,p}(A_i) ↑ C_{k,p}(A)`, behind AM Props. 1.4 and 1.10) at `k = g_1`, `p = 2`:
`B_{1,2}` is continuous along increasing unions. Sketch, following Meyers: `≥` is monotonicity.
For `≤` assume `L = sup_j B_{1,2}(G_j) < ∞` and take test functions `f_j` for `G_j` with
`‖f_j‖_2² ≤ B_{1,2}(G_j) + 1/j`. They are bounded in `L^2`, so (Meyers Thm. 5, Banach–Saks)
convex combinations `h_j` of `{f_i : i ≥ j}`, still test functions for `G_j` as the sets
increase, converge strongly to some `f ≥ 0` with `‖f‖_2² ≤ L`. By the capacitary Chebyshev
bound (Meyers Thm. 2: `B_{1,2}{g_1 ⋆ |u| ≥ a} ≤ a^{-2} ‖u‖_2²`) along a fast subsequence
(Meyers Thm. 4), `g_1 ⋆ h_j → g_1 ⋆ f` uniformly off a set `E` with `B_{1,2}(E) ≤ ε`; so
`(1 + δ) f` tests `⋃ G_j \ E`, and countable subadditivity gives
`B_{1,2}(⋃ G_j) ≤ (1 + δ)² L + ε`). Formalized in the Hilbert minimal-norm form, which
replaces the weak compactness and Banach–Saks step: S6c (Cauchy minimizing test functions),
S6d (fast limit), S6e (exceptional set, by S6a), S6f (the limit tests the union off it), and
subadditivity). -/
theorem besselCapacity_one_two_iUnion_of_monotone {G : ℕ → Set (Rd d)}
    (hmono : Monotone G) :
    besselCapacity d 1 2 (⋃ j, G j) = ⨆ j, besselCapacity d 1 2 (G j) := by
  refine le_antisymm ?_ (iSup_le fun j => mono (subset_iUnion G j))
  set L := ⨆ j, besselCapacity d 1 2 (G j) with hLdef
  rcases eq_or_ne L ⊤ with hLt | hLt
  · rw [hLt]; exact le_top
  have hcL : ∀ j, besselCapacity d 1 2 (G j) ≤ L := le_iSup (fun j => besselCapacity d 1 2 (G j))
  -- S6c: Cauchy minimizing test functions; S6d: their fast limit `f`
  obtain ⟨h, hh, hcau⟩ := exists_test_functions_cauchy hmono hLt
  have hδt : ∀ j : ℕ, ((j : ℝ≥0∞) + 1)⁻¹ ≠ ⊤ := fun j => ENNReal.inv_ne_top.2 (by simp)
  have hmem : ∀ j, MemLp (h j) 2 volume := fun j => by
    refine memLp_iff.2 ?_
    have h2 : eLpNorm (h j) 2 volume ^ (2 : ℝ) < ⊤ := (hh j).2.2.2.trans_lt
      (ENNReal.add_lt_top.2 ⟨(hcL j).trans_lt hLt.lt_top, (hδt j).lt_top⟩)
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h2
  obtain ⟨f, φ, hfm, hf0, hφ, hrate⟩ :=
    exists_fast_limit (fun j => (hh j).1) (fun j => (hh j).2.1) hmem hcau
  -- `‖f‖_2² ≤ L`
  have hfL : eLpNorm f 2 volume ^ (2 : ℝ) ≤ L := by
    have hk : ∀ k : ℕ, eLpNorm f 2 volume ≤
        (L + ((k : ℝ≥0∞) + 1)⁻¹) ^ (1 / 2 : ℝ) + 4⁻¹ ^ k := by
      intro k
      have h1 : eLpNorm f 2 volume ≤
          eLpNorm (h (φ k)) 2 volume + eLpNorm (h (φ k) - f) 2 volume := by
        calc eLpNorm f 2 volume = eLpNorm (h (φ k) - (h (φ k) - f)) 2 volume := by
              rw [sub_sub_cancel]
          _ ≤ _ := eLpNorm_sub_le (by norm_num)
      have h3 : eLpNorm (h (φ k)) 2 volume ^ (2 : ℝ) ≤ L + ((k : ℝ≥0∞) + 1)⁻¹ :=
        (hh (φ k)).2.2.2.trans (add_le_add (hcL _)
          (ENNReal.inv_le_inv.2 (by gcongr; exact_mod_cast hφ.id_le k)))
      have h2 : eLpNorm (h (φ k)) 2 volume ≤ (L + ((k : ℝ≥0∞) + 1)⁻¹) ^ (1 / 2 : ℝ) := by
        calc eLpNorm (h (φ k)) 2 volume
            = (eLpNorm (h (φ k)) 2 volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← ENNReal.rpow_mul]; norm_num
          _ ≤ _ := ENNReal.rpow_le_rpow h3 (by norm_num)
      exact h1.trans (add_le_add h2 (hrate k))
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ENNReal.tendsto_inv_nat_nhds_zero (fun _ => zero_le) fun k =>
          ENNReal.inv_le_inv.2 le_self_add
    have hL' : Tendsto (fun k : ℕ => L + ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 L) := by
      simpa using (tendsto_const_nhds (x := L)).add hinv
    have ht : Tendsto (fun k : ℕ => (L + ((k : ℝ≥0∞) + 1)⁻¹) ^ (1 / 2 : ℝ) + 4⁻¹ ^ k) atTop
        (𝓝 (L ^ (1 / 2 : ℝ))) := by
      have h4 : Tendsto (fun k : ℕ => (4⁻¹ : ℝ≥0∞) ^ k) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      simpa using (((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto L).comp hL').add h4
    have hle : eLpNorm f 2 volume ≤ L ^ (1 / 2 : ℝ) := ge_of_tendsto' ht hk
    calc eLpNorm f 2 volume ^ (2 : ℝ) ≤ (L ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hle (by norm_num)
      _ = L := by rw [← ENNReal.rpow_mul]; norm_num
  -- the exceptional sets (S6e) have small capacity
  have hS : ∑' k, (4⁻¹ : ℝ≥0∞) ^ k ≠ ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt (by norm_num)).ne'
  have htail : Tendsto (fun K : ℕ => ∑' k, (4⁻¹ : ℝ≥0∞) ^ (k + K)) atTop (𝓝 0) := by
    have e : ∀ K : ℕ, ∑' k, (4⁻¹ : ℝ≥0∞) ^ (k + K) = (∑' k, (4⁻¹ : ℝ≥0∞) ^ k) * 4⁻¹ ^ K :=
      fun K => by simp_rw [pow_add]; exact ENNReal.tsum_mul_right
    simp_rw [e]
    simpa using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (4⁻¹ : ℝ≥0∞) < 1))
      (Or.inr hS)
  -- binary subadditivity
  have hU : ∀ A B : Set (Rd d), besselCapacity d 1 2 (A ∪ B) ≤
      besselCapacity d 1 2 A + besselCapacity d 1 2 B := by
    intro A B
    set S : ℕ → Set (Rd d) := fun n => if n = 0 then A else if n = 1 then B else ∅ with hSdef
    have hu : (⋃ n, S n) = A ∪ B := by
      ext x
      simp only [mem_iUnion, mem_union, hSdef]
      constructor
      · rintro ⟨n, hn⟩
        rcases n with _ | _ | n <;> simp_all
      · rintro (hx | hx)
        · exact ⟨0, by simpa using hx⟩
        · exact ⟨1, by simpa using hx⟩
    have := iUnion_le 1 2 S
    rw [hu, tsum_eq_sum (s := Finset.range 2) fun n hn => ?_] at this
    · simpa [Finset.sum_range_succ, hSdef] using this
    · have h2 : 2 ≤ n := by simp at hn; omega
      simp only [hSdef, show n ≠ 0 by omega, show n ≠ 1 by omega, ite_false]
      exact isNull_empty_two 1
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨K, hK⟩ := ((tendsto_order.1 htail).2 ε (ENNReal.coe_pos.2 hε)).exists
  set E := ⋃ k ≥ K, {x | 2⁻¹ ^ k ≤
    BesselSpace.nonnegPotential d 1 (fun y => |h (φ k) y - f y|) x} with hEdef
  have hE : besselCapacity d 1 2 E ≤ ∑' k, 4⁻¹ ^ (k + K) :=
    besselCapacity_exceptional_le (u := fun k => h (φ k) - f) (fun k => (hh _).1.sub hfm)
      hrate K
  -- S6f: `f` tests the union off `E`
  have hA : besselCapacity d 1 2 ((⋃ j, G j) \ E) ≤ L := by
    have hT : ∀ x ∈ (⋃ j, G j) \ E, 1 ≤ BesselSpace.nonnegPotential d 1 f x := fun x hx =>
      one_le_potential_of_not_mem_exceptional hmono hφ (h := fun k => h (φ k))
        (fun k => (hh _).1) (fun k => (hh (φ k)).2.2.1) hfm K hx.1 hx.2
    have : besselCapacity d 1 2 ((⋃ j, G j) \ E) ≤
        eLpNorm f 2 volume ^ (2 : ℝ≥0∞).toReal :=
      iInf_le_of_le f (iInf_le_of_le hfm (iInf_le_of_le hf0 (iInf_le_of_le hT le_rfl)))
    rw [ENNReal.toReal_ofNat] at this
    exact this.trans hfL
  calc besselCapacity d 1 2 (⋃ j, G j) ≤ besselCapacity d 1 2 (((⋃ j, G j) \ E) ∪ E) := by
        refine mono fun x hx => ?_
        by_cases hxE : x ∈ E
        · exact Or.inr hxE
        · exact Or.inl ⟨hx, hxE⟩
    _ ≤ besselCapacity d 1 2 ((⋃ j, G j) \ E) + besselCapacity d 1 2 E := hU _ _
    _ ≤ L + ε := add_le_add hA (hE.trans hK.le)

/-- **Subgoal** (Lemma B.1 proof, AM route, S7, the outer step: a `(2,1)`-null set lies in open
sets of arbitrarily small `(2,1)`-capacity. Sketch: take a test function `h` with
`‖h‖_1 < ε/2`; `G = {x : 1 < 2 g_2 ⋆ h(x)}` is open since the potential is lower
semicontinuous, contains `S`, and is tested by `2h`). -/
theorem exists_isOpen_superset_of_isNull_two_one {S : Set (Rd d)} (h : IsNull d 2 1 S)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ G : Set (Rd d), IsOpen G ∧ S ⊆ G ∧ besselCapacity d 2 1 G ≤ ε := by
  -- step 1: a test function of `B_{2,1}(S)` with `‖h‖_1 < ε/2`
  obtain ⟨g, hgm, hg0, hgS, hglt⟩ :=
    exists_feasible_lt (S := S) (α := 2) (p := 1) (c := ε / 2)
      (by rw [h]; exact ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top)
  -- step 2: `G = {g_2 ⋆ h > 1/2}` is open (lower semicontinuity) and contains `S`
  refine ⟨{x | 2⁻¹ < BesselSpace.nonnegPotential d 2 g x},
    (lowerSemicontinuous_nonnegPotential two_pos hgm hg0).isOpen_preimage _,
    fun x hx => lt_of_lt_of_le (ENNReal.inv_lt_one.2 (by norm_num)) (hgS x hx), ?_⟩
  -- step 3: `2h` tests `B_{2,1}(G)`
  have hfe : ∀ x ∈ {x | 2⁻¹ < BesselSpace.nonnegPotential d 2 g x},
      1 ≤ BesselSpace.nonnegPotential d 2 (fun y => 2 * g y) x := by
    intro x hx
    have hx' : 2⁻¹ < BesselSpace.nonnegPotential d 2 g x := hx
    rw [BesselSpace.nonnegPotential_const_mul two_ne_zero (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    rw [h2]
    calc (1 : ℝ≥0∞) = 2 * 2⁻¹ := (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm
      _ ≤ 2 * BesselSpace.nonnegPotential d 2 g x := by gcongr
  have hle : besselCapacity d 2 1 {x | 2⁻¹ < BesselSpace.nonnegPotential d 2 g x} ≤
      eLpNorm (fun y => 2 * g y) 1 volume ^ (1 : ℝ≥0∞).toReal :=
    iInf_le_of_le _ (iInf_le_of_le (hgm.const_mul 2) (iInf_le_of_le
      (fun y => mul_nonneg (by norm_num) (hg0 y)) (iInf_le _ hfe)))
  refine hle.trans ?_
  have hsm : eLpNorm (fun y => 2 * g y) 1 volume = 2 * eLpNorm g 1 volume := by
    rw [show (fun y => 2 * g y) = (2 : ℝ) • g from rfl, eLpNorm_const_smul]
    congr 1
    simp [Real.enorm_eq_ofReal_abs]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hglt ⊢
  rw [hsm]
  calc 2 * eLpNorm g 1 volume ≤ 2 * (ε / 2) := by gcongr
    _ = ε := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- **Subgoal** (Lemma B.1 proof, AM route, S8, exhaustion: an open set is the increasing union
of bounded open sets whose closures lie inside it. Sketch:
`K_j = {x : |x| < j, closedBall(x, 1/(j+1)) ⊆ G}`). -/
theorem exists_exhaustion {G : Set (Rd d)} (hG : IsOpen G) :
    ∃ K : ℕ → Set (Rd d), (∀ j, IsOpen (K j)) ∧ (∀ j, Bornology.IsBounded (K j)) ∧
      Monotone K ∧ (∀ j, closure (K j) ⊆ G) ∧ ⋃ j, K j = G := by
  by_cases hGc : Gᶜ = ∅
  · -- `G = ℝ^d`: the balls `B(0, j)`
    have hGu : G = univ := compl_empty_iff.1 hGc
    refine ⟨fun j => Metric.ball 0 j, fun j => Metric.isOpen_ball, fun j => Metric.isBounded_ball,
      fun j k hjk => Metric.ball_subset_ball (by exact_mod_cast hjk), fun j => by simp [hGu], ?_⟩
    rw [hGu]
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨j, hj⟩ := exists_nat_gt ‖x‖
    exact ⟨j, by simpa using hj⟩
  -- otherwise `K_j = {|x| < j, dist(x, Gᶜ) > 1/(j+1)}`
  have hne : (Gᶜ).Nonempty := nonempty_iff_ne_empty.2 hGc
  set K : ℕ → Set (Rd d) := fun j =>
    {x | ‖x‖ < j} ∩ {x | 1 / ((j : ℝ) + 1) < Metric.infDist x Gᶜ} with hK
  have hcont : Continuous fun x : Rd d => Metric.infDist x Gᶜ := Metric.continuous_infDist_pt _
  refine ⟨K, fun j => (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const hcont), fun j => ?_, fun j k hjk => ?_, fun j => ?_, ?_⟩
  · refine (Metric.isBounded_ball (x := (0 : Rd d)) (r := j)).subset fun x hx => ?_
    simpa using hx.1
  · rintro x ⟨h1, h2⟩
    have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
    refine ⟨lt_of_lt_of_le h1 hjk', ?_⟩
    show 1 / ((k : ℝ) + 1) < Metric.infDist x Gᶜ
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) h2
  · have hC : IsClosed {x : Rd d | 1 / ((j : ℝ) + 1) ≤ Metric.infDist x Gᶜ} :=
      isClosed_le continuous_const hcont
    have hsub : K j ⊆ {x : Rd d | 1 / ((j : ℝ) + 1) ≤ Metric.infDist x Gᶜ} :=
      fun x hx => by have h2 := hx.2; simp only [mem_ofPred_eq] at h2 ⊢; exact h2.le
    refine (closure_minimal hsub hC).trans fun x hx => ?_
    by_contra hxG
    have h0 : Metric.infDist x Gᶜ = 0 := Metric.infDist_zero_of_mem hxG
    have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    simp only [mem_ofPred_eq] at hx
    linarith
  · refine Subset.antisymm (iUnion_subset fun j x hx => ?_) fun x hx => ?_
    · by_contra hxG
      have h0 : Metric.infDist x Gᶜ = 0 := Metric.infDist_zero_of_mem hxG
      have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      have := hx.2
      simp only [mem_ofPred_eq] at this
      linarith
    · have hpos : 0 < Metric.infDist x Gᶜ :=
        (hG.isClosed_compl.notMem_iff_infDist_pos hne).1 (fun h => h hx)
      obtain ⟨j, hj⟩ := exists_nat_gt (max ‖x‖ (1 / Metric.infDist x Gᶜ))
      refine mem_iUnion.2 ⟨j, (lt_of_le_of_lt (le_max_left _ _) hj), ?_⟩
      have h1 : 1 / Metric.infDist x Gᶜ < (j : ℝ) + 1 := by
        linarith [lt_of_le_of_lt (le_max_right _ _) hj]
      show 1 / ((j : ℝ) + 1) < Metric.infDist x Gᶜ
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at h1
      linarith

/-- **Subgoal** (Lemma B.1 proof, [AM71]). Inclusion of exceptional classes [AM71, Thm. 1], as used
in Lemma B.1:
every `(2, 1)`-polar set is `(1, 2)`-polar.
Divergence (flagged): [AM71] treats only `p > 1`; for `d ≥ 2` we assemble AM Cor. 2.2
(`p = 2`, `k = g_1`), Thm. 2.3 and duality (S0–S8): `B_{1,2}(S) ≤ B_{1,2}(G')`
`= sup_j B_{1,2}(K_j) ≤ Q B_{2,1}(G') ≤ Q ε` for open `G' ⊇ S` (S7) exhausted by bounded open
`K_j` (S8, S6, S5); for `d ≤ 1` only `∅` is `(2,1)`-null (L2). -/
theorem IsNull.one_two_of_two_one {S : Set (Rd d)} (h : IsNull d 2 1 S) : IsNull d 1 2 S := by
  rcases Nat.lt_or_ge d 2 with hd | -
  · rw [eq_empty_of_isNull_two_one_low (by omega) h]
    exact isNull_empty_two 1
  obtain ⟨Q, hQ⟩ := besselCapacity_one_two_le_two_one (d := d)
  show besselCapacity d 1 2 S = 0
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  set ε' : ℝ≥0 := ε / (Q + 1) with hε'
  have hε'0 : (0 : ℝ≥0∞) < ε' := by
    rw [hε']; exact_mod_cast div_pos hε (by positivity)
  obtain ⟨G', hG'o, hSG', hG'c⟩ := exists_isOpen_superset_of_isNull_two_one h hε'0
  obtain ⟨K, hKo, hKb, hKm, hKcl, hKU⟩ := exists_exhaustion hG'o
  have hQε : Q * ε' ≤ ε := by
    calc Q * ε' ≤ (Q + 1) * ε' := by gcongr; exact le_self_add
      _ = ε := by rw [hε']; field_simp
  calc besselCapacity d 1 2 S ≤ besselCapacity d 1 2 G' := mono hSG'
    _ = ⨆ j, besselCapacity d 1 2 (K j) := by
        rw [← hKU]; exact besselCapacity_one_two_iUnion_of_monotone hKm
    _ ≤ Q * besselCapacity d 2 1 G' :=
        iSup_le fun j => (hQ _ (hKo j) (hKb j)).trans (by gcongr; exact mono (hKcl j))
    _ ≤ Q * ε' := by gcongr
    _ ≤ ε := by exact_mod_cast hQε

/-- **Subgoal** ([AM71] for `d ≥ 3`, H2a: the kernel `g_2` is dominated by the Newtonian
kernel, `g_2(z) ≤ C |z|^{2-d}` for `z ≠ 0`. Sketch: drop `e^{-δ/4π} ≤ 1` in the subordination
integral; `∫_0^∞ e^{-π|z|²/δ} δ^{(2-d)/2} dδ/δ = Γ((d-2)/2) (π|z|²)^{(2-d)/2}`, bounded by
splitting at `δ = π|z|²` and using `e^{-a/δ} ≤ n! (δ/a)^n` below). -/
theorem besselKernel_two_le_rpow (hd : 3 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ z : Rd d, z ≠ 0 → besselKernel d 2 z ≤ C * ‖z‖ ^ (2 - (d : ℝ)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set β : ℝ := ((d : ℝ) - 2) / 2 with hβ
  have hβ0 : 0 < β := by rw [hβ]; linarith
  set n : ℕ := ⌊β⌋₊ + 1 with hn
  have hnβ : β < n := by rw [hn]; push_cast; exact Nat.lt_floor_add_one β
  set c : ℝ := ((4 * Real.pi) ^ ((2 : ℝ) / 2) * Real.Gamma ((2 : ℝ) / 2))⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.Gamma_pos_of_pos (by norm_num)))
  set K : ℝ := (n.factorial : ℝ) / (n - β) + 1 / β with hK
  have hK0 : 0 < K := by
    have : 0 < (n : ℝ) - β := by linarith
    positivity
  refine ⟨c * K * Real.pi ^ (-β), by positivity, fun z hz => ?_⟩
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  set a : ℝ := Real.pi * ‖z‖ ^ 2 with ha
  have ha0 : 0 < a := by positivity
  set k : ℝ → ℝ := fun δ => Real.exp (-Real.pi * ‖z‖ ^ 2 / δ) *
    Real.exp (-δ / (4 * Real.pi)) * δ ^ ((2 - (d : ℝ)) / 2) / δ with hk
  have hdef : besselKernel d 2 z = c * ∫ δ in Ioi (0 : ℝ), k δ := rfl
  have hint : IntegrableOn k (Ioi 0) := integrableOn_besselKernel_slice two_pos hz
  have hexp : (2 - (d : ℝ)) / 2 = -β := by rw [hβ]; ring
  -- pointwise bounds
  have hk1 : ∀ δ ∈ Ioc (0 : ℝ) a, k δ ≤ (n.factorial : ℝ) / a ^ n * δ ^ ((n : ℝ) - β - 1) := by
    intro δ hδ
    have hδ0 := hδ.1
    have hx := Real.pow_div_factorial_le_exp (a / δ) (by positivity) n
    have he : Real.exp (-Real.pi * ‖z‖ ^ 2 / δ) ≤ (n.factorial : ℝ) * δ ^ n / a ^ n := by
      rw [show -Real.pi * ‖z‖ ^ 2 / δ = -(a / δ) by rw [ha]; ring, Real.exp_neg]
      calc (Real.exp (a / δ))⁻¹ ≤ ((a / δ) ^ n / n.factorial)⁻¹ :=
            inv_anti₀ (by positivity) hx
        _ = (n.factorial : ℝ) * δ ^ n / a ^ n := by rw [div_pow]; field_simp
    have hp : δ ^ ((n : ℝ) - β - 1) = δ ^ n * (δ ^ (-β) / δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub_one hδ0.ne', ← Real.rpow_add hδ0]
      ring_nf
    simp only [hk, hexp]
    rw [hp]
    have h1 : Real.exp (-δ / (4 * Real.pi)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := Real.pi_pos; apply div_nonpos_of_nonpos_of_nonneg <;> linarith)
    have h2 : 0 ≤ δ ^ (-β) / δ := by positivity
    calc Real.exp (-Real.pi * ‖z‖ ^ 2 / δ) * Real.exp (-δ / (4 * Real.pi)) * δ ^ (-β) / δ
        ≤ (n.factorial : ℝ) * δ ^ n / a ^ n * 1 * δ ^ (-β) / δ := by gcongr
      _ = (n.factorial : ℝ) / a ^ n * (δ ^ n * (δ ^ (-β) / δ)) := by ring
  have hk2 : ∀ δ ∈ Ioi a, k δ ≤ δ ^ (-β - 1) := by
    intro δ hδ
    have hδ0 : 0 < δ := ha0.trans hδ
    simp only [hk, hexp]
    rw [Real.rpow_sub_one hδ0.ne']
    have h1 : Real.exp (-Real.pi * ‖z‖ ^ 2 / δ) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := Real.pi_pos; apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith [sq_nonneg ‖z‖])
    have h2 : Real.exp (-δ / (4 * Real.pi)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := Real.pi_pos; apply div_nonpos_of_nonpos_of_nonneg <;> linarith)
    have h3 : 0 ≤ δ ^ (-β) / δ := by positivity
    calc Real.exp (-Real.pi * ‖z‖ ^ 2 / δ) * Real.exp (-δ / (4 * Real.pi)) * δ ^ (-β) / δ
        = Real.exp (-Real.pi * ‖z‖ ^ 2 / δ) * Real.exp (-δ / (4 * Real.pi)) *
            (δ ^ (-β) / δ) := by ring
      _ ≤ 1 * 1 * (δ ^ (-β) / δ) := by gcongr
      _ = δ ^ (-β) / δ := by ring
  -- the two power integrals
  have hr1 : -1 < (n : ℝ) - β - 1 := by linarith
  have hI1i : IntegrableOn (fun δ : ℝ => (n.factorial : ℝ) / a ^ n * δ ^ ((n : ℝ) - β - 1))
      (Ioc 0 a) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) hr1).1).const_mul _
  have hI2i : IntegrableOn (fun δ : ℝ => δ ^ (-β - 1)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ha0
  have hI1 : ∫ δ in Ioc 0 a, (n.factorial : ℝ) / a ^ n * δ ^ ((n : ℝ) - β - 1) =
      (n.factorial : ℝ) / (n - β) * a ^ (-β) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le ha0.le,
      integral_rpow (Or.inl hr1), Real.zero_rpow (by linarith)]
    have e : (n : ℝ) - β - 1 + 1 = n - β := by ring
    rw [e, Real.rpow_sub ha0, Real.rpow_natCast]
    have : (n : ℝ) - β ≠ 0 := by linarith
    have : a ^ n ≠ 0 := by positivity
    rw [Real.rpow_neg ha0.le]
    field_simp
    ring
  have hI2 : ∫ δ in Ioi a, δ ^ (-β - 1) = 1 / β * a ^ (-β) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) ha0]
    have e : -β - 1 + 1 = -β := by ring
    rw [e]
    field_simp
  -- assemble
  have hsplit : ∫ δ in Ioi (0 : ℝ), k δ = (∫ δ in Ioc 0 a, k δ) + ∫ δ in Ioi a, k δ := by
    rw [← Ioc_union_Ioi_eq_Ioi ha0.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ha0.le))]
  have hle : ∫ δ in Ioi (0 : ℝ), k δ ≤ K * a ^ (-β) := by
    rw [hsplit]
    calc (∫ δ in Ioc 0 a, k δ) + ∫ δ in Ioi a, k δ
        ≤ (∫ δ in Ioc 0 a, (n.factorial : ℝ) / a ^ n * δ ^ ((n : ℝ) - β - 1)) +
            ∫ δ in Ioi a, δ ^ (-β - 1) := by
          refine add_le_add ?_ ?_
          · exact setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self) hI1i
              measurableSet_Ioc hk1
          · exact setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi ha0.le)) hI2i
              measurableSet_Ioi hk2
      _ = K * a ^ (-β) := by rw [hI1, hI2, hK]; ring
  have ha' : a ^ (-β) = Real.pi ^ (-β) * ‖z‖ ^ (2 - (d : ℝ)) := by
    rw [ha, Real.mul_rpow Real.pi_pos.le (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 2
    rw [hβ]; push_cast; ring
  rw [hdef]
  calc c * ∫ δ in Ioi (0 : ℝ), k δ ≤ c * (K * a ^ (-β)) := by gcongr
    _ = c * K * Real.pi ^ (-β) * ‖z‖ ^ (2 - (d : ℝ)) := by rw [ha']; ring

/-- **Subgoal** ([AM71] for `d ≥ 3`, H2b: the far part of `g_2 ⋆ f` is controlled by
`‖f‖_p`. Sketch: Hölder with exponents `p' , p`; on `|z| > 1`, `g_2 ≤ g_2(e)` for a unit `e`
(S2a), so `∫_{|z|>1} g_2^{p'} ≤ g_2(e)^{p'-1} ∫ g_2 = g_2(e)^{p'-1}`). -/
theorem lintegral_far_le (hd : 3 ≤ d) {p : ℝ} (hp : 1 < p) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
    ∀ f : Rd d → ℝ≥0∞, Measurable f → ∀ x : Rd d,
      ∫⁻ y in (Metric.closedBall x 1)ᶜ, ENNReal.ofReal (besselKernel d 2 (x - y)) * f y ≤
        A * (∫⁻ y, f y ^ p) ^ (1 / p) := by
  set q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq1 : 1 < q := hpq.symm.lt
  set e : Rd d := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1 with he
  have he1 : ‖e‖ = 1 := by simp [he]
  have he0 : e ≠ 0 := by intro h; rw [h, norm_zero] at he1; exact zero_ne_one he1
  set M : ℝ≥0∞ := ENNReal.ofReal (besselKernel d 2 e) with hM
  refine ⟨(M ^ (q - 1)) ^ (1 / q), ENNReal.rpow_ne_top_of_nonneg (by
    have := hpq.symm.pos; positivity) (ENNReal.rpow_ne_top_of_nonneg (by linarith)
      ENNReal.ofReal_ne_top), fun f hf x => ?_⟩
  have hgm : Measurable fun z : Rd d => ENNReal.ofReal (besselKernel d 2 z) :=
    (lowerSemicontinuous_besselKernel two_pos).measurable
  have hGm : Measurable fun y => ENNReal.ofReal (besselKernel d 2 (x - y)) :=
    hgm.comp (measurable_const.sub measurable_id)
  -- `∫ g_2 = 1`
  have hint : ∫ z, besselKernel d 2 z = 1 := by
    have h := besselKernel.fourier_eq (d := d) two_pos 0
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, neg_zero, zero_mul,
      Complex.exp_zero, one_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Real.one_rpow, Complex.ofReal_one] at h
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  have hone : ∫⁻ y, ENNReal.ofReal (besselKernel d 2 (x - y)) = 1 := by
    rw [lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (besselKernel d 2 z)) x,
      ← ofReal_integral_eq_lintegral_ofReal (besselKernel.integrable two_pos)
        (Eventually.of_forall fun z => besselKernel.nonneg two_pos z), hint, ENNReal.ofReal_one]
  -- `G^q ≤ M^{q-1} G` off the unit ball (S2a)
  have hpt : ∀ y ∈ (Metric.closedBall x 1)ᶜ, ENNReal.ofReal (besselKernel d 2 (x - y)) ^ q ≤
      M ^ (q - 1) * ENNReal.ofReal (besselKernel d 2 (x - y)) := by
    intro y hy
    have hy1 : 1 < ‖x - y‖ := by
      have := hy; simp only [mem_compl_iff, Metric.mem_closedBall, not_le] at this
      rwa [dist_comm, dist_eq_norm] at this
    have hGM : ENNReal.ofReal (besselKernel d 2 (x - y)) ≤ M :=
      ENNReal.ofReal_le_ofReal (besselKernel_le_of_norm_le two_pos he0 (by linarith))
    set G := ENNReal.ofReal (besselKernel d 2 (x - y))
    rcases eq_or_ne G 0 with h0 | h0
    · rw [h0, ENNReal.zero_rpow_of_pos (by linarith)]; exact zero_le
    · calc G ^ q = G ^ (q - 1) * G ^ (1 : ℝ) := by
            rw [← ENNReal.rpow_add _ _ h0 ENNReal.ofReal_ne_top]; ring_nf
        _ ≤ M ^ (q - 1) * G := by
            rw [ENNReal.rpow_one]; gcongr
  have hGq : ∫⁻ y in (Metric.closedBall x 1)ᶜ,
      ENNReal.ofReal (besselKernel d 2 (x - y)) ^ q ≤ M ^ (q - 1) := by
    calc _ ≤ ∫⁻ y in (Metric.closedBall x 1)ᶜ,
          M ^ (q - 1) * ENNReal.ofReal (besselKernel d 2 (x - y)) :=
          setLIntegral_mono (hGm.const_mul _) hpt
      _ ≤ ∫⁻ y, M ^ (q - 1) * ENNReal.ofReal (besselKernel d 2 (x - y)) :=
          setLIntegral_le_lintegral _ _
      _ = M ^ (q - 1) := by rw [lintegral_const_mul _ hGm, hone, mul_one]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Metric.closedBall x 1)ᶜ)
    hpq.symm hGm.aemeasurable hf.aemeasurable
  refine hH.trans ?_
  have hq0 : 0 ≤ 1 / q := by have := hpq.symm.pos; positivity
  have hp0 : 0 ≤ 1 / p := by positivity
  gcongr
  exact Measure.restrict_le_self

/-- **Subgoal** ([AM71] for `d ≥ 3`, H2c: Hölder on a ball,
`∫_B f ≤ |B|^{1 - 1/p} (∫_B f^p)^{1/p}`). -/
theorem lintegral_closedBall_le_holder {p : ℝ} (hp : 1 < p) {f : Rd d → ℝ≥0∞}
    (hf : Measurable f) (x : Rd d) (r : ℝ) :
    ∫⁻ y in Metric.closedBall x r, f y ≤ volume (Metric.closedBall x r) ^ (1 - 1 / p) *
      (∫⁻ y in Metric.closedBall x r, f y ^ p) ^ (1 / p) := by
  set q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Metric.closedBall x r))
    hpq.symm (f := fun _ => (1 : ℝ≥0∞)) (g := f) aemeasurable_const hf.aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply_univ] at h
  have hq : 1 / q = 1 - 1 / p := by
    have := hpq.inv_add_inv_eq_one
    rw [one_div, one_div]
    linarith
  rwa [hq] at h

/-- **Subgoal** ([AM71] for `d ≥ 3`, H2d, the key estimate: if `∫_{B(x, 2^{-k})} f^p ≤
η 2^{-k(d-2)}` for all `k ≥ 0`, then `g_2 ⋆ f(x) ≤ K η^{1/p} + A ‖f‖_p`. Sketch: split
`ℝ^d` into `{x}` (null), the dyadic shells `2^{-k-1} < |x - y| ≤ 2^{-k}` and `|x - y| > 1`
(H2b); on the `k`-th shell `g_2 ≤ C 2^{(k+1)(d-2)}` (H2a), and Hölder on `B(x, 2^{-k})` (H2c)
bounds its contribution by `C' η^{1/p} 2^{-2k(1 - 1/p)}`, a geometric series as `p > 1`). -/
theorem lintegral_potential_two_le_of_balls (hd : 3 ≤ d) {p : ℝ} (hp : 1 < p) :
    ∃ K A : ℝ≥0∞, K ≠ ⊤ ∧ A ≠ ⊤ ∧ ∀ f : Rd d → ℝ≥0∞, Measurable f → ∀ (x : Rd d) (η : ℝ≥0∞),
      (∀ k : ℕ, ∫⁻ y in Metric.closedBall x ((1 / 2 : ℝ) ^ k), f y ^ p ≤
        η * ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ ((d : ℝ) - 2))) →
      ∫⁻ y, ENNReal.ofReal (besselKernel d 2 (x - y)) * f y ≤
        K * η ^ (1 / p) + A * (∫⁻ y, f y ^ p) ^ (1 / p) := by
  obtain ⟨C, hC0, hC⟩ := besselKernel_two_le_rpow hd
  obtain ⟨A, hA, hfar⟩ := lintegral_far_le hd hp
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : 0 < p := by linarith
  have : Nontrivial (Rd d) := by
    refine ⟨⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1, 0, fun h => ?_⟩⟩
    have := congrArg (fun v : Rd d => v ⟨0, by omega⟩) h
    simp at this
  set V : ℝ≥0∞ := volume (Metric.closedBall (0 : Rd d) 1) with hVdef
  have hV : V ≠ ⊤ := measure_closedBall_lt_top.ne
  set t : ℝ := 2 * (1 - 1 / p) with htdef
  have ht : 0 < t := by
    rw [htdef]
    have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
    linarith
  set ρ : ℝ := (1 / 2 : ℝ) ^ t with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ht
  set c0 : ℝ := C * 2 ^ ((d : ℝ) - 2) * V.toReal ^ (1 - 1 / p) with hc0def
  have hc0 : 0 ≤ c0 := by positivity
  refine ⟨ENNReal.ofReal (c0 / (1 - ρ)), A, ENNReal.ofReal_ne_top, hA,
    fun f hf x η hη => ?_⟩
  set r : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k with hrdef
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  set Sh : ℕ → Set (Rd d) := fun k => {y | r (k + 1) < ‖x - y‖ ∧ ‖x - y‖ ≤ r k} with hSh
  have hcover : (univ : Set (Rd d)) ⊆ ({x} ∪ ⋃ k, Sh k) ∪ (Metric.closedBall x 1)ᶜ := by
    intro y _
    by_cases hyx : y = x
    · exact Or.inl (Or.inl hyx)
    by_cases hy1 : ‖x - y‖ ≤ 1
    · refine Or.inl (Or.inr ?_)
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hyx))
      have hex : ∃ n : ℕ, r n < ‖x - y‖ := exists_pow_lt_of_lt_one hpos (by norm_num)
      classical
      have hn := Nat.find_spec hex
      have hn0 : Nat.find hex ≠ 0 := by
        intro h0
        rw [h0] at hn
        simp only [hrdef, pow_zero] at hn
        linarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hk' : ¬ r k < ‖x - y‖ := Nat.find_min hex (by omega)
      rw [hk] at hn
      exact mem_iUnion.2 ⟨k, hn, not_lt.1 hk'⟩
    · right
      simp only [mem_compl_iff, Metric.mem_closedBall, not_le]
      rw [dist_eq_norm, norm_sub_rev]
      exact lt_of_not_ge hy1
  have hShm : ∀ k, MeasurableSet (Sh k) := fun k =>
    (measurableSet_lt measurable_const (measurable_const.sub measurable_id).norm).inter
      (measurableSet_le (measurable_const.sub measurable_id).norm measurable_const)
  have hshell : ∀ k, ∫⁻ y in Sh k, ENNReal.ofReal (besselKernel d 2 (x - y)) * f y ≤
      ENNReal.ofReal (c0 * ρ ^ k) * η ^ (1 / p) := by
    intro k
    have hrk := hr0 k
    set c1 : ℝ := C * 2 ^ ((d : ℝ) - 2) * r k ^ (2 - (d : ℝ)) with hc1
    have hpt : ∀ y ∈ Sh k, ENNReal.ofReal (besselKernel d 2 (x - y)) * f y ≤
        ENNReal.ofReal c1 * f y := by
      intro y hy
      have hpos : 0 < ‖x - y‖ := (hr0 (k + 1)).trans hy.1
      gcongr
      refine (hC _ (norm_pos_iff.1 hpos)).trans ?_
      have h1 : ‖x - y‖ ^ (2 - (d : ℝ)) ≤ r (k + 1) ^ (2 - (d : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (hr0 _) hy.1.le (by linarith)
      have h2 : r (k + 1) ^ (2 - (d : ℝ)) = 2 ^ ((d : ℝ) - 2) * r k ^ (2 - (d : ℝ)) := by
        have : r (k + 1) = r k * 2⁻¹ := by simp only [hrdef, pow_succ]; norm_num
        rw [this, Real.mul_rpow hrk.le (by norm_num), Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num), neg_sub, mul_comm]
      rw [hc1, mul_assoc, ← h2]
      gcongr
    have hball : volume (Metric.closedBall x (r k)) = ENNReal.ofReal (r k ^ d) * V := by
      rw [Measure.addHaar_closedBall' _ _ hrk.le, finrank_euclideanSpace_fin]
    have hreal : c1 * (r k ^ d) ^ (1 - 1 / p) * V.toReal ^ (1 - 1 / p) *
        (r k ^ ((d : ℝ) - 2)) ^ (1 / p) = c0 * ρ ^ k := by
      have e1 : (r k ^ d) ^ (1 - 1 / p) = r k ^ ((d : ℝ) * (1 - 1 / p)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hrk.le]
      have e2 : (r k ^ ((d : ℝ) - 2)) ^ (1 / p) = r k ^ (((d : ℝ) - 2) * (1 / p)) := by
        rw [← Real.rpow_mul hrk.le]
      have e3 : r k ^ (2 - (d : ℝ)) * r k ^ ((d : ℝ) * (1 - 1 / p)) *
          r k ^ (((d : ℝ) - 2) * (1 / p)) = r k ^ t := by
        rw [← Real.rpow_add hrk, ← Real.rpow_add hrk, htdef]
        congr 1
        ring
      have e4 : r k ^ t = ρ ^ k := by
        show ((1 / 2 : ℝ) ^ k) ^ t = ((1 / 2 : ℝ) ^ t) ^ k
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]
      rw [e1, e2, hc1, hc0def, ← e4, ← e3]
      ring
    calc ∫⁻ y in Sh k, ENNReal.ofReal (besselKernel d 2 (x - y)) * f y
        ≤ ∫⁻ y in Sh k, ENNReal.ofReal c1 * f y := setLIntegral_mono (measurable_const.mul hf) hpt
      _ = ENNReal.ofReal c1 * ∫⁻ y in Sh k, f y := lintegral_const_mul _ hf
      _ ≤ ENNReal.ofReal c1 * ∫⁻ y in Metric.closedBall x (r k), f y := by
          gcongr
          intro y hy
          rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
          exact hy.2
      _ ≤ ENNReal.ofReal c1 * (volume (Metric.closedBall x (r k)) ^ (1 - 1 / p) *
          (∫⁻ y in Metric.closedBall x (r k), f y ^ p) ^ (1 / p)) := by
          gcongr
          exact lintegral_closedBall_le_holder hp hf x (r k)
      _ ≤ ENNReal.ofReal c1 * ((ENNReal.ofReal (r k ^ d) * V) ^ (1 - 1 / p) *
          (η * ENNReal.ofReal (r k ^ ((d : ℝ) - 2))) ^ (1 / p)) := by
          rw [hball]
          gcongr
          exact hη k
      _ = ENNReal.ofReal (c0 * ρ ^ k) * η ^ (1 / p) := by
          have hq0 : 0 ≤ 1 - 1 / p := by linarith
          have hc1p : 0 ≤ c1 := by rw [hc1]; positivity
          have hsplit : ENNReal.ofReal (c0 * ρ ^ k) = ENNReal.ofReal c1 *
              ENNReal.ofReal ((r k ^ d) ^ (1 - 1 / p)) * ENNReal.ofReal (V.toReal ^ (1 - 1 / p)) *
              ENNReal.ofReal ((r k ^ ((d : ℝ) - 2)) ^ (1 / p)) := by
            rw [← hreal, ENNReal.ofReal_mul (by positivity : 0 ≤ c1 * _ * _),
              ENNReal.ofReal_mul (by positivity : 0 ≤ c1 * _), ENNReal.ofReal_mul hc1p]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.ofReal_toReal hV, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0,
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq0,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), hsplit]
          ring
  have hsum : Summable fun k : ℕ => c0 * ρ ^ k :=
    (summable_geometric_of_lt_one hρ0.le hρ1).mul_left c0
  calc ∫⁻ y, ENNReal.ofReal (besselKernel d 2 (x - y)) * f y
      = ∫⁻ y in univ, ENNReal.ofReal (besselKernel d 2 (x - y)) * f y :=
        (setLIntegral_univ _).symm
    _ ≤ ∫⁻ y in ({x} ∪ ⋃ k, Sh k) ∪ (Metric.closedBall x 1)ᶜ,
        ENNReal.ofReal (besselKernel d 2 (x - y)) * f y := lintegral_mono_set hcover
    _ ≤ ((∫⁻ y in {x}, ENNReal.ofReal (besselKernel d 2 (x - y)) * f y) +
          ∫⁻ y in ⋃ k, Sh k, ENNReal.ofReal (besselKernel d 2 (x - y)) * f y) +
        ∫⁻ y in (Metric.closedBall x 1)ᶜ, ENNReal.ofReal (besselKernel d 2 (x - y)) * f y :=
        (lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) le_rfl)
    _ ≤ (0 + ∑' k, ENNReal.ofReal (c0 * ρ ^ k) * η ^ (1 / p)) +
        A * (∫⁻ y, f y ^ p) ^ (1 / p) := by
        refine add_le_add (add_le_add (le_of_eq ?_) ((lintegral_iUnion_le _ _).trans
          (ENNReal.tsum_le_tsum hshell))) (hfar f hf x)
        exact setLIntegral_measure_zero _ _ (measure_singleton x)
    _ = ENNReal.ofReal (c0 / (1 - ρ)) * η ^ (1 / p) + A * (∫⁻ y, f y ^ p) ^ (1 / p) := by
        rw [zero_add, ENNReal.tsum_mul_right,
          ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum, tsum_mul_left,
          tsum_geometric_of_lt_one hρ0.le hρ1]
        simp only [div_eq_mul_inv]

/-- **Subgoal** ([AM71] for `d ≥ 3`, H2e, Vitali covering: if each `x ∈ S` carries a radius
`0 < r(x) ≤ R` with `η r(x)^s ≤ ∫_{B(x, r(x))} F`, a countable disjoint subfamily of the
balls has `5×` enlargements covering `S` and `η ∑ r^s ≤ ∫ F`). -/
theorem exists_disjoint_cover {S : Set (Rd d)} {F : Rd d → ℝ≥0∞} {r : Rd d → ℝ} {R s : ℝ}
    {η : ℝ≥0∞} (hr : ∀ x ∈ S, 0 < r x ∧ r x ≤ R)
    (hη : ∀ x ∈ S, η * ENNReal.ofReal (r x ^ s) ≤ ∫⁻ y in Metric.closedBall x (r x), F y) :
    ∃ u ⊆ S, u.Countable ∧ S ⊆ ⋃ x ∈ u, Metric.closedBall x (5 * r x) ∧
      η * ∑' x : u, ENNReal.ofReal (r x ^ s) ≤ ∫⁻ y, F y := by
  obtain ⟨u, huS, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    S id r R (fun x hx => (hr x hx).2) 5 (by norm_num)
  have hc : u.Countable := hdisj.countable_of_nonempty_interior fun a ha =>
    (Metric.nonempty_ball.2 (hr a (huS ha)).1).mono Metric.ball_subset_interior_closedBall
  have : Countable u := hc.to_subtype
  refine ⟨u, huS, hc, fun x hx => ?_, ?_⟩
  · obtain ⟨b, hb, hsub⟩ := hcov x hx
    exact mem_iUnion₂.2 ⟨b, hb, hsub (Metric.mem_closedBall_self (hr x hx).1.le)⟩
  calc η * ∑' x : u, ENNReal.ofReal (r x ^ s) = ∑' x : u, η * ENNReal.ofReal (r x ^ s) :=
        ENNReal.tsum_mul_left.symm
    _ ≤ ∑' x : u, ∫⁻ y in Metric.closedBall (x : Rd d) (r x), F y :=
        ENNReal.tsum_le_tsum fun x => hη x (huS x.2)
    _ = ∫⁻ y in ⋃ x : u, Metric.closedBall (x : Rd d) (r x), F y :=
        (lintegral_iUnion (s := fun x : u => Metric.closedBall (x : Rd d) (r x))
          (fun x => Metric.isClosed_closedBall.measurableSet)
          (fun (i j : u) hij => hdisj i.2 j.2 (Subtype.val_injective.ne hij)) F).symm
    _ ≤ ∫⁻ y, F y := setLIntegral_le_lintegral _ _

/-- **Subgoal** ([AM71] for `d ≥ 3`, H2f: `𝓗^s(S) = 0` if `S` has countable covers by closed
balls of radii `≤ R` with `∑ ρ^s ≤ ε`, for all `ε, R > 0` (the definition of `𝓗^s` via
`δ`-covers, `diam B(x, ρ) ≤ 2ρ`)). -/
theorem hausdorffMeasure_eq_zero_of_covers {s : ℝ} (hs : 0 < s) {S : Set (Rd d)}
    (h : ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R → ∃ (u : Set (Rd d)) (ρ : Rd d → ℝ), u.Countable ∧
      (∀ x ∈ u, 0 ≤ ρ x ∧ ρ x ≤ R) ∧ S ⊆ ⋃ x ∈ u, Metric.closedBall x (ρ x) ∧
      ∑' x : u, ENNReal.ofReal (ρ x ^ s) ≤ ENNReal.ofReal ε) :
    μH[s] S = 0 := by
  have hR : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose u ρ hu hρ hcov hsum using fun n : ℕ => h _ (hR n) _ (hR n)
  have : ∀ n, Countable (u n) := fun n => (hu n).to_subtype
  have hdiam : ∀ (c : Rd d) (r : ℝ), Metric.ediam (Metric.closedBall c r) ≤
      ENNReal.ofReal (2 * r) := fun c r => Metric.ediam_le fun a ha b hb => by
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := Metric.mem_closedBall.1 ha
    have h2 := Metric.mem_closedBall.1 hb
    linarith [dist_triangle_right a b c]
  have htr : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have hle := Measure.hausdorffMeasure_le_liminf_tsum (ι := fun n => u n) s S (l := atTop)
    (fun n => ENNReal.ofReal (2 * (1 / ((n : ℝ) + 1)))) (by simpa using ENNReal.tendsto_ofReal htr)
    (fun n i => Metric.closedBall (i : Rd d) (ρ n i))
    (Eventually.of_forall fun n i => (hdiam _ _).trans
      (ENNReal.ofReal_le_ofReal (by linarith [(hρ n i i.2).2])))
    (Eventually.of_forall fun n => (hcov n).trans fun x hx => by
      simp only [mem_iUnion] at hx ⊢
      obtain ⟨i, hi, hx⟩ := hx
      exact ⟨⟨i, hi⟩, hx⟩)
  have hb : ∀ n : ℕ, ∑' i : u n, Metric.ediam (Metric.closedBall (i : Rd d) (ρ n i)) ^ s ≤
      ENNReal.ofReal (2 ^ s) * ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n => by
    calc ∑' i : u n, Metric.ediam (Metric.closedBall (i : Rd d) (ρ n i)) ^ s
        ≤ ∑' i : u n, ENNReal.ofReal (2 ^ s) * ENNReal.ofReal (ρ n i ^ s) := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          have h0 := (hρ n i i.2).1
          refine (ENNReal.rpow_le_rpow (hdiam _ _) hs.le).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le,
            Real.mul_rpow (by norm_num) h0, ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (2 ^ s) * ∑' i : u n, ENNReal.ofReal (ρ n i ^ s) :=
          ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr; exact hsum n
  have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (2 ^ s) * ENNReal.ofReal (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (Or.inr (ENNReal.ofReal_ne_top (r := 2 ^ s)))
    simpa using this
  refine le_antisymm (hle.trans ?_) zero_le
  exact (liminf_le_liminf (Eventually.of_forall hb)).trans (le_of_eq h0.liminf_eq)

/-- **Subgoal** ([AM71], `(2,p)`-null sets, `p > 1`, are `𝓗^s`-null for every `s > d - 2p`, in
particular `𝓗^{d-2}`-null for `d ≥ 3`). Sketch (the standard capacity–content comparison;
the paper cites [AM71]): take a test function `h` with `g_2 ⋆ h ≥ 1` on `S` and `‖h‖_p^p = m`
small; by H2d (with `η` fixed so that `K η^{1/p} ≤ 1/4`) every `x ∈ S` has a dyadic radius `r`
with `η r^{d-2} < ∫_{B(x,r)} h^p ≤ m`; the Vitali cover H2e gives `5×` balls of radius
`≤ 5 (m/η)^{1/(d-2)}` with `∑ (5r)^{d-2} ≤ 5^{d-2} m / η`, and H2f concludes as `m → 0`. -/
theorem hausdorff_null_of_two_p (hd : 3 ≤ d) {p : ℝ} (hp : 1 < p) {S : Set (Rd d)}
    (h : IsNull d 2 (ENNReal.ofReal p) S) : μH[(d : ℝ) - 2] S = 0 := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : 0 < p := by linarith
  set s : ℝ := (d : ℝ) - 2 with hsdef
  have hs : 0 < s := by rw [hsdef]; linarith
  obtain ⟨K, A, hK, hA, hpot⟩ := lintegral_potential_two_le_of_balls hd hp
  refine hausdorffMeasure_eq_zero_of_covers hs fun ε hε R hR => ?_
  set a : ℝ := 1 / (3 * (K.toReal + 1)) with hadef
  have ha0 : 0 < a := by positivity
  have hKa : K.toReal * a ≤ 1 / 3 := by
    have hK0 := ENNReal.toReal_nonneg (a := K)
    rw [hadef, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  set b : ℝ := 1 / (3 * (A.toReal + 1)) with hbdef
  have hb0 : 0 < b := by positivity
  have hAb : A.toReal * b ≤ 1 / 3 := by
    have hA0 := ENNReal.toReal_nonneg (a := A)
    rw [hbdef, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  set η0 : ℝ := a ^ p with hη0def
  have hη0 : 0 < η0 := by positivity
  set η : ℝ≥0∞ := ENNReal.ofReal η0 with hηdef
  have hηp : η ^ (1 / p) = ENNReal.ofReal a := by
    rw [hηdef, ENNReal.ofReal_rpow_of_nonneg hη0.le (by positivity), hη0def,
      ← Real.rpow_mul ha0.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  set m : ℝ := min (b ^ p) (min (η0 * (R / 5) ^ s) (η0 * ε / 5 ^ s)) with hmdef
  have hm0 : 0 < m := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hlt : besselCapacity d 2 (ENNReal.ofReal p) S < ENNReal.ofReal m := by
    rw [show besselCapacity d 2 (ENNReal.ofReal p) S = 0 from h]
    exact ENNReal.ofReal_pos.2 hm0
  obtain ⟨g, hg, hg0, hgS, hgm⟩ : ∃ g : Rd d → ℝ, Measurable g ∧ 0 ≤ g ∧
      (∀ x ∈ S, 1 ≤ BesselSpace.nonnegPotential d 2 g x) ∧
      eLpNorm g (ENNReal.ofReal p) volume ^ (ENNReal.ofReal p).toReal < ENNReal.ofReal m := by
    simp only [besselCapacity, iInf_lt_iff] at hlt
    obtain ⟨g, hg, hg0, hgS, hgm⟩ := hlt
    exact ⟨g, hg, hg0, hgS, hgm⟩
  rw [eLpNorm_rpow_eq (by rw [ENNReal.toReal_ofReal hp0.le]; exact hp0) hg,
    ENNReal.toReal_ofReal hp0.le] at hgm
  set F : Rd d → ℝ≥0∞ := fun y => ENNReal.ofReal (g y) ^ p with hF
  have hFeq : ∫⁻ y, ‖g y‖ₑ ^ p = ∫⁻ y, F y := by
    congr 1
    ext y
    rw [hF, Real.enorm_eq_ofReal (hg0 y)]
  rw [hFeq] at hgm
  have hfm : Measurable fun y => ENNReal.ofReal (g y) := ENNReal.measurable_ofReal.comp hg
  have hex : ∀ x, ∃ k : ℕ, x ∈ S → η * ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ s) <
      ∫⁻ y in Metric.closedBall x ((1 / 2 : ℝ) ^ k), F y := by
    intro x
    by_contra hcon
    push Not at hcon
    obtain ⟨hxS, -⟩ := hcon 0
    have h1 := hgS x hxS
    have h2 := hpot _ hfm x η fun k => (hcon k).2
    rw [BesselSpace.nonnegPotential, ite_eq_right two_ne_zero] at h1
    have hK' : K * η ^ (1 / p) ≤ ENNReal.ofReal (1 / 3) := by
      rw [hηp, ← ENNReal.ofReal_toReal hK, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal hKa
    have hA' : A * (∫⁻ y, F y) ^ (1 / p) ≤ ENNReal.ofReal (1 / 3) := by
      calc A * (∫⁻ y, F y) ^ (1 / p) ≤ A * ENNReal.ofReal (b ^ p) ^ (1 / p) := by
            gcongr
            exact hgm.le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
        _ = ENNReal.ofReal (A.toReal * b) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
              ← Real.rpow_mul hb0.le, mul_one_div_cancel hp0.ne', Real.rpow_one,
              ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hA]
        _ ≤ ENNReal.ofReal (1 / 3) := ENNReal.ofReal_le_ofReal hAb
    have h3 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 3 + 1 / 3) := by
      rw [ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact h1.trans (h2.trans (add_le_add hK' hA'))
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h3
    norm_num at h3
  choose k hk using hex
  set r : Rd d → ℝ := fun x => (1 / 2 : ℝ) ^ k x with hrdef
  have hr0 : ∀ x, 0 < r x := fun x => by positivity
  have hrR : ∀ x ∈ S, r x ≤ R / 5 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have h1 : η * ENNReal.ofReal (r x ^ s) < ∫⁻ y in Metric.closedBall x (r x), F y := hk x hx
    have h2 : ∫⁻ y in Metric.closedBall x (r x), F y ≤ ∫⁻ y, F y := setLIntegral_le_lintegral _ _
    have h3 : ENNReal.ofReal m ≤ η * ENNReal.ofReal (r x ^ s) := by
      rw [hηdef, ← ENNReal.ofReal_mul hη0.le]
      apply ENNReal.ofReal_le_ofReal
      calc m ≤ η0 * (R / 5) ^ s := (min_le_right _ _).trans (min_le_left _ _)
        _ ≤ η0 * r x ^ s := by gcongr
    exact absurd (h3.trans_lt (h1.trans_le (h2.trans hgm.le))) (lt_irrefl _)
  obtain ⟨u, huS, hu, hcov, hsum⟩ := exists_disjoint_cover (F := F) (r := r) (R := R) (s := s)
    (η := η) (fun x hx => ⟨hr0 x, (hrR x hx).trans (by linarith)⟩) (fun x hx => (hk x hx).le)
  refine ⟨u, fun x => 5 * r x, hu, fun x hx => ⟨by linarith [hr0 x],
    by linarith [hrR x (huS hx)]⟩, hcov, ?_⟩
  have hT : ∑' x : u, ENNReal.ofReal (r x ^ s) ≤ ENNReal.ofReal (m / η0) := by
    rw [ENNReal.ofReal_div_of_pos hη0, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 hη0).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hsum.trans hgm.le
  calc ∑' x : u, ENNReal.ofReal ((5 * r x) ^ s)
      = ENNReal.ofReal (5 ^ s) * ∑' x : u, ENNReal.ofReal (r x ^ s) := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        ext x
        rw [Real.mul_rpow (by norm_num) (hr0 x).le, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (5 ^ s) * ENNReal.ofReal (m / η0) := by gcongr
    _ = ENNReal.ofReal (5 ^ s * (m / η0)) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal ε := by
        apply ENNReal.ofReal_le_ofReal
        have hm : m ≤ η0 * ε / 5 ^ s := (min_le_right _ _).trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at hm
        rw [mul_div_assoc', div_le_iff₀ hη0]
        linarith

/-- **Subgoal** (Appendix C proof of Theorem 5.2, [AM71]). Inclusion of exceptional classes
[AM71, Thm. 1], as used in Appendix C:
for `p > 1`, every `(2, p)`-polar set is `(1, 2)`-polar. -/
theorem IsNull.one_two_of_two_p {p : ℝ} (hp : 1 < p) {S : Set (Rd d)}
    (h : IsNull d 2 (ENNReal.ofReal p) S) : IsNull d 1 2 S := by
  rcases le_or_gt d 2 with hd | hd
  · exact one_two_of_two_p_low hd hp h
  · exact isNull_one_two_of_hausdorff hd (hausdorff_null_of_two_p hd hp h)

end besselCapacity

end WeakPathwiseIto
