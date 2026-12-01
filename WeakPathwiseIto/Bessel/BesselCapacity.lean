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
    (hm : Measurable h) (h0 : 0 ≤ h) :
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

/-- **Subgoal** ([AM71], `(2,1)`-null sets are `𝓗^{d-2}`-null for `d ≥ 3`: for `p = 1` the
capacity `B_{2,1}` is comparable to the Hausdorff content `𝓗^{d-2}_∞`). -/
theorem hausdorff_null_of_two_one (hd : 3 ≤ d) {S : Set (Rd d)} (h : IsNull d 2 1 S) :
    μH[(d : ℝ) - 2] S = 0 := by
  sorry

/-- **Subgoal** ([AM71], `(2,p)`-null sets, `p > 1`, are `𝓗^s`-null for every `s > d - 2p`, in
particular `𝓗^{d-2}`-null for `d ≥ 3`). -/
theorem hausdorff_null_of_two_p (hd : 3 ≤ d) {p : ℝ} (hp : 1 < p) {S : Set (Rd d)}
    (h : IsNull d 2 (ENNReal.ofReal p) S) : μH[(d : ℝ) - 2] S = 0 := by
  sorry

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

/-- **Subgoal** ([AM71] in dimension 2, L4.2: the case `p = 1` of the capacity / Hausdorff content
comparison: a `(2,1)`-null set of `ℝ²` has zero Hausdorff content for the gauge
`1/g_2(r) ~ (log(1/r))⁻¹`, i.e. it has countable covers by balls of radii `r_n ≤ 1/2` with
`∑ (log(1/r_n))⁻¹` arbitrarily small). -/
theorem exists_cover_log_of_isNull_two_one {S : Set (Rd 2)} (h : IsNull 2 2 1 S) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (c : ℕ → Rd 2) (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n ≤ 1 / 2) ∧
      S ⊆ ⋃ n, Metric.closedBall (c n) (r n) ∧
      ∑' n, ENNReal.ofReal (Real.log (r n)⁻¹)⁻¹ < ENNReal.ofReal ε := by
  sorry

/-- **Subgoal** ([AM71] in dimension 2, L4.3: `g_1(z) ≥ c₀/|z|` for `0 < |z| ≤ 2` in `ℝ²`). -/
theorem besselKernel_one_ge_inv : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ z : Rd 2, z ≠ 0 → ‖z‖ ≤ 2 → c₀ / ‖z‖ ≤ besselKernel 2 1 z := by
  set K : ℝ := ((4 * Real.pi) ^ ((1 : ℝ) / 2) * Real.Gamma ((1 : ℝ) / 2))⁻¹ *
    Real.pi ^ (((1 : ℝ) - ((2 : ℕ) : ℝ)) / 2) with hK_def
  have hK : 0 < K := mul_pos (inv_pos.2 (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.Gamma_pos_of_pos (by norm_num)))) (Real.rpow_pos_of_pos Real.pi_pos _)
  refine ⟨K * (Real.exp (-3) / 2), by positivity, fun z hz hz2 => ?_⟩
  have hm := besselKernel.mul_eq_integral (d := 2) (α := 1) hz
  have e1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [e1, Real.rpow_one] at hm
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  set r := ‖z‖ with hr_def
  set F : ℝ → ℝ := fun u => Real.exp (-u) * Real.exp (-r ^ 2 / (4 * u)) *
    u ^ ((1 : ℝ) / 2 - 1) with hF
  have hFnn : ∀ u, 0 < u → 0 ≤ F u := fun u hu => by
    simp only [hF]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hu.le _)
  have hInt : IntegrableOn F (Ioi 0) := by
    refine Integrable.mono' (Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num))
      (show Measurable F by simp only [hF]; fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (0 : ℝ) < u := hu
    rw [Real.norm_of_nonneg (hFnn u hu')]
    simp only [hF]
    have h1 : Real.exp (-r ^ 2 / (4 * u)) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
    have h2 := Real.rpow_nonneg hu'.le ((1 : ℝ) / 2 - 1)
    have h3 := (Real.exp_pos (-u)).le
    calc Real.exp (-u) * Real.exp (-r ^ 2 / (4 * u)) * u ^ ((1 : ℝ) / 2 - 1)
        ≤ Real.exp (-u) * 1 * u ^ ((1 : ℝ) / 2 - 1) := by gcongr
      _ = Real.exp (-u) * u ^ ((1 : ℝ) / 2 - 1) := by ring
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun u hu => lt_of_lt_of_le one_pos hu.1
  have hlow : ∀ u ∈ Icc (1 : ℝ) 2, Real.exp (-3) / 2 ≤ F u := by
    intro u hu
    have hu0 : 0 < u := hsub hu
    simp only [hF]
    have h1 : Real.exp (-2) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith [hu.2])
    have h2 : Real.exp (-1) ≤ Real.exp (-r ^ 2 / (4 * u)) := by
      apply Real.exp_le_exp.2
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
      nlinarith [hu.1, norm_nonneg z]
    have h3 : (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) ≤ u ^ ((1 : ℝ) / 2 - 1) :=
      Real.rpow_le_rpow_of_nonpos hu0 hu.2 (by norm_num)
    have h4 : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
        (show (-1 : ℝ) ≤ 1 / 2 - 1 by norm_num)
      rw [Real.rpow_neg_one] at this
      linarith
    have h5 : Real.exp (-3) = Real.exp (-2) * Real.exp (-1) := by
      rw [← Real.exp_add]; norm_num
    rw [h5]
    calc Real.exp (-2) * Real.exp (-1) / 2 = Real.exp (-2) * Real.exp (-1) * (1 / 2) := by ring
      _ ≤ Real.exp (-u) * Real.exp (-r ^ 2 / (4 * u)) * u ^ ((1 : ℝ) / 2 - 1) := by
        gcongr
        exact h4.trans h3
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
  have hm' : r * besselKernel 2 1 z = K * ∫ u in Ioi 0, F u := by rw [hm, hK_def]
  have hKI := mul_le_mul_of_nonneg_left hI hK.le
  rw [div_le_iff₀ hr]
  linarith [hm', hKI]

/-- **Subgoal** ([AM71] in dimension 2, L4.4: small balls have `(1,2)`-capacity
`≲ (log(1/r))⁻¹`, tested with `h = (π c₀ log(1/r))⁻¹ |y - c|⁻¹ 1_{r ≤ |y - c| ≤ 1}`). -/
theorem besselCapacity_closedBall_le_log : ∃ C : ℝ, 0 < C ∧
    ∀ (c : Rd 2) (r : ℝ), 0 < r → r ≤ 1 / 2 →
      besselCapacity 2 1 2 (Metric.closedBall c r) ≤ ENNReal.ofReal (C * (Real.log r⁻¹)⁻¹) := by
  obtain ⟨c₀, hc₀, hg⟩ := besselKernel_one_ge_inv
  refine ⟨2 / (Real.pi * c₀ ^ 2), by positivity, fun c r hr hr2 => ?_⟩
  have hr1 : r < 1 := by linarith
  set L : ℝ := Real.log r⁻¹ with hLdef
  have hL : 0 < L := Real.log_pos ((one_lt_inv₀ hr).2 hr1)
  set A : ℝ := (c₀ * Real.pi * L)⁻¹ with hAdef
  have hA : 0 < A := by positivity
  -- the annulus integral `∫_{r < |w| ≤ 1} |w|⁻² dw = 2π log(1/r)`
  have hJ : ∫ w : Rd 2, (Ioc r 1).indicator (fun s : ℝ => s⁻¹ ^ 2) ‖w‖ =
      2 * Real.pi * L := by
      rw [integral_fun_norm_addHaar volume (fun s : ℝ => (Ioc r 1).indicator (fun s => s⁻¹ ^ 2) s)]
      have hdim : Module.finrank ℝ (Rd 2) = 2 := finrank_euclideanSpace_fin
      have hball : volume.real (Metric.ball (0 : Rd 2) 1) = Real.pi := by
        simp [Measure.real, Real.pi_pos.le]
      have hI : ∫ y in Ioi (0 : ℝ), y ^ (2 - 1) • (Ioc r 1).indicator (fun s : ℝ => s⁻¹ ^ 2) y =
          Real.log r⁻¹ := by
        have : (fun y : ℝ => y ^ (2 - 1) • (Ioc r 1).indicator (fun s : ℝ => s⁻¹ ^ 2) y) =
            (Ioc r 1).indicator (fun s : ℝ => s⁻¹) := by
          funext y
          by_cases hy : y ∈ Ioc r 1
          · have hy0 : y ≠ 0 := (hr.trans hy.1).ne'
            simp [indicator_of_mem hy]; field_simp
          · simp [indicator_of_notMem hy]
        rw [this, setIntegral_indicator measurableSet_Ioc,
          inter_eq_right.2 fun y (hy : y ∈ Ioc r 1) => mem_Ioi.2 (hr.trans hy.1),
          ← intervalIntegral.integral_of_le hr1.le,
          integral_inv_of_pos hr one_pos, one_div]
      rw [hdim, hball, hI]
      simp; rw [hLdef, Real.log_inv]; ring
  set ψ : ℝ → ℝ := (Ioc r 1).indicator (fun s : ℝ => s⁻¹ ^ 2) with hψdef
  set h : Rd 2 → ℝ := fun y => A * (Ioc r 1).indicator (fun s : ℝ => s⁻¹) ‖y - c‖ with hhdef
  have hψm : Measurable ψ := (by fun_prop : Measurable fun s : ℝ => s⁻¹ ^ 2).indicator
    measurableSet_Ioc
  have hψ0 : ∀ s, 0 ≤ ψ s := fun s => indicator_nonneg (fun _ _ => by positivity) s
  have hψI : Integrable (fun w : Rd 2 => ψ ‖w‖) volume := by
    have hsupp : Function.support (fun w : Rd 2 => ψ ‖w‖) ⊆ Metric.closedBall 0 1 := by
      intro w hw
      by_contra hc
      apply hw
      have : ‖w‖ ∉ Ioc r 1 := fun h' => hc (by simpa using h'.2)
      simp [hψdef, indicator_of_notMem this]
    rw [← integrableOn_iff_integrable_of_support_subset hsupp]
    refine Measure.integrableOn_of_bounded (M := r⁻¹ ^ 2) measure_closedBall_lt_top.ne
      (hψm.comp measurable_norm).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    by_cases hw : ‖w‖ ∈ Ioc r 1
    · have hw0 : 0 < ‖w‖ := hr.trans hw.1
      simp only [hψdef, indicator_of_mem hw, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      gcongr
      exact hw.1.le
    · simp [hψdef, indicator_of_notMem hw]; positivity
  have hJc : ∫⁻ y, ENNReal.ofReal (ψ ‖y - c‖) = ENNReal.ofReal (2 * Real.pi * L) := by
    rw [lintegral_sub_right_eq_self (fun w : Rd 2 => ENNReal.ofReal (ψ ‖w‖)) c, ← hJ,
      ofReal_integral_eq_lintegral_ofReal hψI (ae_of_all _ fun w => hψ0 _)]
  have hm : Measurable h := measurable_const.mul
    (((by fun_prop : Measurable fun s : ℝ => s⁻¹).indicator measurableSet_Ioc).comp
      (measurable_norm.comp (measurable_id.sub_const c)))
  have h0 : 0 ≤ h := fun y => mul_nonneg hA.le
    (indicator_nonneg (fun s (hs : s ∈ Ioc r 1) => inv_nonneg.2 (hr.le.trans hs.1.le)) _)
  have hS : ∀ x ∈ Metric.closedBall c r, 1 ≤ BesselSpace.nonnegPotential 2 1 h x := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    unfold BesselSpace.nonnegPotential
    simp only [one_ne_zero, ↓reduceIte]
    have ha : 0 ≤ c₀ * A / 2 := by positivity
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (c₀ * A / 2) * ENNReal.ofReal (2 * Real.pi * L) := by
          rw [← ENNReal.ofReal_mul ha, hAdef]
          rw [show c₀ * (c₀ * Real.pi * L)⁻¹ / 2 * (2 * Real.pi * L) = 1 by
            field_simp]
          simp
      _ = ∫⁻ y, ENNReal.ofReal (c₀ * A / 2 * ψ ‖y - c‖) := by
          rw [← hJc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; funext y; rw [ENNReal.ofReal_mul ha]
      _ ≤ _ := lintegral_mono fun y => ?_
    rw [mul_comm (ENNReal.ofReal _), ← ENNReal.ofReal_mul (h0 y)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hy : ‖y - c‖ ∈ Ioc r 1
    · set s := ‖y - c‖ with hsdef
      have hs0 : 0 < s := hr.trans hy.1
      have hxy : ‖x - y‖ ≤ 2 * s := by
        have := norm_sub_le_norm_sub_add_norm_sub x c y
        rw [norm_sub_rev c y] at this; linarith [hy.1]
      have hxy0 : 0 < ‖x - y‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub y x c
        rw [norm_sub_rev y x] at this; linarith [hy.1]
      have hne : x - y ≠ 0 := norm_pos_iff.1 hxy0
      have hhy : h y = A * s⁻¹ := by simp [hhdef, ← hsdef, indicator_of_mem hy]
      simp only [hψdef, indicator_of_mem hy, hhy]
      calc c₀ * A / 2 * s⁻¹ ^ 2 = c₀ / (2 * s) * (A * s⁻¹) := by field_simp
        _ ≤ c₀ / ‖x - y‖ * (A * s⁻¹) := by gcongr
        _ ≤ besselKernel 2 1 (x - y) * (A * s⁻¹) := by
            gcongr; exact hg _ hne (by linarith [hy.2])
        _ = A * s⁻¹ * besselKernel 2 1 (x - y) := mul_comm _ _
    · simp [hψdef, hhdef, indicator_of_notMem hy]
  refine (iInf_le_of_le h (iInf_le_of_le hm (iInf_le_of_le h0 (iInf_le_of_le hS ?_))))
  refine le_of_eq ?_
  have hp : eLpNorm h 2 volume ^ (2 : ℝ≥0∞).toReal = ∫⁻ y, ‖h y‖ₑ ^ (2 : ℝ) := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := 2) two_ne_zero
      hm.aestronglyMeasurable
  rw [hp]
  have hpt : ∀ y, ‖h y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (A ^ 2) * ENNReal.ofReal (ψ ‖y - c‖) := by
    intro y
    rw [Real.enorm_of_nonneg (h0 y), ENNReal.ofReal_rpow_of_nonneg (h0 y) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_two]
    by_cases hy : ‖y - c‖ ∈ Ioc r 1
    · simp [hhdef, hψdef, indicator_of_mem hy]; ring
    · simp [hhdef, hψdef, indicator_of_notMem hy]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hJc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [hAdef]
  field_simp

/-- **Subgoal** ([AM71] in dimension 2, L4: `(2,1)`-null sets are `(1,2)`-null; both classes are
governed by the logarithmic kernel `g_2 ~ log(1/|x|)`: cover by balls (L4.2), bound each ball
(L4.4), and sum by countable subadditivity). -/
theorem one_two_of_two_one_dim_two {S : Set (Rd 2)} (h : IsNull 2 2 1 S) : IsNull 2 1 2 S := by
  obtain ⟨C, hC0, hC⟩ := besselCapacity_closedBall_le_log
  show besselCapacity 2 1 2 S = 0
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  obtain ⟨c, r, hr, hS, hsum⟩ :=
    exists_cover_log_of_isNull_two_one h (ε := (ε : ℝ) / C) (by positivity)
  calc besselCapacity 2 1 2 S ≤ besselCapacity 2 1 2 (⋃ n, Metric.closedBall (c n) (r n)) :=
        mono hS
    _ ≤ ∑' n, besselCapacity 2 1 2 (Metric.closedBall (c n) (r n)) := iUnion_le _ _ _
    _ ≤ ∑' n, ENNReal.ofReal C * ENNReal.ofReal (Real.log (r n)⁻¹)⁻¹ :=
        ENNReal.tsum_le_tsum fun n =>
          (hC _ _ (hr n).1 (hr n).2).trans (ENNReal.ofReal_mul hC0.le).le
    _ = ENNReal.ofReal C * ∑' n, ENNReal.ofReal (Real.log (r n)⁻¹)⁻¹ := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal ((ε : ℝ) / C) := by gcongr
    _ = ε := by
        rw [← ENNReal.ofReal_mul hC0.le, mul_div_cancel₀ _ hC0.ne', ENNReal.ofReal_coe_nnreal]

/-- **Subgoal** ([AM71] in dimensions `d ≤ 2`, `(2,1)` case: for `d ≤ 1` only `∅` is
`(2,1)`-null (`g_2` is bounded); for `d = 2` both classes are governed by the logarithmic
kernel `g_2 ~ log(1/|x|)`). -/
theorem one_two_of_two_one_low (hd : d ≤ 2) {S : Set (Rd d)} (h : IsNull d 2 1 S) :
    IsNull d 1 2 S := by
  rcases Nat.lt_or_ge d 2 with h1 | h2
  · rw [eq_empty_of_isNull_two_one_low (by omega) h]
    exact isNull_empty_two 1
  · obtain rfl : d = 2 := by omega
    exact one_two_of_two_one_dim_two h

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

/-- **Subgoal** (Lemma B.1 proof, [AM71]). Inclusion of exceptional classes [AM71, Thm. 1], as used
in Lemma B.1:
every `(2, 1)`-polar set is `(1, 2)`-polar. -/
theorem IsNull.one_two_of_two_one {S : Set (Rd d)} (h : IsNull d 2 1 S) : IsNull d 1 2 S := by
  have := @hausdorff_null_of_two_one
  have := @isNull_one_two_of_hausdorff
  have := @one_two_of_two_one_low
  sorry

/-- **Subgoal** (Appendix C proof of Theorem 5.2, [AM71]). Inclusion of exceptional classes
[AM71, Thm. 1], as used in Appendix C:
for `p > 1`, every `(2, p)`-polar set is `(1, 2)`-polar. -/
theorem IsNull.one_two_of_two_p {p : ℝ} (hp : 1 < p) {S : Set (Rd d)}
    (h : IsNull d 2 (ENNReal.ofReal p) S) : IsNull d 1 2 S := by
  have := @hausdorff_null_of_two_p
  have := @isNull_one_two_of_hausdorff
  have := @one_two_of_two_p_low
  sorry

end besselCapacity

end WeakPathwiseIto
