/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Bessel.BesselCapacity

/-!
# Finite-energy measures on compact sets of positive capacity

Step P2 of the polar-implies-null chain (`IsBrownianPolar.isNull_of_isBrownianPolar`): a compact
set `K` with `B_{1,2}(K) > 0` carries a nonzero finite measure of finite energy
`‖g_1 ⋆ μ‖_2² < ∞`.

Route (divergence of *route* only, not of statement; the paper proves nothing here): Adams–Hedberg
[AH96, Thm 2.2.7] derive this from the dual definition of capacity via the minimax theorem. We
instead reuse the Meyers equilibrium measures already formalized in `BesselCapacity.lean`
(`exists_equilibrium`, S4; `one_le_lintegral_besselKernel_of_ae`, S3; Prokhorov, S4a; lower
semicontinuity of the energy, S4b), on the compact neighbourhoods `K_n = cthickening (1/(n+1)) K`
of positive volume: the equilibrium measure `μ_n` of `K_n` has energy `W_n` with
`B_{1,2}(K) ≤ B_{1,2}(int K_n) ≤ W_n⁻¹` (P2.1), so the energies are bounded by `B_{1,2}(K)⁻¹`;
a weak limit lives on `⋂ K_n = K` and has energy `≤ B_{1,2}(K)⁻¹ < ∞`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace besselCapacity

variable {d : ℕ}

/-- **Subgoal** (P2.1a; the test-function step of S5, `besselCapacity_one_two_le_two_one`): if a
finite measure `μ` has energy `W ∈ (0, ∞)` and `g_1 ⋆ (g_1 ⋆ μ) ≥ W` a.e. on an open `G`, then
`B_{1,2}(G) ≤ W⁻¹`. Sketch: `h = W⁻¹ (g_1 ⋆ μ)` is finite a.e. (finite energy); S3 upgrades
`g_1 ⋆ h ≥ 1` from a.e. on `G` to everywhere on `G`, so `h` is admissible, and
`‖h‖_2² = W⁻² W = W⁻¹`. -/
theorem besselCapacity_le_inv_of_ae {G : Set (Rd d)} (hG : IsOpen G) {μ : Measure (Rd d)}
    [IsFiniteMeasure μ] {W : ℝ≥0∞} (hW0 : 0 < W) (hWt : W < ⊤)
    (hE : ∫⁻ z, measurePotential d 1 μ z ^ 2 = W)
    (hge : ∀ᵐ x, x ∈ G →
      W ≤ ∫⁻ z, ENNReal.ofReal (besselKernel d 1 (x - z)) * measurePotential d 1 μ z) :
    besselCapacity d 1 2 G ≤ W⁻¹ := by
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
    exact hx hxG
  -- so `h = g_1 ⋆ ν` tests `B_{1,2}(G)`, with `‖h‖_2² = W⁻¹`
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


/-- **Subgoal** (P2.1; S4 + P2.1a): a compact `L` of positive volume carries a probability
measure whose energy is at most `B_{1,2}(int L)⁻¹`. Sketch: take the equilibrium `(μ, W)` of
`L` (S4); `W ≤ g_1 ⋆ (g_1 ⋆ μ)` a.e. on `L ⊇ int L`, so P2.1a gives `B_{1,2}(int L) ≤ W⁻¹`, i.e.
`W ≤ B_{1,2}(int L)⁻¹`. -/
theorem exists_probabilityMeasure_energy_le {L : Set (Rd d)} (hL : IsCompact L)
    (hvol : 0 < volume L) :
    ∃ μ : Measure (Rd d), IsProbabilityMeasure μ ∧ μ Lᶜ = 0 ∧
      ∫⁻ z, measurePotential d 1 μ z ^ 2 ≤ (besselCapacity d 1 2 (interior L))⁻¹ := by
  obtain ⟨μ, W, hμP, hμL, hW0, hWt, hE, hge, -⟩ := exists_equilibrium one_pos hL hvol
  refine ⟨μ, hμP, hμL, ?_⟩
  have hcap := besselCapacity_le_inv_of_ae isOpen_interior hW0 hWt hE
    (hge.mono fun x hx hxi => hx (interior_subset hxi))
  rw [hE]
  exact ENNReal.le_inv_iff_le_inv.1 hcap


/-- **Subgoal** (P2.2a): a set of nonzero `B_{1,2}`-capacity is nonempty. Sketch:
`B_{1,2}(∅) = 0` (`besselCapacity_empty_two`). -/
theorem nonempty_of_besselCapacity_ne_zero {K : Set (Rd d)} (h : besselCapacity d 1 2 K ≠ 0) :
    K.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  exact h (isNull_empty_two 1)


/-- **Subgoal** (P2.2b): the closed `δ`-neighbourhood of a nonempty set has positive volume.
Sketch: it contains an open ball `B(x, δ)`, which has positive Lebesgue measure. -/
theorem volume_cthickening_pos {K : Set (Rd d)} (hK : K.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    0 < volume (Metric.cthickening δ K) := by
  obtain ⟨x, hx⟩ := hK
  exact (Metric.measure_ball_pos volume x hδ).trans_le (measure_mono
    ((Metric.ball_subset_thickening hx δ).trans (Metric.thickening_subset_cthickening δ K)))


/-- **Subgoal** (P2.2c): `K` lies in the interior of its closed `δ`-neighbourhood. Sketch:
`K ⊆ thickening δ K`, which is open and contained in `cthickening δ K`. -/
theorem subset_interior_cthickening (K : Set (Rd d)) {δ : ℝ} (hδ : 0 < δ) :
    K ⊆ interior (Metric.cthickening δ K) := by
  exact (Metric.self_subset_thickening hδ K).trans
    (interior_maximal (Metric.thickening_subset_cthickening δ K) Metric.isOpen_thickening)


/-- **Subgoal** (P2.2d): a closed set is the intersection of its closed `1/(n+1)`-neighbourhoods.
Sketch: `x` in every neighbourhood has `infDist x K ≤ 1/(n+1)` for all `n`, so
`infDist x K = 0` and `x ∈ closure K = K`. -/
theorem iInter_cthickening_eq {K : Set (Rd d)} (hK : IsClosed K) :
    ⋂ n : ℕ, Metric.cthickening (1 / ((n : ℝ) + 1)) K = K := by
  refine Subset.antisymm (fun x hx => ?_) (subset_iInter fun n => Metric.self_subset_cthickening K)
  rw [← hK.closure_eq, Metric.closure_eq_iInter_cthickening]
  refine mem_iInter₂.2 fun δ hδ => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  exact Metric.cthickening_mono hn.le K (mem_iInter.1 hx n)


/-- **Subgoal** (P2.3; P2.1, P2.2a–c): a compact `K` with `B_{1,2}(K) ≠ 0` carries, on each
neighbourhood `K_n = cthickening (1/(n+1)) K`, a probability measure of energy at most
`B_{1,2}(K)⁻¹`. Sketch: `K_n` is compact with positive volume (P2.2a, P2.2b); P2.1 gives `ν_n`
with energy `≤ B_{1,2}(int K_n)⁻¹ ≤ B_{1,2}(K)⁻¹`, as `K ⊆ int K_n` (P2.2c, monotonicity). -/
theorem exists_seq_energy_le {K : Set (Rd d)} (hK : IsCompact K)
    (hpos : besselCapacity d 1 2 K ≠ 0) :
    ∃ ν : ℕ → ProbabilityMeasure (Rd d),
      (∀ n, (ν n : Measure (Rd d)) (Metric.cthickening (1 / ((n : ℝ) + 1)) K)ᶜ = 0) ∧
      ∀ n, ∫⁻ z, measurePotential d 1 (ν n : Measure (Rd d)) z ^ 2 ≤
        (besselCapacity d 1 2 K)⁻¹ := by
  have hne := nonempty_of_besselCapacity_ne_zero hpos
  have hex : ∀ n : ℕ, ∃ μ : Measure (Rd d), IsProbabilityMeasure μ ∧
      μ (Metric.cthickening (1 / ((n : ℝ) + 1)) K)ᶜ = 0 ∧
      ∫⁻ z, measurePotential d 1 μ z ^ 2 ≤
        (besselCapacity d 1 2 (interior (Metric.cthickening (1 / ((n : ℝ) + 1)) K)))⁻¹ :=
    fun n => exists_probabilityMeasure_energy_le (hK.cthickening)
      (volume_cthickening_pos hne (by positivity))
  choose μ hμP hμK hμE using hex
  refine ⟨fun n => ⟨μ n, hμP n⟩, hμK, fun n => (hμE n).trans ?_⟩
  exact ENNReal.inv_le_inv.2 (mono (subset_interior_cthickening K (by positivity)))


/-- **Subgoal** (P2.4; portmanteau): a weak limit of probability measures eventually carried by a
closed set `F` is carried by `F`. Sketch: `Fᶜ` is open, so
`μ(Fᶜ) ≤ liminf ν_n(Fᶜ) = 0`. -/
theorem measure_compl_eq_zero_of_tendsto {F : Set (Rd d)} (hF : IsClosed F)
    {ν : ℕ → ProbabilityMeasure (Rd d)} {μ : ProbabilityMeasure (Rd d)}
    (h : Tendsto ν atTop (𝓝 μ)) (hν : ∀ᶠ n in atTop, (ν n : Measure (Rd d)) Fᶜ = 0) :
    (μ : Measure (Rd d)) Fᶜ = 0 := by
  have := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hF.isOpen_compl
  refine le_antisymm (this.trans_eq ?_) (zero_le)
  rw [Filter.liminf_congr (v := fun _ => (0 : ℝ≥0∞)) hν]
  exact liminf_const 0


/-- **Subgoal** (P2.5; S4a, P2.4, P2.2d): probability measures carried by the shrinking
neighbourhoods `K_n` of a compact `K` have a weakly convergent subsequence whose limit is
carried by `K`. Sketch: all `ν_n` live on the compact `K_0`, so S4a gives a convergent
subsequence; for each `m` the tail is carried by the closed `K_m`, so the limit is (P2.4); and
`⋂ K_m = K` (P2.2d). -/
theorem exists_tendsto_of_cthickening {K : Set (Rd d)} (hK : IsCompact K)
    {ν : ℕ → ProbabilityMeasure (Rd d)}
    (hν : ∀ n, (ν n : Measure (Rd d)) (Metric.cthickening (1 / ((n : ℝ) + 1)) K)ᶜ = 0) :
    ∃ (μ : ProbabilityMeasure (Rd d)) (φ : ℕ → ℕ), (μ : Measure (Rd d)) Kᶜ = 0 ∧
      StrictMono φ ∧ Tendsto (fun n => ν (φ n)) atTop (𝓝 μ) := by
  have hmono : ∀ {m n : ℕ}, m ≤ n → Metric.cthickening (1 / ((n : ℝ) + 1)) K ⊆
      Metric.cthickening (1 / ((m : ℝ) + 1)) K := fun hmn =>
    Metric.cthickening_mono (one_div_le_one_div_of_le (by positivity) (by
      have : (_ : ℝ) ≤ _ := Nat.cast_le.2 hmn; linarith)) K
  have h0 : ∀ n, (ν n : Measure (Rd d)) (Metric.cthickening 1 K)ᶜ = 0 := fun n =>
    measure_mono_null (compl_subset_compl.2 (by simpa using hmono (Nat.zero_le n))) (hν n)
  obtain ⟨μ, φ, -, hφ, hlim⟩ :=
    exists_tendsto_probabilityMeasure_of_isCompact (hK.cthickening (r := 1)) ν h0
  refine ⟨μ, φ, ?_, hφ, hlim⟩
  have hKc : Kᶜ = ⋃ m : ℕ, (Metric.cthickening (1 / ((m : ℝ) + 1)) K)ᶜ := by
    rw [← compl_iInter, iInter_cthickening_eq hK.isClosed]
  rw [hKc]
  refine measure_iUnion_null fun m => measure_compl_eq_zero_of_tendsto
    Metric.isClosed_cthickening hlim ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  exact measure_mono_null (compl_subset_compl.2 (hmono (hn.trans (hφ.id_le n)))) (hν (φ n))


/-- **Subgoal** (P2.6; S4b): a weak limit of probability measures of energy `≤ C` has energy
`≤ C`. Sketch: the energy is weakly lower semicontinuous (S4b), and `liminf ≤ C`. -/
theorem energy_le_of_tendsto {ν : ℕ → ProbabilityMeasure (Rd d)} {μ : ProbabilityMeasure (Rd d)}
    (h : Tendsto ν atTop (𝓝 μ)) {C : ℝ≥0∞}
    (hC : ∀ n, ∫⁻ z, measurePotential d 1 (ν n : Measure (Rd d)) z ^ 2 ≤ C) :
    ∫⁻ z, measurePotential d 1 (μ : Measure (Rd d)) z ^ 2 ≤ C := by
  exact (energy_le_liminf one_pos h).trans (liminf_le_of_frequently_le' (Frequently.of_forall hC))


end besselCapacity

end WeakPathwiseIto
