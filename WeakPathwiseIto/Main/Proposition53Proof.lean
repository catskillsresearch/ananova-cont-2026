/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Main.Proposition53Steps
public import WeakPathwiseIto.Main.ItoL2Theory
public import WeakPathwiseIto.Main.IsLocalItoIntegral
public import WeakPathwiseIto.Main.ItoRiemannSum
public import WeakPathwiseIto.Main.GeometricMeshDecay
public import WeakPathwiseIto.Main.PartitionEta
public import WeakPathwiseIto.Appendix.LemmaB1
public import WeakPathwiseIto.Appendix.HeatKernel
public import WeakPathwiseIto.Sobolev.MemWLoc
public import WeakPathwiseIto.Sobolev.IsWeakGradient
public import WeakPathwiseIto.Main.Theorem51Steps
public import WeakPathwiseIto.Smooth.FollmerIntegral
public import WeakPathwiseIto.Main.Theorem52PathSteps

/-! # Proof of Proposition 5.3, following the paper step by step

* **P53.C** (subsequence and polar set): the deterministic subsequence with
  `∑_m ‖∇F_m - ∇F‖²_{L²(B_R)} < ∞` for every `R`; `H_R`, `G_R ∈ L¹`; the polar sets `E_R^1`,
  `E_R^2` from Lemma B.1; `E E∫_0^{T∧τ_R}|∇F(B)|² < ∞`; existence of the local integral `J`.
* **P53.D** (Riemann sums): `S_n^m` is the elementary integral of `∇F_m(B(η_n))`; BDG (`p = 2`);
  `E sup|S_n^m - J_m|² ≤ C_{d,T} ‖∇²F_m‖²_∞ |π_n|`; `∑_n |π_n| < ∞` (Assumption 2); Tonelli;
  `sup|D_m^R| → 0` a.s. via `H_R`; `τ_R > T` for some `R`.
* **P53.E**: assembly (`proposition_5_3`).

Further stubs of C and D are added as their statements are fixed. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace proposition_5_3

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (P53.C, deterministic subsequence): if `g_m → G` in `L²_loc`, a subsequence
satisfies `∑_m ‖g_m - G‖²_{L²(B_R)} < ∞` for every integer `R ≥ 1` (chosen inductively with
`‖g_m - G‖²_{L²(B_j)} ≤ 2^{-m}`, `1 ≤ j ≤ m`). Convergence in `L²_loc` includes that each
`‖g_m - G‖_{L²(B_R)}` is finite (`hfin`; in the paper `g_m = ∇F_m` with `F_m` smooth and
`G = ∇F ∈ L²_loc`); without it the statement fails. -/
theorem exists_subseq_summable_L2_ball (g : ℕ → Rd d → Rd d) (G : Rd d → Rd d)
    (hfin : ∀ (m R : ℕ), ∫⁻ y in Metric.ball (0 : Rd d) R, ‖g m y - G y‖ₑ ^ 2 < ∞)
    (h : ∀ R : ℕ, Tendsto (fun m => ∫⁻ y in Metric.ball (0 : Rd d) R, ‖g m y - G y‖ₑ ^ 2)
      atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ R : ℕ, 1 ≤ R →
      ∑' m, ∫⁻ y in Metric.ball (0 : Rd d) R, ‖g (φ m) y - G y‖ₑ ^ 2 < ∞ := by
  classical
  obtain ⟨φ, hφ, hP⟩ := Filter.extraction_forall_of_eventually
    (P := fun n k => ∫⁻ y in Metric.ball (0 : Rd d) n, ‖g k y - G y‖ₑ ^ 2 ≤ (1 / 2 : ℝ≥0∞) ^ n)
    fun n => h n (Iic_mem_nhds (ENNReal.pow_pos (by norm_num) n))
  refine ⟨φ, hφ, fun R _ => ?_⟩
  have hle : ∀ m, ∫⁻ y in Metric.ball (0 : Rd d) R, ‖g (φ m) y - G y‖ₑ ^ 2 ≤
      (if m < R then ∫⁻ y in Metric.ball (0 : Rd d) R, ‖g (φ m) y - G y‖ₑ ^ 2 else 0) +
        (1 / 2 : ℝ≥0∞) ^ m := by
    intro m
    split_ifs with hm
    · exact le_self_add
    · rw [zero_add]
      exact (lintegral_mono_set (Metric.ball_subset_ball (by exact_mod_cast not_lt.1 hm))).trans
        (hP m)
  refine (ENNReal.tsum_le_tsum hle).trans_lt ?_
  rw [ENNReal.tsum_add]
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · rw [tsum_eq_sum (s := Finset.range R) fun m hm => by simp_all]
    exact ENNReal.sum_lt_top.2 fun m _ => by
      split_ifs
      exacts [hfin _ _, ENNReal.zero_lt_top]
  · rw [ENNReal.tsum_geometric]
    norm_num

/-- **Subgoal** (P53.D, Assumption 2 ⇒ summable mesh): `∑_n |π_n| < ∞` (eq. (30)). -/
theorem summable_mesh {π : ℕ → Partition T} (hT : 0 < T) (h2 : GeometricMeshDecay π) :
    Summable fun n => (π n).mesh :=
  (summable_nat_add_iff 1).1 (h2.summable_mesh hT)

/-- **Subgoal** (P53.D, Burkholder–Davis–Gundy inequality, `p = 2`): there is a universal constant
`C` such that for every `L²` stochastic integral process `I(t) = ∫_0^t H dB`, `t ∈ [0, T]`, with
continuous paths, `E sup_{t ≤ T} |I(t)|² ≤ C E ∫_0^T |H(s)|² ds`. -/
theorem bdg_two : ∃ C : ℝ≥0, ∀ (x : Rd d) (H : ℝ → CanonicalWienerSpace d T → Rd d)
    (I : ℝ → CanonicalWienerSpace d T → ℝ),
    (∀ t ∈ Icc 0 T, IsL2ItoIntegral x H t (I t)) →
    (∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ContinuousOn (fun t => I t ω) (Icc 0 T)) →
    ∫⁻ ω, (⨆ t ∈ Icc 0 T, ‖I t ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x ≤
      C * ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖H u ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x := by
  refine ⟨4, fun x H I hI hc => ?_⟩
  simpa using itoL2.lintegral_sup_sq_le x hI hc

/-- **Subgoal** (P53.D, Tonelli step): if `∑_n E X_n < ∞` for nonnegative `X_n`, then
`∑_n X_n < ∞` almost surely, hence `X_n → 0` almost surely. -/
theorem ae_tendsto_zero_of_tsum_lintegral_lt_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ n, AEMeasurable (X n) μ) (h : ∑' n, ∫⁻ ω, X n ω ∂μ < ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 0) := by
  have hsum : ∫⁻ ω, ∑' n, X n ω ∂μ < ∞ := by rwa [lintegral_tsum hX]
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hX) hsum.ne] with ω hω
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne

/-- **Subgoal** (P53.D, `τ_R > T` for some `R`): Brownian paths are bounded on `[0, T]`, so every
path has `τ_R = ∞` for some integer `R ≥ 1`. -/
theorem exists_exitTime_eq_top (ω : CanonicalWienerSpace d T) :
    ∃ R : ℕ, 1 ≤ R ∧ CanonicalWienerSpace.exitTime R ω = ⊤ := by
  refine ⟨⌈‖ω‖⌉₊ + 1, by omega, ?_⟩
  unfold CanonicalWienerSpace.exitTime
  refine iInf_eq_top.2 fun t => iInf_eq_top.2 fun h => absurd h (not_le.2 ?_)
  have hB : ‖CanonicalWienerSpace.B (t : ℝ) ω‖ ≤ ‖ω‖ := by
    unfold CanonicalWienerSpace.B
    split_ifs with ht
    · exact ω.norm_coe_le_norm _
    · simp
  push_cast
  linarith [Nat.le_ceil ‖ω‖]

/-- **Subgoal** (P53.C, `H_R ∈ L¹`): for Borel `g_m`, `G` with
`∑_m ‖g_m - G‖²_{L²(B_R)} < ∞`, the function `H_R := 1_{B_R} ∑_m |g_m - G|²` has finite
integral (Tonelli). The paper takes `g_m = ∇F_m`, `G` a finite-valued Borel representative
of `∇F`. -/
theorem lintegral_HR_lt_top (g : ℕ → Rd d → Rd d) (G : Rd d → Rd d) (hg : ∀ m, Measurable (g m))
    (hG : Measurable G) (R : ℕ)
    (h : ∑' m, ∫⁻ y in Metric.ball (0 : Rd d) R, ‖g m y - G y‖ₑ ^ 2 < ∞) :
    ∫⁻ y in Metric.ball (0 : Rd d) R, ∑' m, ‖g m y - G y‖ₑ ^ 2 < ∞ := by
  have hm : ∀ m, AEMeasurable (fun y => ‖g m y - G y‖ₑ ^ 2)
      ((volume : Measure (Rd d)).restrict (Metric.ball 0 R)) := fun m =>
    (((hg m).sub hG).enorm.pow_const 2).aemeasurable
  rw [lintegral_tsum hm]
  exact h

/-- **Subgoal** (P53.C, `G_R ∈ L¹`): since `∇F ∈ L²_loc` (`F ∈ W^{1,2}_loc`),
`G_R := 1_{B_R} |∇F|²` has finite integral. -/
theorem lintegral_GR_lt_top {F : Rd d → ℝ} (hFloc : MemWLoc 1 2 F) {G : Rd d → Rd d}
    (hG : IsWeakGradient F G) (R : ℕ) :
    ∫⁻ y in Metric.ball (0 : Rd d) R, ‖G y‖ₑ ^ 2 < ∞ := by
  classical
  have hord : ∀ i : Fin d, IsWeakDerivative.order (Pi.single i 1 : Fin d → ℕ) ≤ 1 := fun i => by
    simp [IsWeakDerivative.order]
  choose g hg hgL using fun i => hFloc.2 _ (hord i)
  have hK := isCompact_closedBall (0 : Rd d) R
  have hsub : (volume : Measure (Rd d)).restrict (Metric.ball 0 R) ≤
      volume.restrict (Metric.closedBall 0 R) :=
    Measure.restrict_mono Metric.ball_subset_closedBall le_rfl
  have hmem : MemLp (fun y => ∑ i, g i y • Rd.basisVec i) 2
      ((volume : Measure (Rd d)).restrict (Metric.ball 0 R)) :=
    memLp_finsetSum _ fun i _ =>
      ((hgL i _ hK).mono_measure hsub).smul (memLp_top_const (Rd.basisVec i)) (r := 2)
  have hae : (fun y => ∑ i, g i y • Rd.basisVec i) =ᵐ[(volume : Measure (Rd d)).restrict
      (Metric.ball 0 R)] G := by
    have := ae_all_iff.2 fun i => theorem_5_1.isWeakDerivative_ae_unique (hg i) (hG i)
    filter_upwards [ae_restrict_of_ae this] with y hy
    ext j
    simp [hy, Rd.coord, Rd.basisVec, EuclideanSpace.inner_single_right, Pi.single_apply]
  have hG2 := ((hmem.ae_eq hae).integrable_norm_pow (p := 2) two_ne_zero).hasFiniteIntegral
  simpa [HasFiniteIntegral, enorm_pow] using hG2

/-- **Subgoal** (P53.C, finite integral gives a.e. finiteness and an integrable real part): an
`ℝ≥0∞`-valued measurable `f` with `∫⁻ f < ∞` is finite a.e. and `f.toReal` is integrable (so that
Lemma B.1, stated for real `h ∈ L¹`, applies to `H_R` and `G_R`). -/
theorem integrable_toReal_of_lintegral_lt_top {f : Rd d → ℝ≥0∞} (hf : Measurable f)
    (h : ∫⁻ x, f x < ∞) :
    Integrable (fun x => (f x).toReal) ∧ ∀ᵐ x, f x < ∞ := by
  exact ⟨integrable_toReal_of_lintegral_ne_top hf.aemeasurable h.ne, ae_lt_top hf h.ne⟩

/-- **Subgoal** (P53.C, weighted integrals of an a.e.-finite `f` agree with those of
`|f.toReal|`): `∫ f w = ∫ |f.toReal| w`. -/
theorem lintegral_mul_eq_toReal {f : Rd d → ℝ≥0∞} (hf : ∀ᵐ x, f x < ∞) (w : Rd d → ℝ≥0∞) :
    ∫⁻ x, f x * w x = ∫⁻ x, ‖(f x).toReal‖ₑ * w x := by
  refine lintegral_congr_ae (hf.mono fun x hx => ?_)
  show f x * w x = ‖(f x).toReal‖ₑ * w x
  rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]

/-- **Subgoal** (P53.C, E1.a, Lemma B.1 for one `ℝ≥0∞`-valued function): a measurable
`f : ℝ^d → [0, ∞]` with `∫ f < ∞` has a Brownian-polar set `E` with
`∫ f(x) ν(|x - x₀|) dx < ∞` for `x₀ ∉ E` (Lemma B.1 applied to `f.toReal`). -/
theorem exists_polar_of_lintegral_lt_top {f : Rd d → ℝ≥0∞} (hf : Measurable f)
    (hfi : ∫⁻ x, f x < ∞) : ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x₀ ∉ E,
      ∫⁻ x, f x * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) < ∞ := by
  obtain ⟨hi, hae⟩ := integrable_toReal_of_lintegral_lt_top hf hfi
  obtain ⟨E, hE, hb⟩ := lemma_B_1.proof T hi
  exact ⟨E, hE, fun x₀ hx₀ => by rw [lintegral_mul_eq_toReal hae]; exact hb x₀ hx₀⟩

/-- **Subgoal** (P53.C, E1.b): the empty set is Brownian-polar. -/
theorem isBrownianPolar_empty : IsBrownianPolar d T (∅ : Set (Rd d)) := by
  intro x
  simp

/-- **Subgoal** (P53.C, E1.c): the union of two Brownian-polar sets is Brownian-polar. -/
theorem isBrownianPolar_union {A B : Set (Rd d)} (hA : IsBrownianPolar d T A)
    (hB : IsBrownianPolar d T B) : IsBrownianPolar d T (A ∪ B) := by
  intro x
  refine measure_mono_null (fun ω hω => ?_) (measure_union_null (hA x) (hB x))
  obtain ⟨t, ht, hωt | hωt⟩ := hω
  · exact Or.inl ⟨t, ht, hωt⟩
  · exact Or.inr ⟨t, ht, hωt⟩

/-- **Subgoal** (P53.C, E1.d, per-`R` polar sets): for a family `F_R` of measurable functions
with `∫ F_R < ∞` for `R ≥ 1`, there are Brownian-polar `E_R` with `∫ F_R(x) ν(|x - x₀|) dx < ∞`
for `x₀ ∉ E_R`, `R ≥ 1` (E1.a for `R ≥ 1`, `∅` for `R = 0`). -/
theorem exists_polar_family (F : ℕ → Rd d → ℝ≥0∞) (hFm : ∀ R, Measurable (F R))
    (hF : ∀ R, 1 ≤ R → ∫⁻ x, F R x < ∞) : ∃ E : ℕ → Set (Rd d),
      (∀ R, IsBrownianPolar d T (E R)) ∧ ∀ R : ℕ, 1 ≤ R → ∀ x₀ ∉ E R,
        ∫⁻ x, F R x * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) < ∞ := by
  have hper : ∀ R : ℕ, ∃ E : Set (Rd d), IsBrownianPolar d T E ∧
      (1 ≤ R → ∀ x₀ ∉ E, ∫⁻ x, F R x * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) < ∞) := by
    intro R
    by_cases hR : 1 ≤ R
    · obtain ⟨E, hE, hb⟩ := exists_polar_of_lintegral_lt_top (T := T) (hFm R) (hF R hR)
      exact ⟨E, hE, fun _ => hb⟩
    · exact ⟨∅, isBrownianPolar_empty, fun h => absurd h hR⟩
  choose E hE hb using hper
  exact ⟨E, hE, hb⟩

/-- **Subgoal** (P53.C, the polar set `E_1` via Lemma B.1): for families `H_R`, `G_R` (`R ≥ 1`)
of finite integral, Lemma B.1 gives polar sets `E_R^1`, `E_R^2` with
`∫ H_R(x) ν(|x - x₀|) dx < ∞` for `x₀ ∉ E_R^1` and `∫ G_R(x) ν(|x - x₀|) dx < ∞` for
`x₀ ∉ E_R^2`; `E_1 := ⋃_{R ≥ 1} (E_R^1 ∪ E_R^2)` is polar. -/
theorem exists_polar_E1 (HR GR : ℕ → Rd d → ℝ≥0∞) (hHm : ∀ R, Measurable (HR R))
    (hGm : ∀ R, Measurable (GR R)) (hH : ∀ R, 1 ≤ R → ∫⁻ x, HR R x < ∞)
    (hG : ∀ R, 1 ≤ R → ∫⁻ x, GR R x < ∞) :
    ∃ E₁ : Set (Rd d), IsBrownianPolar d T E₁ ∧ ∀ x₀ ∉ E₁, ∀ R : ℕ, 1 ≤ R →
      ∫⁻ x, HR R x * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) < ∞ ∧
      ∫⁻ x, GR R x * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) < ∞ := by
  obtain ⟨E1, hE1, hb1⟩ := exists_polar_family (T := T) HR hHm hH
  obtain ⟨E2, hE2, hb2⟩ := exists_polar_family (T := T) GR hGm hG
  refine ⟨⋃ R, (E1 R ∪ E2 R),
    IsBrownianPolar.iUnion fun R => isBrownianPolar_union (hE1 R) (hE2 R),
    fun x₀ hx₀ R hR => ?_⟩
  have hx : x₀ ∉ E1 R ∪ E2 R := fun h => hx₀ (mem_iUnion.2 ⟨R, h⟩)
  exact ⟨hb1 R hR x₀ fun h => hx (Or.inl h), hb2 R hR x₀ fun h => hx (Or.inr h)⟩

/-- **Subgoal** (P53.C, `τ_R` is a first exit time): for `t ≥ 0`, `t ≤ τ_R` iff the path stays
in the open ball `B_R` on `[0, t)`. -/
theorem le_exitTime_iff (R : ℝ) {t : ℝ} (_ht : 0 ≤ t) (ω : CanonicalWienerSpace d T) :
    ENNReal.ofReal t ≤ CanonicalWienerSpace.exitTime R ω ↔
      ∀ s : ℝ, 0 ≤ s → s < t → ‖CanonicalWienerSpace.B s ω‖ < R := by
  have key : ∀ s : ℝ≥0, ENNReal.ofReal t ≤ (s : ℝ≥0∞) ↔ t ≤ (s : ℝ) := fun s => by
    rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal_iff s.2
  unfold CanonicalWienerSpace.exitTime
  simp only [le_iInf_iff, key]
  constructor
  · intro h s hs hst
    by_contra hc
    exact absurd (h ⟨s, hs⟩ (not_lt.1 hc)) (not_le.2 hst)
  · intro h s hs
    by_contra hc
    exact absurd hs (not_le.2 (h s s.2 (not_le.1 hc)))

/-- **Subgoal** (P53.C, before `τ_R` the path stays in `B̄_R`): pathwise, the stopped integral of
`f(B)` over `(0, T]` is at most the integral of `1_{B̄_R} f` along the path (for `0 < u ≤ T` with
`u ≤ τ_R`, continuity of the path gives `|B(u)| ≤ R`). -/
theorem lintegral_stopped_le_closedBall (R : ℝ) (f : Rd d → ℝ≥0∞)
    (ω : CanonicalWienerSpace d T) :
    ∫⁻ u in Ioc 0 T, (if ENNReal.ofReal u ≤ CanonicalWienerSpace.exitTime R ω
        then f (CanonicalWienerSpace.path ω u) else 0) ≤
      ∫⁻ u in Ioc 0 T, (Metric.closedBall (0 : Rd d) R).indicator f
        (CanonicalWienerSpace.path ω u) := by
  refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
  split_ifs with h
  · have hlt := (le_exitTime_iff R hu.1.le ω).1 h
    -- `|B(u)| ≤ R` by continuity from the left on `[0, u)`
    have hc : ContinuousOn (fun s => ‖CanonicalWienerSpace.path ω s‖) (Icc 0 u) :=
      (theorem_5_2.continuousOn_path ω).norm.mono (Icc_subset_Icc_right hu.2)
    have hcl := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := R))
    have hsub : Ico 0 u ⊆ Icc 0 u ∩ (fun s => ‖CanonicalWienerSpace.path ω s‖) ⁻¹' Iic R :=
      fun s hs => ⟨Ico_subset_Icc_self hs, (hlt s hs.1 hs.2).le⟩
    have hu' : u ∈ closure (Ico 0 u) := by
      rw [closure_Ico hu.1.ne]; exact ⟨hu.1.le, le_rfl⟩
    have hR : ‖CanonicalWienerSpace.path ω u‖ ≤ R := (closure_minimal hsub hcl hu').2
    rw [indicator_of_mem (by simpa using hR)]
  · exact bot_le

/-- **Subgoal** (P53.C, Tonelli and the Gaussian law of `B(u)` under `ℙ_{x₀}`, density
`p_u(x - x₀)`): `E_{x₀} ∫_0^T g(B(u)) du = ∫ g(x) ∫_0^T p_u(x - x₀) du dx`. -/
theorem lintegral_path_eq_heatKernel (x₀ : Rd d) (g : Rd d → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, (∫⁻ u in Ioc 0 T, g (CanonicalWienerSpace.path ω u))
        ∂CanonicalWienerSpace.P (T := T) x₀ =
      ∫⁻ x, g x * ∫⁻ u in Ioc 0 T, ENNReal.ofReal (heatKernel d u (x - x₀)) := by
  set P := CanonicalWienerSpace.P (T := T) x₀ with hPdef
  have := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x₀
  rcases lt_or_ge T 0 with hT | hT
  · simp [Ioc_eq_empty_of_le hT.le]
  -- joint measurability of the clamped path (continuous in `u`, measurable in `ω`)
  have hj : Measurable (Function.uncurry fun (u : ℝ) (ω : CanonicalWienerSpace d T) =>
      ω (Set.projIcc 0 T hT u)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => ω.continuous.comp continuous_projIcc)
      (fun u => (continuous_eval_const _).measurable)
  have hpath : ∀ ω : CanonicalWienerSpace d T, ∀ u ∈ Ioc (0 : ℝ) T,
      CanonicalWienerSpace.path ω u = ω (Set.projIcc 0 T hT u) := fun ω u hu => by
    unfold CanonicalWienerSpace.path CanonicalWienerSpace.B
    rw [dite_eq_left ⟨hu.1.le, hu.2⟩, Set.projIcc_of_mem hT ⟨hu.1.le, hu.2⟩]
  have e1 : ∀ ω : CanonicalWienerSpace d T,
      ∫⁻ u in Ioc 0 T, g (CanonicalWienerSpace.path ω u) =
        ∫⁻ u in Ioc 0 T, g (ω (Set.projIcc 0 T hT u)) := fun ω =>
    setLIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [hpath ω u hu]
  simp only [e1]
  rw [lintegral_lintegral_swap (f := fun ω u => g (ω (Set.projIcc 0 T hT u))) (μ := P)
    (ν := volume.restrict (Ioc 0 T)) (by exact (hg.comp (hj.comp measurable_swap)).aemeasurable)]
  have e2 : ∀ u ∈ Ioc (0 : ℝ) T, ∫⁻ ω, g (ω (Set.projIcc 0 T hT u)) ∂P =
      ∫⁻ z, ENNReal.ofReal (heatKernel d u (z - x₀)) * g z := fun u hu => by
    have h := brownianHitting.lintegral_B_eq_heatSemigroup (T := T) hu.1 hu.2 hg x₀
    unfold brownianHitting.heatSemigroup at h
    rw [← h]
    refine lintegral_congr fun ω => ?_
    rw [← hpath ω u hu]; rfl
  rw [setLIntegral_congr_fun measurableSet_Ioc e2]
  have hk : Measurable (Function.uncurry fun (u : ℝ) (z : Rd d) =>
      ENNReal.ofReal (heatKernel d u (z - x₀)) * g z) := by
    unfold heatKernel
    refine Measurable.mul ?_ (hg.comp measurable_snd)
    refine ENNReal.measurable_ofReal.comp ?_
    fun_prop
  rw [lintegral_lintegral_swap hk.aemeasurable]
  refine lintegral_congr fun z => ?_
  have hm : Measurable fun u => ENNReal.ofReal (heatKernel d u (z - x₀)) :=
    ENNReal.measurable_ofReal.comp (by unfold heatKernel; fun_prop)
  rw [lintegral_mul_const _ hm, mul_comm]

/-- **Subgoal** (P53.C, the sphere `|x| = R` is Lebesgue-null for `d ≥ 1`):
`∫_{B̄_R} f = ∫_{B_R} f`. -/
theorem lintegral_closedBall_eq_ball (hd : 1 ≤ d) (R : ℝ) (f : Rd d → ℝ≥0∞) :
    ∫⁻ x in Metric.closedBall (0 : Rd d) R, f x = ∫⁻ x in Metric.ball (0 : Rd d) R, f x := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine setLIntegral_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
  · rw [Metric.closedBall_sdiff_ball]
    exact Measure.addHaar_sphere _ _ _
  · rw [sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]

/-- **Subgoal** (P53.C, stopped energy via the Brownian transition density and eq. (32)
`∫_0^T p_s(x) ds ≤ C(R) ν(|x|)`; the paper cites it as "estimate (46)", a dangling reference):
`E_{x₀} ∫_0^{T∧τ_R} f(B(s)) ds ≤ ∫_{B_R} f(x) ∫_0^T p_s(x - x₀) ds dx
≤ C_{R,x₀} ∫_{B_R} f(x) ν(|x - x₀|) dx`. -/
theorem lintegral_stopped_le_potential (hd : 1 ≤ d) (x₀ : Rd d) (R : ℕ) :
    ∃ C : ℝ≥0, ∀ f : Rd d → ℝ≥0∞, Measurable f →
      ∫⁻ ω, (∫⁻ u in Ioc 0 T,
          if ENNReal.ofReal u ≤ CanonicalWienerSpace.exitTime R ω
          then f (CanonicalWienerSpace.path ω u) else 0) ∂CanonicalWienerSpace.P (T := T) x₀ ≤
        C * ∫⁻ x in Metric.ball (0 : Rd d) R,
          f x * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨C, hC⟩ := heatKernel.integral_le_potentialProfile (d := d) T ((R : ℝ) + ‖x₀‖)
  refine ⟨C.toNNReal, fun f hf => ?_⟩
  set K : Rd d → ℝ≥0∞ := fun x => ∫⁻ u in Ioc 0 T, ENNReal.ofReal (heatKernel d u (x - x₀))
    with hK
  -- eq. (32) at `x - x₀` for `x ∈ B_R`, `x ≠ x₀`
  have hKle : ∀ x ∈ Metric.ball (0 : Rd d) R, x ≠ x₀ →
      K x ≤ C.toNNReal * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) := by
    intro x hx hne
    have hne' : x - x₀ ≠ 0 := sub_ne_zero.mpr hne
    have hnorm : ‖x - x₀‖ ≤ (R : ℝ) + ‖x₀‖ := by
      have := mem_ball_zero_iff.mp hx
      linarith [norm_sub_le x x₀]
    have hν : 0 ≤ potentialProfile d ‖x - x₀‖ := by
      unfold potentialProfile; split_ifs <;> positivity
    have hint : K x = ENNReal.ofReal (∫ u in Ioc 0 T, heatKernel d u (x - x₀)) := by
      rw [ofReal_integral_eq_lintegral_ofReal (heatKernel.integrableOn_Ioc (by omega) hne' T)]
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_
      have : (0 : ℝ) < u := hu.1
      simp only [Pi.zero_apply, heatKernel]
      positivity
    rw [hint, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul NNReal.zero_le_coe]
    refine ENNReal.ofReal_le_ofReal ((hC _ hne' hnorm).trans ?_)
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) hν
  have hg : Measurable ((Metric.closedBall (0 : Rd d) R).indicator f) :=
    hf.indicator measurableSet_closedBall
  calc _ ≤ ∫⁻ ω, (∫⁻ u in Ioc 0 T, (Metric.closedBall (0 : Rd d) R).indicator f
          (CanonicalWienerSpace.path ω u)) ∂CanonicalWienerSpace.P (T := T) x₀ :=
        lintegral_mono fun ω => lintegral_stopped_le_closedBall R f ω
    _ = ∫⁻ x, (Metric.closedBall (0 : Rd d) R).indicator f x * K x :=
        lintegral_path_eq_heatKernel x₀ _ hg
    _ = ∫⁻ x in Metric.ball (0 : Rd d) R, f x * K x := by
        rw [← lintegral_closedBall_eq_ball hd, ← lintegral_indicator measurableSet_closedBall]
        refine lintegral_congr fun x => ?_
        rw [indicator_mul_left]
    _ ≤ ∫⁻ x in Metric.ball (0 : Rd d) R,
          C.toNNReal * (f x * ENNReal.ofReal (potentialProfile d ‖x - x₀‖)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (Measure.ae_ne volume x₀)] with x hx hne
        rw [mul_left_comm]
        gcongr
        exact hKle x hx hne
    _ = _ := lintegral_const_mul' _ _ ENNReal.coe_ne_top

/-- **Subgoal** (P53.C, `τ_R` is monotone in `R`). -/
theorem exitTime_mono {R R' : ℝ} (h : R ≤ R') (ω : CanonicalWienerSpace d T) :
    CanonicalWienerSpace.exitTime R ω ≤ CanonicalWienerSpace.exitTime R' ω := by
  unfold CanonicalWienerSpace.exitTime
  exact iInf_mono fun t => iInf_mono' fun ht => ⟨h.trans ht, le_rfl⟩

/-- **Subgoal** (P53.C, first exit of a continuous path from an open ball, countable form): for
`t ∈ [0, T]`, `t ≤ τ_R` iff for every `n` there is `m` with `|B(q)| ≤ R - 1/(m+1)` at every rational
`q ∈ [0, t - 1/(n+1)]` (continuity of the path and compactness of `[0, t - 1/(n+1)]`); this is
what makes the first exit time a stopping time of the raw natural filtration. -/
theorem le_exitTime_iff_rat (R : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) (ω : CanonicalWienerSpace d T) :
    ENNReal.ofReal t ≤ CanonicalWienerSpace.exitTime R ω ↔
      ∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ t - 1 / ((n : ℝ) + 1) →
        ‖CanonicalWienerSpace.B (q : ℝ) ω‖ ≤ R - 1 / ((m : ℝ) + 1) := by
  rw [le_exitTime_iff R ht.1 ω]
  have hp := theorem_5_2.continuousOn_path ω
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => Nat.one_div_pos_of_nat
  constructor
  · intro h n
    set a : ℝ := t - 1 / ((n : ℝ) + 1) with ha
    have hat : a < t := by rw [ha]; linarith [hpos n]
    rcases lt_or_ge a 0 with ha0 | ha0
    · exact ⟨0, fun q hq hqa => absurd (hq.trans hqa) (not_le.2 ha0)⟩
    -- the maximum of `|B|` on the compact `[0, a] ⊆ [0, t)` is `< R`
    have hsub : Icc 0 a ⊆ Icc 0 T := Icc_subset_Icc_right (hat.le.trans ht.2)
    obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ha0)
      ((hp.mono hsub).norm)
    have hM : ‖CanonicalWienerSpace.path ω s‖ < R := h s hs.1 (hs.2.trans_lt hat)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hM)
    refine ⟨m, fun q hq hqa => ?_⟩
    have := hmax ⟨hq, hqa⟩
    change ‖CanonicalWienerSpace.path ω q‖ ≤ _
    simp only [mem_ofPred_eq] at this
    linarith
  · intro h s hs hst
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hst)
    obtain ⟨m, hm⟩ := h n
    set a : ℝ := t - 1 / ((n : ℝ) + 1) with ha
    have hsa : s < a := by rw [ha]; linarith
    have ha0 : 0 < a := hs.trans_lt hsa
    have hsub : Icc 0 a ⊆ Icc 0 T :=
      Icc_subset_Icc_right ((by rw [ha]; linarith [hpos n] : a ≤ t).trans
        ht.2)
    -- rational times are dense in `[0, a]`, and `|B|` is continuous there
    have hcl := ((hp.mono hsub).norm).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Iic (a := R - 1 / ((m : ℝ) + 1)))
    have hQ : Icc 0 a ∩ range ((↑) : ℚ → ℝ) ⊆
        Icc 0 a ∩ (fun u => ‖CanonicalWienerSpace.path ω u‖) ⁻¹' Iic (R - 1 / ((m : ℝ) + 1)) := by
      rintro u ⟨hu, q, rfl⟩
      exact ⟨hu, hm q hu.1 hu.2⟩
    have hd : Icc 0 a ⊆ closure (Icc 0 a ∩ range ((↑) : ℚ → ℝ)) := by
      have h1 : closure (Ioo 0 a) ⊆ closure (Icc 0 a ∩ range ((↑) : ℚ → ℝ)) := by
        refine closure_minimal ?_ isClosed_closure
        refine (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo).trans ?_
        exact closure_mono (inter_subset_inter_left _ Ioo_subset_Icc_self)
      rwa [closure_Ioo ha0.ne] at h1
    have hs' := (closure_minimal hQ hcl) (hd ⟨hs, hsa.le⟩)
    exact lt_of_le_of_lt hs'.2 (by linarith [hpos m])

/-- **Subgoal** (P53.C, `τ_R` is a stopping time): `{t ≤ τ_R} ∈ 𝓕_t` for `t ∈ [0, T]` (it is
`⋂_{s < t rational} {|B(s)| < R}` up to the path's continuity). -/
theorem measurableSet_le_exitTime (R : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MeasurableSet[IsItoIntegral.naturalSigma d T t]
      {ω | ENNReal.ofReal t ≤ CanonicalWienerSpace.exitTime (T := T) R ω} := by
  have he : {ω | ENNReal.ofReal t ≤ CanonicalWienerSpace.exitTime (T := T) R ω} =
      ⋂ n : ℕ, ⋃ m : ℕ, ⋂ q : ℚ, {ω : CanonicalWienerSpace d T | 0 ≤ (q : ℝ) →
        (q : ℝ) ≤ t - 1 / ((n : ℝ) + 1) →
          ‖CanonicalWienerSpace.B (q : ℝ) ω‖ ≤ R - 1 / ((m : ℝ) + 1)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    exact le_exitTime_iff_rat R ht ω
  rw [he]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter fun q => ?_
  by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ t - 1 / ((n : ℝ) + 1)
  · have hqt : (q : ℝ) ≤ t := hq.2.trans (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])
    have hm : Measurable[IsItoIntegral.naturalSigma d T t]
        (fun ω : CanonicalWienerSpace d T => ‖CanonicalWienerSpace.B (q : ℝ) ω‖) :=
      measurable_norm.comp (itoL2.measurable_path_naturalSigma hq.1 hqt)
    have hs : {ω : CanonicalWienerSpace d T | 0 ≤ (q : ℝ) → (q : ℝ) ≤ t - 1 / ((n : ℝ) + 1) →
        ‖CanonicalWienerSpace.B (q : ℝ) ω‖ ≤ R - 1 / ((m : ℝ) + 1)} =
        {ω | ‖CanonicalWienerSpace.B (q : ℝ) ω‖ ≤ R - 1 / ((m : ℝ) + 1)} := by
      ext ω; simp only [mem_ofPred_eq]; exact ⟨fun h => h hq.1 hq.2, fun h _ _ => h⟩
    rw [hs]
    exact measurableSet_le hm measurable_const
  · have hs : {ω : CanonicalWienerSpace d T | 0 ≤ (q : ℝ) → (q : ℝ) ≤ t - 1 / ((n : ℝ) + 1) →
        ‖CanonicalWienerSpace.B (q : ℝ) ω‖ ≤ R - 1 / ((m : ℝ) + 1)} = univ := by
      ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact fun h1 h2 => absurd ⟨h1, h2⟩ hq
    rw [hs]
    exact MeasurableSet.univ

/-- **Subgoal** (P53.C, the stopping time past `T`): `{t ≤ τ_R} ∈ 𝓕_t` for every `t ≥ 0`. For
`t ≤ T` this is `measurableSet_le_exitTime`; for `t > T` the path is `0` on `(T, t)`, so the event
is "the path stays in `B_R` on `[0, T]`, and `0 < R`", which lies in `𝓕_T ⊆ 𝓕_t`. -/
theorem measurableSet_le_exitTime_of_nonneg (R : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    MeasurableSet[IsItoIntegral.naturalSigma d T t]
      {ω | ENNReal.ofReal t ≤ CanonicalWienerSpace.exitTime (T := T) R ω} := by
  rcases le_or_gt t T with htT | htT
  · exact measurableSet_le_exitTime R ⟨ht, htT⟩
  have hB0 : ∀ (s : ℝ) (ω : CanonicalWienerSpace d T), T < s → CanonicalWienerSpace.B s ω = 0 :=
    fun s ω hs => by
      unfold CanonicalWienerSpace.B
      exact dite_eq_right_iff.2 fun h => absurd h.2 (not_le.2 hs)
  -- split the event at time `T`: the part on `[0, T]` and a deterministic part on `(T, t)`
  set A : Set (CanonicalWienerSpace d T) :=
    {ω | ∀ s : ℝ, 0 ≤ s → s ≤ T → ‖CanonicalWienerSpace.B s ω‖ < R} with hA
  have hE : {ω | ENNReal.ofReal t ≤ CanonicalWienerSpace.exitTime (T := T) R ω} =
      A ∩ {_ω | ∀ s : ℝ, 0 ≤ s → T < s → s < t → ‖(0 : Rd d)‖ < R} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, hA]
    rw [le_exitTime_iff R ht ω]
    constructor
    · intro h
      refine ⟨fun s hs hsT => h s hs (hsT.trans_lt htT), fun s hs hTs hst => ?_⟩
      have := h s hs hst
      rwa [hB0 s ω hTs] at this
    · rintro ⟨hA', hP⟩ s hs hst
      by_cases hsT : s ≤ T
      · exact hA' s hs hsT
      · rw [hB0 s ω (not_le.1 hsT)]
        exact hP s hs (not_le.1 hsT) hst
  rw [hE]
  refine MeasurableSet.inter ?_ (MeasurableSet.const _)
  rcases lt_or_ge T 0 with hT | hT
  · have hAu : A = univ := by
      ext ω
      simp only [hA, mem_ofPred_eq, mem_univ, iff_true]
      exact fun s hs hsT => absurd (hs.trans hsT) (not_le.2 hT)
    rw [hAu]
    exact MeasurableSet.univ
  have hA2 : A = {ω | ENNReal.ofReal T ≤ CanonicalWienerSpace.exitTime (T := T) R ω} ∩
      {ω | ‖CanonicalWienerSpace.B T ω‖ < R} := by
    ext ω
    simp only [hA, mem_ofPred_eq, mem_inter_iff]
    rw [le_exitTime_iff R hT ω]
    constructor
    · intro h
      exact ⟨fun s hs hsT => h s hs hsT.le, h T hT le_rfl⟩
    · rintro ⟨h, hT'⟩ s hs hsT
      rcases eq_or_lt_of_le hsT with rfl | hlt
      · exact hT'
      · exact h s hs hlt
  rw [hA2]
  have hm : Measurable[IsItoIntegral.naturalSigma d T T]
      (fun ω : CanonicalWienerSpace d T => ‖CanonicalWienerSpace.B T ω‖) :=
    measurable_norm.comp (itoL2.measurable_path_naturalSigma hT le_rfl)
  exact itoL2.naturalSigma_mono htT.le _
    ((measurableSet_le_exitTime R ⟨hT, le_rfl⟩).inter (measurableSet_lt hm measurable_const))

/-- **Subgoal** (P53.C, the stopped clock is adapted): for `r ≥ 0`, `ω ↦ τ_R(ω) ∧ r` is
`𝓕_r`-measurable (its sets `{c ≤ τ_R ∧ r}`, `c ≤ r`, lie in `𝓕_c ⊆ 𝓕_r`). -/
theorem measurable_min_exitTime (R : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Measurable[IsItoIntegral.naturalSigma d T r] (fun ω : CanonicalWienerSpace d T =>
      min (CanonicalWienerSpace.exitTime R ω) (ENNReal.ofReal r)) := by
  refine measurable_of_Ici fun c => ?_
  by_cases hc : c ≤ ENNReal.ofReal r
  · have hct : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc
    have hcr : c.toReal ≤ r := ENNReal.toReal_le_of_le_ofReal hr hc
    have he : (fun ω : CanonicalWienerSpace d T =>
        min (CanonicalWienerSpace.exitTime R ω) (ENNReal.ofReal r)) ⁻¹' Ici c =
        {ω | ENNReal.ofReal c.toReal ≤ CanonicalWienerSpace.exitTime (T := T) R ω} := by
      ext ω
      simp only [mem_preimage, mem_Ici, le_min_iff, mem_ofPred_eq, ENNReal.ofReal_toReal hct]
      exact ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩
    rw [he]
    exact itoL2.naturalSigma_mono hcr _
      (measurableSet_le_exitTime_of_nonneg R ENNReal.toReal_nonneg)
  · have he : (fun ω : CanonicalWienerSpace d T =>
        min (CanonicalWienerSpace.exitTime R ω) (ENNReal.ofReal r)) ⁻¹' Ici c = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Ici, mem_empty_iff_false, iff_false]
      exact fun h => hc (h.trans (min_le_right _ _))
    rw [he]
    exact @MeasurableSet.empty _ (IsItoIntegral.naturalSigma d T r)

/-- **Subgoal** (P53.C, `1_{u ≤ τ_R}` is progressive): for `r ≥ 0`, the set
`{(u, ω) ∈ [0, r] × Ω : u ≤ τ_R(ω)}` is `𝔅([0, r]) ⊗ 𝓕_r`-measurable (for `u ≤ r`, `u ≤ τ_R` iff
`u ≤ τ_R ∧ r`, a comparison of two measurable functions of `(u, ω)`). -/
theorem measurableSet_le_exitTime_prod (R : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    MeasurableSet[MeasurableSpace.prod (inferInstance : MeasurableSpace (Icc (0 : ℝ) r))
      (IsItoIntegral.naturalSigma d T r)]
      {p : Icc (0 : ℝ) r × CanonicalWienerSpace d T |
        ENNReal.ofReal (p.1 : ℝ) ≤ CanonicalWienerSpace.exitTime R p.2} := by
  let _ : MeasurableSpace (Icc (0 : ℝ) r × CanonicalWienerSpace d T) :=
    MeasurableSpace.prod inferInstance (IsItoIntegral.naturalSigma d T r)
  -- for `u ≤ r`, `u ≤ τ_R` iff `u ≤ τ_R ∧ r`
  have he : {p : Icc (0 : ℝ) r × CanonicalWienerSpace d T |
      ENNReal.ofReal (p.1 : ℝ) ≤ CanonicalWienerSpace.exitTime R p.2} =
      {p | ENNReal.ofReal (p.1 : ℝ) ≤
        min (CanonicalWienerSpace.exitTime R p.2) (ENNReal.ofReal r)} := by
    ext p
    simp only [mem_ofPred_eq, le_min_iff]
    exact ⟨fun h => ⟨h, ENNReal.ofReal_le_ofReal p.1.2.2⟩, fun h => h.1⟩
  rw [he]
  have hf : Measurable fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T =>
      ENNReal.ofReal (p.1 : ℝ) :=
    ENNReal.measurable_ofReal.comp (measurable_subtype_coe.comp measurable_fst)
  have hg : Measurable fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T =>
      min (CanonicalWienerSpace.exitTime R p.2) (ENNReal.ofReal r) :=
    (measurable_min_exitTime R hr).comp measurable_snd
  exact measurableSet_le hf hg

/-- **Subgoal** (P53.C, the path through the clamp to `[0, T]`): for `u ≥ 0`,
`B(u) = ω(proj_{[0,T]} u)` when `u ≤ T`, and `B(u) = 0` otherwise. -/
theorem path_eq_ite (hT : 0 ≤ T) {u : ℝ} (hu : 0 ≤ u) (ω : CanonicalWienerSpace d T) :
    CanonicalWienerSpace.path ω u = if u ≤ T then ω (Set.projIcc 0 T hT u) else 0 := by
  unfold CanonicalWienerSpace.path CanonicalWienerSpace.B
  by_cases h : u ≤ T
  · rw [dite_eq_left ⟨hu, h⟩, ite_eq_left h, Set.projIcc_of_mem hT ⟨hu, h⟩]
  · rw [dite_eq_right fun h' => h h'.2, ite_eq_right h]

/-- **Subgoal** (P53.C, joint measurability of the clamped path, Carathéodory): for `r ≥ 0`,
`(u, ω) ↦ ω(proj_{[0,T]} u)` on `[0, r] × Ω` is `𝔅([0, r]) ⊗ 𝓕_r`-measurable: it is continuous in
`u` and `𝓕_r`-measurable in `ω` (`measurable_uncurry_of_continuous_of_measurable`). -/
theorem measurable_projIcc_eval_prod (hT : 0 ≤ T) {r : ℝ} (hr : 0 ≤ r) :
    Measurable[MeasurableSpace.prod (inferInstance : MeasurableSpace (Icc (0 : ℝ) r))
      (IsItoIntegral.naturalSigma d T r)]
      (fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T => p.2 (Set.projIcc 0 T hT (p.1 : ℝ))) := by
  have hmeas : ∀ i : Icc (0 : ℝ) r, Measurable[IsItoIntegral.naturalSigma d T r]
      (fun ω : CanonicalWienerSpace d T => ω (Set.projIcc 0 T hT (i : ℝ))) := by
    intro i
    have hp : ((Set.projIcc 0 T hT (i : ℝ) : Icc (0 : ℝ) T) : ℝ) ≤ r := by
      rw [Set.coe_projIcc]
      exact max_le hr ((min_le_right _ _).trans i.2.2)
    have h := itoL2.measurable_path_naturalSigma (d := d) (T := T)
      (Set.projIcc 0 T hT (i : ℝ)).2.1 hp
    have he : (fun ω : CanonicalWienerSpace d T =>
        CanonicalWienerSpace.path ω ((Set.projIcc 0 T hT (i : ℝ) : Icc (0 : ℝ) T) : ℝ)) =
        fun ω => ω (Set.projIcc 0 T hT (i : ℝ)) := by
      funext ω
      unfold CanonicalWienerSpace.path CanonicalWienerSpace.B
      rw [dite_eq_left_of_eq_true (eq_true (Set.projIcc 0 T hT (i : ℝ)).2)]
    rwa [he] at h
  exact @measurable_uncurry_of_continuous_of_measurable _ _ (Icc (0 : ℝ) r) _ _ _ _ _ _ _ _ _
    (IsItoIntegral.naturalSigma d T r)
    (fun (i : Icc (0 : ℝ) r) (ω : CanonicalWienerSpace d T) => ω (Set.projIcc 0 T hT (i : ℝ)))
    (fun ω => ω.continuous.comp (continuous_projIcc.comp continuous_subtype_val)) hmeas

/-- **Subgoal** (P53.C, joint measurability of `B`, piecewise): for `r ≥ 0`, `(u, ω) ↦ B(u)(ω)` on
`[0, r] × Ω` is `𝔅([0, r]) ⊗ 𝓕_r`-measurable: glue `ω(proj u)` on `{u ≤ T}` with `0` on
`{u > T}` (and `B ≡ 0` when `T < 0`). -/
theorem measurable_path_prod {r : ℝ} (hr : 0 ≤ r) :
    Measurable[MeasurableSpace.prod (inferInstance : MeasurableSpace (Icc (0 : ℝ) r))
      (IsItoIntegral.naturalSigma d T r)]
      (fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T => CanonicalWienerSpace.path p.2 p.1) := by
  let _ : MeasurableSpace (Icc (0 : ℝ) r × CanonicalWienerSpace d T) :=
    MeasurableSpace.prod inferInstance (IsItoIntegral.naturalSigma d T r)
  rcases lt_or_ge T 0 with hT | hT
  · -- `Ω` has no times when `T < 0`, so `B ≡ 0`
    have he : (fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T =>
        CanonicalWienerSpace.path p.2 p.1) = fun _ => 0 := by
      funext p
      unfold CanonicalWienerSpace.path CanonicalWienerSpace.B
      exact dite_eq_right_iff.2 fun h => absurd (h.1.trans h.2) (not_le.2 hT)
    rw [he]
    exact measurable_const
  have he : (fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T =>
      CanonicalWienerSpace.path p.2 p.1) = fun p =>
        if (p.1 : ℝ) ≤ T then p.2 (Set.projIcc 0 T hT (p.1 : ℝ)) else 0 := by
    funext p
    exact path_eq_ite hT p.1.2.1 p.2
  rw [he]
  refine Measurable.ite ?_ (measurable_projIcc_eval_prod hT hr) measurable_const
  exact measurableSet_le (measurable_subtype_coe.comp measurable_fst) measurable_const

/-- **Subgoal** (P53.C, `G(B)` is progressive): for Borel `G`, `(u, ω) ↦ G(B(u)(ω))` is
progressive (compose the jointly measurable `measurable_path_prod` with `G`). -/
theorem isProgressive_comp_path_of_measurable {G : Rd d → Rd d} (hG : Measurable G) :
    IsProgressive (fun u (ω : CanonicalWienerSpace d T) => G (CanonicalWienerSpace.path ω u)) := by
  exact fun _ hr => hG.comp (measurable_path_prod hr)

/-- **Subgoal** (P53.C, stopping at `τ_R` preserves progressivity): if `H` is progressive, so is
`1_{u ≤ τ_R} H(u)`, a piecewise function on the set of `measurableSet_le_exitTime_prod`. -/
theorem isProgressive_stoppedIntegrand_of {H : ℝ → CanonicalWienerSpace d T → Rd d}
    (hH : IsProgressive H) (R : ℝ) : IsProgressive (stoppedIntegrand H R) := by
  intro r hr
  let _ : MeasurableSpace (Icc (0 : ℝ) r × CanonicalWienerSpace d T) :=
    MeasurableSpace.prod inferInstance (IsItoIntegral.naturalSigma d T r)
  unfold stoppedIntegrand
  exact Measurable.ite (measurableSet_le_exitTime_prod R hr) (hH r hr) measurable_const

/-- **Subgoal** (P53.C, the stopped integrand is progressive): for Borel `G`,
`(u, ω) ↦ 1_{u ≤ τ_R} G(B(u))` is progressive. Needs the stopping time property of the first exit
time `τ_R` for the raw natural filtration (`measurableSet_le_exitTime`, extended to all `t ≥ 0`)
and joint measurability of the path in `(u, ω)`. -/
theorem isProgressive_stoppedIntegrand {G : Rd d → Rd d} (hG : Measurable G) (R : ℝ) :
    IsProgressive (stoppedIntegrand (T := T) (fun u ω => G (CanonicalWienerSpace.path ω u)) R) := by
  exact isProgressive_stoppedIntegrand_of (isProgressive_comp_path_of_measurable hG) R

/-- **Subgoal** (P53.C, stopping twice): for `R ≤ R'`, stopping at `τ_{R'}` and then at `τ_R`
is stopping at `τ_R`. -/
theorem stoppedIntegrand_stoppedIntegrand (H : ℝ → CanonicalWienerSpace d T → Rd d) {R R' : ℝ}
    (h : R ≤ R') : stoppedIntegrand (stoppedIntegrand H R') R = stoppedIntegrand H R := by
  funext u ω
  unfold stoppedIntegrand
  split_ifs with h1 h2
  · rfl
  · exact absurd (h1.trans (exitTime_mono h ω)) h2
  · rfl

/-- **Subgoal** (P53.C, linearity of the `L²` Itô integral): `I - I'` is the integral of
`H - H'`. -/
theorem isL2ItoIntegral_sub (x : Rd d) {H H' : ℝ → CanonicalWienerSpace d T → Rd d} {t : ℝ}
    (_ht : t ∈ Icc 0 T) {I I' : CanonicalWienerSpace d T → ℝ} (hI : IsL2ItoIntegral x H t I)
    (hI' : IsL2ItoIntegral x H' t I') :
    IsL2ItoIntegral x (fun u ω => H u ω - H' u ω) t (I - I') := by
  exact itoL2.isL2ItoIntegral_sub x hI hI'

/-- **Subgoal** (P53.Ca, mesh of a refinement of the dyadic grid): a grid of `[0, t]` containing
every point of the `n`-th dyadic grid has all cells of length `≤ t / 2^n`. -/
theorem cell_le_of_sub_dyadicGrid {t : ℝ} (ht : 0 ≤ t) (n : ℕ) {k : ℕ} {s : Fin (k + 1) → ℝ}
    (hs : Monotone s) (hs0 : s 0 = 0) (hst : s (Fin.last k) = t)
    (hsub : ∀ j, ∃ i, s i = itoL2.dyadicGrid t n j) (i : Fin k) :
    s i.succ - s i.castSucc ≤ t / 2 ^ n := by
  by_contra hlt
  push Not at hlt
  have ha : 0 ≤ s i.castSucc := hs0 ▸ hs (Fin.zero_le _)
  have hb : s i.succ ≤ t := hst ▸ hs (Fin.le_last _)
  have hpos : 0 < t / 2 ^ n := by
    rcases eq_or_lt_of_le ht with h0 | h0
    · rw [← h0] at hb hlt; simp at hlt; linarith
    · positivity
  -- a dyadic point strictly inside the cell
  set h' : ℝ := t / 2 ^ n with hh'
  set m : ℕ := ⌊s i.castSucc / h'⌋₊ + 1 with hm
  have hfl := Nat.lt_floor_add_one (s i.castSucc / h')
  have hfl' := Nat.floor_le (div_nonneg ha hpos.le)
  have hp1 : s i.castSucc < m * h' := by
    rw [hm]; push_cast
    rwa [div_lt_iff₀ hpos] at hfl
  have hp2 : (m : ℝ) * h' < s i.succ := by
    rw [hm]; push_cast
    have : (⌊s i.castSucc / h'⌋₊ : ℝ) * h' ≤ s i.castSucc := by
      rwa [le_div_iff₀ hpos] at hfl'
    nlinarith
  have hmn : m < 2 ^ n + 1 := by
    have h1 : (m : ℝ) * h' < t := hp2.trans_le hb
    rw [hh', mul_div_assoc', div_lt_iff₀ (by positivity)] at h1
    have h2 : (m : ℝ) < 2 ^ n := by
      have := (mul_lt_mul_iff_left₀ (a := t) (by linarith)).1
        (by linarith : (m : ℝ) * t < 2 ^ n * t)
      exact this
    have h3 : m < 2 ^ n := by exact_mod_cast h2
    omega
  have hd : itoL2.dyadicGrid t n ⟨m, hmn⟩ = m * h' := by
    unfold itoL2.dyadicGrid; simp only [hh']; ring
  exact itoL2.notMem_between_refinement hs hsub ⟨m, hmn⟩ i ⟨hd ▸ hp1, hd ▸ hp2⟩


/-- **Subgoal** (P53.Cb, stopping an elementary integrand at `τ_R`): drop the increments on cells
starting at or before `τ_R`; the integral vanishes on `{t ≤ τ_R}`, and if `H = 0` before `τ_R` the
error grows only by `|H|²` on `(τ_R, τ_R + δ]` (cells of length `≤ δ`). -/
theorem exists_stopped_elementary (x : Rd d) {R : ℝ} {H : ℝ → CanonicalWienerSpace d T → Rd d}
    (hH : ∀ u ω, ENNReal.ofReal u ≤ CanonicalWienerSpace.exitTime R ω → H u ω = 0)
    {t : ℝ} {k : ℕ} {s : Fin (k + 1) → ℝ} (hs : Monotone s) (hs0 : s 0 = 0)
    (hst : s (Fin.last k) = t) {δ : ℝ} (hδ : ∀ i : Fin k, s i.succ - s i.castSucc ≤ δ)
    {ξ : Fin k → CanonicalWienerSpace d T → Rd d}
    (hξ : ∀ j, Measurable[IsItoIntegral.naturalSigma d T (s j.castSucc)] (ξ j))
    (hξ2 : ∀ j, MemLp (ξ j) 2 (CanonicalWienerSpace.P (T := T) x)) :
    ∃ ξ' : Fin k → CanonicalWienerSpace d T → Rd d,
      (∀ j, Measurable[IsItoIntegral.naturalSigma d T (s j.castSucc)] (ξ' j)) ∧
      (∀ j, MemLp (ξ' j) 2 (CanonicalWienerSpace.P (T := T) x)) ∧
      (∀ ω, ENNReal.ofReal t ≤ CanonicalWienerSpace.exitTime R ω →
        IsItoIntegral.elementaryIntegral s ξ' ω = 0) ∧
      ∀ u ω, ‖IsItoIntegral.elementaryValue s ξ' u ω - H u ω‖ₑ ^ 2 ≤
        ‖IsItoIntegral.elementaryValue s ξ u ω - H u ω‖ₑ ^ 2 +
          (if CanonicalWienerSpace.exitTime R ω < ENNReal.ofReal u ∧
              ENNReal.ofReal u ≤ CanonicalWienerSpace.exitTime R ω + ENNReal.ofReal δ
            then ‖H u ω‖ₑ ^ 2 else 0) := by
  have hs0' : ∀ j : Fin (k + 1), 0 ≤ s j := fun j => hs0 ▸ hs (Fin.zero_le _)
  -- kill the increments starting at or before `τ_R`
  set ξ' : Fin k → CanonicalWienerSpace d T → Rd d := fun j ω =>
    if ENNReal.ofReal (s j.castSucc) ≤ CanonicalWienerSpace.exitTime R ω then 0 else ξ j ω
    with hξ'def
  have hm : ∀ j, Measurable[IsItoIntegral.naturalSigma d T (s j.castSucc)] (ξ' j) := fun j =>
    Measurable.ite (measurableSet_le_exitTime_of_nonneg R (hs0' _)) measurable_const (hξ j)
  refine ⟨ξ', hm, fun j => ?_, fun ω hω => ?_, fun u ω => ?_⟩
  · refine (hξ2 j).of_le ((hm j).mono (itoL2.naturalSigma_le _) le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    simp only [hξ'def]
    split_ifs <;> simp
  · unfold IsItoIntegral.elementaryIntegral
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : ENNReal.ofReal (s j.castSucc) ≤ CanonicalWienerSpace.exitTime R ω :=
      (ENNReal.ofReal_le_ofReal (hst ▸ hs (Fin.le_last _))).trans hω
    simp [hξ'def, hj]
  · unfold IsItoIntegral.elementaryValue
    by_cases hc : ∃ j : Fin k, u ∈ Ioc (s j.castSucc) (s j.succ)
    · obtain ⟨j, hj⟩ := hc
      have hoff : ∀ l : Fin k, l ≠ j → u ∉ Ioc (s l.castSucc) (s l.succ) := fun l hl hu =>
        Set.disjoint_left.1 (disjoint_Ioc_grid hs hl) hu hj
      rw [Finset.sum_eq_single j (fun l _ hl => indicator_of_notMem (hoff l hl) _) (by simp),
        Finset.sum_eq_single j (fun l _ hl => indicator_of_notMem (hoff l hl) _) (by simp),
        indicator_of_mem hj, indicator_of_mem hj]
      by_cases hS : ENNReal.ofReal (s j.castSucc) ≤ CanonicalWienerSpace.exitTime R ω
      · simp only [hξ'def, hS, ite_true, zero_sub, enorm_neg]
        by_cases hu : ENNReal.ofReal u ≤ CanonicalWienerSpace.exitTime R ω
        · simp [hH u ω hu]
        · have hle : ENNReal.ofReal u ≤ CanonicalWienerSpace.exitTime R ω + ENNReal.ofReal δ := by
            calc ENNReal.ofReal u ≤ ENNReal.ofReal (s j.castSucc + δ) :=
                  ENNReal.ofReal_le_ofReal (hj.2.trans (by linarith [hδ j]))
              _ ≤ ENNReal.ofReal (s j.castSucc) + ENNReal.ofReal δ := ENNReal.ofReal_add_le
              _ ≤ _ := by gcongr
          rw [ite_eq_left_iff.2 fun h => absurd ⟨not_le.1 hu, hle⟩ h]
          exact le_add_self
      · simp only [hξ'def, hS, ite_false]
        exact le_self_add
    · push Not at hc
      simp only [indicator_of_notMem (hc _), Finset.sum_const_zero]
      exact le_self_add


/-- **Subgoal** (P53.Cc, the window after `τ_R` is negligible): for `E∫_0^t |H|² < ∞` and
`δ_n → 0`, `E∫_0^t |H(u)|² 1_{τ_R < u ≤ τ_R + δ_n} du → 0` (dominated convergence, twice). -/
theorem tendsto_lintegral_exitTime_window (x : Rd d) (R : ℝ) {t : ℝ}
    {H : ℝ → CanonicalWienerSpace d T → Rd d}
    (hH : IsProgressive H)
    (hE : ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖H u ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x < ∞)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, (∫⁻ u in Ioc 0 t,
        (if CanonicalWienerSpace.exitTime R ω < ENNReal.ofReal u ∧
            ENNReal.ofReal u ≤ CanonicalWienerSpace.exitTime R ω + ENNReal.ofReal (δ n)
          then ‖H u ω‖ₑ ^ 2 else 0)) ∂CanonicalWienerSpace.P (T := T) x) atTop (𝓝 0) := by
  set P := CanonicalWienerSpace.P (T := T) x with hPdef
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set τ := CanonicalWienerSpace.exitTime (T := T) R with hτ
  -- `τ_R` is measurable: `τ_R = sup_n (τ_R ∧ n)`
  have hτm : Measurable τ := by
    have h : τ = fun ω => ⨆ n : ℕ, min (τ ω) (ENNReal.ofReal n) := by
      funext ω
      rw [← inf_iSup_eq]
      have : (⨆ n : ℕ, ENNReal.ofReal n) = ⊤ := by
        simp_rw [ENNReal.ofReal_natCast]; exact ENNReal.iSup_natCast
      rw [this, inf_top_eq]
    rw [h]
    exact Measurable.iSup fun n =>
      (measurable_min_exitTime R (Nat.cast_nonneg n)).mono (itoL2.naturalSigma_le _) le_rfl
  set F : ℕ → CanonicalWienerSpace d T → ℝ → ℝ≥0∞ := fun n ω u =>
    if τ ω < ENNReal.ofReal u ∧ ENNReal.ofReal u ≤ τ ω + ENNReal.ofReal (δ n)
      then ‖H u ω‖ₑ ^ 2 else 0 with hF
  have hS : ∀ n, MeasurableSet {q : CanonicalWienerSpace d T × ℝ |
      τ q.1 < ENNReal.ofReal q.2 ∧ ENNReal.ofReal q.2 ≤ τ q.1 + ENNReal.ofReal (δ n)} := fun n =>
    (measurableSet_lt (hτm.comp measurable_fst)
      (ENNReal.measurable_ofReal.comp measurable_snd)).inter
      (measurableSet_le (ENNReal.measurable_ofReal.comp measurable_snd)
        ((hτm.comp measurable_fst).add_const _))
  have hHm := itoL2.aemeasurable_uncurry_of_isProgressive x t hH
  have hFm : ∀ n, AEMeasurable (Function.uncurry (F n)) (P.prod (volume.restrict (Ioc 0 t))) := by
    intro n
    have h1 : AEMeasurable (fun q : CanonicalWienerSpace d T × ℝ => ‖H q.2 q.1‖ₑ ^ 2)
        (P.prod (volume.restrict (Ioc 0 t))) := hHm.enorm.pow_const 2
    have h2 := h1.indicator (hS n)
    refine h2.congr (Eventually.of_forall fun q => ?_)
    simp only [hF, Function.uncurry, indicator, mem_ofPred_eq]
  have hHu := (itoL2.aemeasurable_lintegral_sub_of_isProgressive x t hH
    (H' := fun _ _ => 0) fun _ _ => measurable_const)
  show Tendsto (fun n => ∫⁻ ω, (∫⁻ u in Ioc 0 t, F n ω u) ∂P) atTop (𝓝 0)
  have h00 : (0 : ℝ≥0∞) = ∫⁻ _ω, (0 : ℝ≥0∞) ∂P := by simp
  rw [h00]
  refine tendsto_lintegral_of_dominated_convergence' (F := fun n ω => ∫⁻ u in Ioc 0 t, F n ω u)
    (fun ω => ∫⁻ u in Ioc 0 t, ‖H u ω‖ₑ ^ 2)
    (fun n => by exact (hFm n).lintegral_prod_right') (fun n => Eventually.of_forall fun ω =>
      lintegral_mono fun u => ?_) (by simpa using hE.ne) ?_
  · simp only [hF]; split_ifs <;> simp
  -- for a.e. `ω` the inner integrals tend to `0` by dominated convergence in `u`
  filter_upwards [ae_lt_top' hHu.1 (by simpa using hE.ne)] with ω hω
  simp only [sub_zero] at hω
  have h0 : (0 : ℝ≥0∞) = ∫⁻ u in Ioc 0 t, (0 : ℝ≥0∞) := by simp
  rw [h0]
  refine tendsto_lintegral_of_dominated_convergence' (fun u => ‖H u ω‖ₑ ^ 2) (fun n => ?_)
    (fun n => Eventually.of_forall fun u => ?_) hω.ne (Eventually.of_forall fun u => ?_)
  · have hu : AEMeasurable (fun u => ‖H u ω‖ₑ ^ 2) (volume.restrict (Ioc 0 t)) := by
      simpa using hHu.2 ω
    have hSu : MeasurableSet {u : ℝ | τ ω < ENNReal.ofReal u ∧
        ENNReal.ofReal u ≤ τ ω + ENNReal.ofReal (δ n)} :=
      (measurableSet_lt measurable_const ENNReal.measurable_ofReal).inter
        (measurableSet_le ENNReal.measurable_ofReal measurable_const)
    refine (hu.indicator hSu).congr (Eventually.of_forall fun u => ?_)
    simp only [hF, indicator, mem_ofPred_eq]
  · simp only [hF]; split_ifs <;> simp
  · by_cases hu : τ ω < ENNReal.ofReal u
    · have hlim : Tendsto (fun n => τ ω + ENNReal.ofReal (δ n)) atTop (𝓝 (τ ω)) := by
        simpa using tendsto_const_nhds.add (ENNReal.tendsto_ofReal hδ)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim.eventually (gt_mem_nhds hu)] with n hn
      simp only [hF]
      rw [ite_eq_right_iff.2 fun h => absurd h.2 (not_le.2 hn)]
    · refine tendsto_const_nhds.congr fun n => ?_
      simp only [hF]
      rw [ite_eq_right_iff.2 fun h => absurd h.1 hu]


/-- **Subgoal** (P53.Cd, approximations with vanishing mesh): an `L²` integral on `[0, t]` has
approximating adapted elementary integrands whose `n`-th grid has mesh `≤ t / 2^n`. -/
theorem exists_fine_elementary (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d} {t : ℝ}
    (ht : 0 ≤ t) {I : CanonicalWienerSpace d T → ℝ} (hI : IsL2ItoIntegral x H t I) :
    ∃ (k : ℕ → ℕ) (s : ∀ n, Fin (k n + 1) → ℝ)
      (ξ : ∀ n, Fin (k n) → CanonicalWienerSpace d T → Rd d),
      (∀ n, Monotone (s n) ∧ s n 0 = 0 ∧ s n (Fin.last (k n)) = t) ∧
      (∀ n j, Measurable[IsItoIntegral.naturalSigma d T (s n j.castSucc)] (ξ n j)) ∧
      (∀ n j, MemLp (ξ n j) 2 (CanonicalWienerSpace.P (T := T) x)) ∧
      (∀ n (i : Fin (k n)), s n i.succ - s n i.castSucc ≤ t / 2 ^ n) ∧
      Tendsto (fun n => ∫⁻ ω, (∫⁻ u in Ioc 0 t,
          ‖IsItoIntegral.elementaryValue (s n) (ξ n) u ω - H u ω‖ₑ ^ 2)
          ∂CanonicalWienerSpace.P (T := T) x) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (IsItoIntegral.elementaryIntegral (s n) (ξ n) - I) 2
          (CanonicalWienerSpace.P (T := T) x)) atTop (𝓝 0) := by
  obtain ⟨-, -, -, k, s, ξ, hs, hξ, hξ2, hD, hL⟩ := hI
  -- merge each grid with the `n`-th dyadic grid and refine
  choose k'' s'' hm h0 hl hsub hsubd using fun n =>
    itoL2.exists_merge_grid (hs n).1 (hs n).2.1 (hs n).2.2 (itoL2.dyadicGrid_props ht n).1
      (itoL2.dyadicGrid_props ht n).2.1 (itoL2.dyadicGrid_props ht n).2.2
  choose ξ'' hξ'' hξ2'' hInt hVal using fun n =>
    itoL2.exists_refine_elementary x (hs n).1 (hs n).2.1 (hs n).2.2 (hm n) (h0 n) (hl n)
      (hsub n) (hξ n) (hξ2 n)
  refine ⟨k'', s'', ξ'', fun n => ⟨hm n, h0 n, hl n⟩, hξ'', hξ2'', fun n i =>
    cell_le_of_sub_dyadicGrid ht n (hm n) (h0 n) (hl n) (hsubd n) i, ?_, ?_⟩
  · refine hD.congr fun n => ?_
    simp only [hVal]
  · refine hL.congr fun n => ?_
    congr 1
    funext ω
    simp only [Pi.sub_apply, hInt]


/-- **Subgoal** (P53.C, local property of the `L²` integral at `τ_R`): if `H(u) = 0` whenever
`u ≤ τ_R`, then `I(t) = 0` almost surely on `{t ≤ τ_R}` (approximate by elementary integrands
and use `{t ≤ τ_R} ∈ 𝓕_t`). -/
theorem ae_eq_zero_of_eq_zero_before_exitTime (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {R : ℝ} (hH : ∀ u ω, ENNReal.ofReal u ≤ CanonicalWienerSpace.exitTime R ω → H u ω = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) {I : CanonicalWienerSpace d T → ℝ} (hI : IsL2ItoIntegral x H t I) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      ENNReal.ofReal t ≤ CanonicalWienerSpace.exitTime R ω → I ω = 0 := by
  set P := CanonicalWienerSpace.P (T := T) x with hPdef
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  have hHp := hI.1
  have hI2 := hI.2.1
  have hE := hI.2.2.1
  -- fine approximations, then stop them at `τ_R`
  obtain ⟨k, s, ξ, hs, hξ, hξ2, hmesh, hD, hL⟩ := exists_fine_elementary x ht.1 hI
  choose ξ' hξ' hξ2' hzero hval using fun n =>
    exists_stopped_elementary x hH (hs n).1 (hs n).2.1 (hs n).2.2 (hmesh n) (hξ n) (hξ2 n)
  set A : Set (CanonicalWienerSpace d T) :=
    {ω | ENNReal.ofReal t ≤ CanonicalWienerSpace.exitTime R ω} with hAdef
  have hA : MeasurableSet A := itoL2.naturalSigma_le t _ (measurableSet_le_exitTime R ht)
  set E : ℕ → CanonicalWienerSpace d T → ℝ := fun n =>
    IsItoIntegral.elementaryIntegral (s n) (ξ n) with hEdef
  set E' : ℕ → CanonicalWienerSpace d T → ℝ := fun n =>
    IsItoIntegral.elementaryIntegral (s n) (ξ' n) with hE'def
  set V : ℕ → ℝ → CanonicalWienerSpace d T → Rd d := fun n =>
    IsItoIntegral.elementaryValue (s n) (ξ n) with hVdef
  set V' : ℕ → ℝ → CanonicalWienerSpace d T → Rd d := fun n =>
    IsItoIntegral.elementaryValue (s n) (ξ' n) with hV'def
  set D : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖V n u ω - H u ω‖ₑ ^ 2) ∂P with hDdef
  set W : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, (∫⁻ u in Ioc 0 t,
    (if CanonicalWienerSpace.exitTime R ω < ENNReal.ofReal u ∧
        ENNReal.ofReal u ≤ CanonicalWienerSpace.exitTime R ω + ENNReal.ofReal (t / 2 ^ n)
      then ‖H u ω‖ₑ ^ 2 else 0)) ∂P with hWdef
  have hδ : Tendsto (fun n : ℕ => t / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hW : Tendsto W atTop (𝓝 0) := tendsto_lintegral_exitTime_window x R hHp hE hδ
  have hEm : ∀ n, MemLp (E n) 2 P := fun n =>
    itoL2.memLp_elementaryIntegral x (hs n).1 (hs n).2.1 ((hs n).2.2.le.trans ht.2) (hξ n)
      (hξ2 n)
  have he : Tendsto (fun n => ∫⁻ ω, ‖E n ω - I ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) := by
    have h := ((ENNReal.continuous_pow 2).tendsto 0).comp hL
    simp only [Function.comp_def, zero_pow two_ne_zero] at h
    refine h.congr fun n => ?_
    rw [itoL2.eLpNorm_two_sq P _ ((hEm n).sub hI2).aestronglyMeasurable]
    rfl
  -- `E ∫_A |I|² ≤ 2 E|E_n - I|² + 2 (2 D_n + 2 (D_n + W_n))`
  set c : ℝ≥0∞ := ∫⁻ ω, A.indicator (fun ω => ‖I ω‖ₑ ^ 2) ω ∂P with hc
  have hb : ∀ n, c ≤ 2 * ∫⁻ ω, ‖E n ω - I ω‖ₑ ^ 2 ∂P + 2 * (2 * D n + 2 * (D n + W n)) := by
    intro n
    have h1 : ∀ ω, A.indicator (fun ω => ‖I ω‖ₑ ^ 2) ω ≤
        2 * ‖E n ω - I ω‖ₑ ^ 2 + 2 * ‖E n ω - E' n ω‖ₑ ^ 2 := by
      intro ω
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω]
        have h0 : E' n ω = 0 := hzero n ω hω
        have hle : ‖I ω‖ₑ ≤ ‖E n ω - I ω‖ₑ + ‖E n ω - E' n ω‖ₑ := by
          calc ‖I ω‖ₑ = ‖(E n ω - E' n ω) - (E n ω - I ω)‖ₑ := by rw [h0]; ring_nf
            _ ≤ ‖E n ω - E' n ω‖ₑ + ‖E n ω - I ω‖ₑ := enorm_sub_le
            _ = _ := add_comm _ _
        exact (pow_le_pow_left₀ bot_le hle 2).trans (itoL2.ennreal_add_sq_le _ _)
      · rw [indicator_of_notMem hω]; exact bot_le
    have hmE : AEMeasurable (fun ω => 2 * ‖E n ω - I ω‖ₑ ^ 2) P :=
      (((hEm n).sub hI2).aestronglyMeasurable.aemeasurable.enorm.pow_const 2).const_mul _
    have h2 : ∫⁻ ω, ‖E n ω - E' n ω‖ₑ ^ 2 ∂P =
        ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖V n u ω - V' n u ω‖ₑ ^ 2) ∂P :=
      itoL2.lintegral_elementaryIntegral_sub_sq x ht (hs n).1 (hs n).2.1 (hs n).2.2 (hs n).1
        (hs n).2.1 (hs n).2.2 (hξ n) (hξ' n) (hξ2 n) (hξ2' n)
    have hm := itoL2.aemeasurable_lintegral_sub_of_isProgressive x t
      (itoL2.isProgressive_elementaryValue (hξ n)) hHp
    have h3 := itoL2.lintegral_sub_sq_le_two_mul P (volume.restrict (Ioc 0 t))
      (f := V n) (g := H) (h := V' n) hm.1 hm.2
    have h4 : ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖H u ω - V' n u ω‖ₑ ^ 2) ∂P ≤ D n + W n := by
      calc ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖H u ω - V' n u ω‖ₑ ^ 2) ∂P
          ≤ ∫⁻ ω, (∫⁻ u in Ioc 0 t, (‖V n u ω - H u ω‖ₑ ^ 2 +
              (if CanonicalWienerSpace.exitTime R ω < ENNReal.ofReal u ∧
                ENNReal.ofReal u ≤ CanonicalWienerSpace.exitTime R ω + ENNReal.ofReal (t / 2 ^ n)
              then ‖H u ω‖ₑ ^ 2 else 0))) ∂P := by
            refine lintegral_mono fun ω => lintegral_mono fun u => ?_
            rw [enorm_sub_rev]
            exact hval n u ω
        _ = D n + W n := by
            rw [← lintegral_add_left' hm.1]
            refine lintegral_congr fun ω => ?_
            exact lintegral_add_left' (hm.2 ω) _
    calc c ≤ ∫⁻ ω, (2 * ‖E n ω - I ω‖ₑ ^ 2 + 2 * ‖E n ω - E' n ω‖ₑ ^ 2) ∂P :=
          lintegral_mono h1
      _ = 2 * ∫⁻ ω, ‖E n ω - I ω‖ₑ ^ 2 ∂P + 2 * ∫⁻ ω, ‖E n ω - E' n ω‖ₑ ^ 2 ∂P := by
          rw [lintegral_add_left' hmE, lintegral_const_mul' _ _ (by simp),
            lintegral_const_mul' _ _ (by simp)]
      _ ≤ _ := by
          rw [h2]
          gcongr
          exact h3.trans (by gcongr)
  have hlim : Tendsto (fun n => 2 * ∫⁻ ω, ‖E n ω - I ω‖ₑ ^ 2 ∂P +
      2 * (2 * D n + 2 * (D n + W n))) atTop (𝓝 0) := by
    have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by simp
    simpa using (ENNReal.Tendsto.const_mul he (Or.inr h2)).add
      (ENNReal.Tendsto.const_mul ((ENNReal.Tendsto.const_mul hD (Or.inr h2)).add
        (ENNReal.Tendsto.const_mul (hD.add hW) (Or.inr h2))) (Or.inr h2))
  have hc0 : c = 0 := le_antisymm (ge_of_tendsto' hlim hb) bot_le
  have hmI : AEMeasurable (A.indicator fun ω => ‖I ω‖ₑ ^ 2) P :=
    (hI2.aestronglyMeasurable.aemeasurable.enorm.pow_const 2).indicator hA
  filter_upwards [(lintegral_eq_zero_iff' hmI).1 hc0] with ω hω hωA
  rw [Pi.zero_apply, indicator_of_mem (show ω ∈ A from hωA)] at hω
  simpa using hω

/-- **Subgoal** (P53.C/D, indistinguishability from fixed times): two almost surely continuous
processes that agree almost surely on `{t ≤ σ}` for each `t ∈ [0, T]` agree almost surely
simultaneously for all such `t` (rational times and continuity on the interval
`[0, T] ∩ {t ≤ σ}`). -/
theorem ae_forall_of_continuousOn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℝ → Ω → ℝ} {σ : Ω → ℝ≥0∞}
    (hX : ∀ᵐ ω ∂μ, ContinuousOn (fun t => X t ω) (Icc 0 T))
    (hY : ∀ᵐ ω ∂μ, ContinuousOn (fun t => Y t ω) (Icc 0 T))
    (h : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂μ, ENNReal.ofReal t ≤ σ ω → X t ω = Y t ω) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 T, ENNReal.ofReal t ≤ σ ω → X t ω = Y t ω := by
  -- agreement at all rational times simultaneously
  have hQ : ∀ᵐ ω ∂μ, ∀ q : ℚ, (q : ℝ) ∈ Icc 0 T → ENNReal.ofReal q ≤ σ ω →
      X q ω = Y q ω := by
    rw [ae_all_iff]
    intro q
    by_cases hq : (q : ℝ) ∈ Icc 0 T
    · filter_upwards [h q hq] with ω hω
      exact fun _ => hω
    · exact Eventually.of_forall fun ω h' => absurd h' hq
  filter_upwards [hX, hY, hQ] with ω hXω hYω hQω t ht htσ
  -- the rational times in `[0, t]` are dense in `[0, t]`
  set S : Set ℝ := Icc 0 t ∩ range ((↑) : ℚ → ℝ) with hS
  have hSu : S ⊆ Icc 0 t := inter_subset_left
  have heq : EqOn (fun u => X u ω) (fun u => Y u ω) S := by
    rintro u ⟨hu, q, rfl⟩
    exact hQω q ⟨hu.1, hu.2.trans ht.2⟩
      ((ENNReal.ofReal_le_ofReal hu.2).trans htσ)
  have hcl : Icc 0 t ⊆ closure S := by
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · intro u hu
      have hu0 : u = 0 := le_antisymm (h0 ▸ hu.2) hu.1
      refine subset_closure ⟨hu, 0, ?_⟩
      rw [hu0, Rat.cast_zero]
    · rw [← closure_Ioo h0.ne]
      refine closure_minimal ?_ isClosed_closure
      refine (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo).trans ?_
      exact closure_mono (inter_subset_inter_left _ Ioo_subset_Icc_self)
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  exact heq.of_subset_closure (hXω.mono hsub) (hYω.mono hsub) hSu hcl ⟨ht.1, le_rfl⟩

/-- **Subgoal** (P53.C, consistency of the stopped integrals): for `R ≤ R'`, `J^R = J^{R'}` almost
surely on `{t ≤ τ_R}`, simultaneously for `t ∈ [0, T]`. -/
theorem ae_stopped_consistent (x₀ : Rd d) {G : Rd d → Rd d} (_hG : Measurable G) {R R' : ℕ}
    (hRR : R ≤ R') {JR JR' : ℝ → CanonicalWienerSpace d T → ℝ}
    (hJ : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x₀
      (stoppedIntegrand (fun u ω => G (CanonicalWienerSpace.path ω u)) R) t (JR t))
    (hJ' : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x₀
      (stoppedIntegrand (fun u ω => G (CanonicalWienerSpace.path ω u)) R') t (JR' t))
    (hc : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, ContinuousOn (fun t => JR t ω) (Icc 0 T))
    (hc' : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, ContinuousOn (fun t => JR' t ω) (Icc 0 T)) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, ∀ t ∈ Icc 0 T,
      ENNReal.ofReal t ≤ CanonicalWienerSpace.exitTime R ω → JR t ω = JR' t ω := by
  have hRR' : (R : ℝ) ≤ R' := Nat.cast_le.mpr hRR
  -- `J^R - J^{R'}` integrates an integrand vanishing on `{u ≤ τ_R}`
  have hfix : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀,
      ENNReal.ofReal t ≤ CanonicalWienerSpace.exitTime R ω → JR t ω = JR' t ω := by
    intro t ht
    have h := itoL2.isL2ItoIntegral_sub x₀ (hJ t ht) (hJ' t ht)
    have h0 := ae_eq_zero_of_eq_zero_before_exitTime x₀ (R := (R : ℝ)) (fun u ω hu => by
      have hu' := hu.trans (exitTime_mono hRR' ω)
      simp only [stoppedIntegrand, hu, hu']
      simp) ht h
    filter_upwards [h0] with ω hω hτ
    have := hω hτ
    simp only [Pi.sub_apply] at this
    linarith
  exact ae_forall_of_continuousOn (T := T)
    (σ := CanonicalWienerSpace.exitTime (T := T) (R : ℝ)) hc hc' hfix

/-- **Subgoal** (P53.C, gluing): consistent, almost surely continuous `J^R` with `τ_R = ∞` for
some `R` define a continuous `J` with `J = J^R` on `{t ≤ τ_R}` (take `J := J^{R(ω)}` for the least
such `R(ω)`). -/
theorem exists_glued (x₀ : Rd d) (JR : ℕ → ℝ → CanonicalWienerSpace d T → ℝ)
    (hc : ∀ R : ℕ, 1 ≤ R → ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀,
      ContinuousOn (fun t => JR R t ω) (Icc 0 T))
    (hcons : ∀ R R' : ℕ, 1 ≤ R → R ≤ R' → ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀,
      ∀ t ∈ Icc 0 T, ENNReal.ofReal t ≤ CanonicalWienerSpace.exitTime R ω → JR R t ω = JR R' t ω)
    (htop : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, ∃ R : ℕ, 1 ≤ R ∧
      CanonicalWienerSpace.exitTime R ω = ⊤) :
    ∃ J : ℝ → CanonicalWienerSpace d T → ℝ,
      (∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, ContinuousOn (fun t => J t ω) (Icc 0 T)) ∧
      ∀ R : ℕ, 1 ≤ R → ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, ∀ t ∈ Icc 0 T,
        ENNReal.ofReal t ≤ CanonicalWienerSpace.exitTime R ω → J t ω = JR R t ω := by
  classical
  let J : ℝ → CanonicalWienerSpace d T → ℝ := fun t ω =>
    if h : ∃ R : ℕ, 1 ≤ R ∧ CanonicalWienerSpace.exitTime R ω = ⊤ then JR (Nat.find h) t ω else 0
  have hc' : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, ∀ R : ℕ, 1 ≤ R →
      ContinuousOn (fun t => JR R t ω) (Icc 0 T) := by
    refine ae_all_iff.2 fun R => ?_
    by_cases hR : 1 ≤ R
    · filter_upwards [hc R hR] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h => absurd h hR
  have hcons' : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, ∀ R R' : ℕ, 1 ≤ R → R ≤ R' →
      ∀ t ∈ Icc 0 T, ENNReal.ofReal t ≤ CanonicalWienerSpace.exitTime R ω →
        JR R t ω = JR R' t ω := by
    refine ae_all_iff.2 fun R => ae_all_iff.2 fun R' => ?_
    by_cases hR : 1 ≤ R ∧ R ≤ R'
    · filter_upwards [hcons R R' hR.1 hR.2] with ω hω _ _ using hω
    · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ hR
  refine ⟨J, ?_, fun R hR => ?_⟩
  · filter_upwards [hc', htop] with ω hω hex
    have hJ : (fun t => J t ω) = fun t => JR (Nat.find hex) t ω := by
      funext t; simp only [J, dite_eq_left hex]
    rw [hJ]
    exact hω _ (Nat.find_spec hex).1
  · filter_upwards [hcons', htop] with ω hω hex t ht htR
    simp only [J, dite_eq_left hex]
    have h0 := (Nat.find_spec hex)
    rcases le_total R (Nat.find hex) with hle | hle
    · exact (hω R _ hR hle t ht htR).symm
    · exact hω _ R h0.1 hle t ht (by rw [h0.2]; exact le_top)

/-- **Subgoal** (P53.C, the local Itô integral `J`): if `E ∫_0^{T∧τ_R} |G(B(s))|² ds < ∞` for
every `R ≥ 1`, the stopped stochastic integrals `J^R(t) := ∫_0^{t∧τ_R} G(B(s)) dB(s)` are well
defined, consistent under stopping, and (`τ_R ↑ ∞`) define the local Itô integral
`J(t) = ∫_0^t G(B(s)) dB(s)`, `t ∈ [0, T]`. -/
theorem exists_isLocalItoIntegral (x₀ : Rd d) {G : Rd d → Rd d} (hG : Measurable G)
    (h : ∀ R : ℕ, 1 ≤ R → ∫⁻ ω, (∫⁻ u in Ioc 0 T,
      ‖stoppedIntegrand (fun u ω => G (CanonicalWienerSpace.path ω u)) R u ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x₀ < ∞) :
    ∃ J : ℝ → CanonicalWienerSpace d T → ℝ,
      IsLocalItoIntegral x₀ (fun u ω => G (CanonicalWienerSpace.path ω u)) J := by
  -- the stopped integrals `J^R`, in continuous versions
  have hex : ∀ R : ℕ, ∃ JR : ℝ → CanonicalWienerSpace d T → ℝ, 1 ≤ R →
      (∀ t ∈ Icc 0 T, IsL2ItoIntegral x₀
        (stoppedIntegrand (fun u ω => G (CanonicalWienerSpace.path ω u)) R) t (JR t)) ∧
      ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, ContinuousOn (fun t => JR t ω) (Icc 0 T) := by
    intro R
    by_cases hR : 1 ≤ R
    · obtain ⟨JR, h1, h2⟩ := itoL2.exists_continuous_isL2ItoIntegral x₀
        (isProgressive_stoppedIntegrand hG R) (h R hR)
      exact ⟨JR, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ _ => 0, fun h' => absurd h' hR⟩
  choose JR hJR using hex
  -- consistency under stopping
  have hcons : ∀ R R' : ℕ, 1 ≤ R → R ≤ R' → ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀,
      ∀ t ∈ Icc 0 T, ENNReal.ofReal t ≤ CanonicalWienerSpace.exitTime R ω →
        JR R t ω = JR R' t ω := fun R R' hR hRR' =>
    ae_stopped_consistent x₀ hG hRR' (hJR R hR).1 (hJR R' (hR.trans hRR')).1 (hJR R hR).2
      (hJR R' (hR.trans hRR')).2
  have htop : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, ∃ R : ℕ, 1 ≤ R ∧
      CanonicalWienerSpace.exitTime R ω = ⊤ := Eventually.of_forall exists_exitTime_eq_top
  -- glue
  obtain ⟨J, hJc, hJ⟩ := exists_glued x₀ JR (fun R hR => (hJR R hR).2) hcons htop
  exact ⟨J, JR, h, fun R hR => (hJR R hR).1, fun R hR => (hJR R hR).2, hcons, htop, hJc, hJ⟩

/-- **Subgoal** (P53.D, the integrand `g(B(η(u)))` is the elementary integrand on the grid of
`π`): for each path, `elementaryValue π.t (g(B(t_j)))` agrees with `g(B(η(u)))` for a.e.
`u ∈ (0, T]` (they differ only at grid points). -/
theorem elementaryValue_eta_ae_eq (π : Partition T) (g : Rd d → Rd d)
    (ω : CanonicalWienerSpace d T) :
    ∀ᵐ u ∂(volume.restrict (Ioc 0 T)), IsItoIntegral.elementaryValue π.t
        (fun j ω => g (CanonicalWienerSpace.path ω (π.t j.castSucc))) u ω =
      g (CanonicalWienerSpace.path ω (π.eta u)) := by
  have hfin : ∀ᵐ u ∂(volume.restrict (Ioc 0 T)), u ∉ range π.t :=
    ae_restrict_of_ae ((Set.finite_range π.t).countable.ae_notMem volume)
  filter_upwards [hfin, ae_restrict_mem measurableSet_Ioc] with u hu huI
  have huT : u ∈ Ico 0 T := ⟨huI.1.le, lt_of_le_of_ne huI.2 fun h =>
    hu ⟨Fin.last _, by rw [π.t_last, h]⟩⟩
  obtain ⟨i, hi⟩ := π.exists_mem_Ico huT
  have hiu : u ∈ Ioc (π.t i.castSucc) (π.t i.succ) :=
    ⟨lt_of_le_of_ne hi.1 fun h => hu ⟨_, h⟩, hi.2.le⟩
  rw [π.eta_of_mem_Ico hi]
  unfold IsItoIntegral.elementaryValue
  rw [Finset.sum_eq_single i]
  · rw [indicator_of_mem hiu]; rfl
  · intro j _ hji
    refine indicator_of_notMem (fun hj => π.cells_disjoint hji.symm hi ?_) _
    exact ⟨hj.1.le, lt_of_le_of_ne hj.2 fun h => hu ⟨_, h.symm⟩⟩
  · simp

/-- **Subgoal** (P53.D, `g(B(η(u)))` is progressive) for continuous `g` (`η(u) ≤ u`). -/
theorem isProgressive_comp_eta (π : Partition T) {g : Rd d → Rd d} (hg : Continuous g) :
    IsProgressive (fun u (ω : CanonicalWienerSpace d T) =>
      g (CanonicalWienerSpace.path ω (π.eta u))) := by
  have := @itoL2.measurable_path_naturalSigma
  classical
  intro r hr
  let _ : MeasurableSpace (Icc (0 : ℝ) r × CanonicalWienerSpace d T) :=
    MeasurableSpace.prod inferInstance (IsItoIntegral.naturalSigma d T r)
  set S : Finset ℝ := insert 0 (Finset.univ.image π.left) with hS
  have hS0 : ∀ v ∈ S, 0 ≤ v := by
    intro v hv
    rcases Finset.mem_insert.1 hv with h | h
    · exact h.ge
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h
      exact (π.t_mem _).1
  have hnot : ∀ u, (¬ ∃ i : Fin π.m, u ∈ Ico (π.left i) (π.right i)) → π.eta u = 0 := by
    intro u hu
    unfold Partition.eta
    exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h => hu ⟨i, h⟩) _
  have hmemS : ∀ u, π.eta u ∈ S := by
    intro u
    by_cases h : ∃ i : Fin π.m, u ∈ Ico (π.left i) (π.right i)
    · obtain ⟨i, hi⟩ := h
      rw [π.eta_of_mem_Ico hi]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · rw [hnot u h]; exact Finset.mem_insert_self _ _
  have hle : ∀ u, 0 ≤ u → π.eta u ≤ u := by
    intro u hu
    by_cases h : ∃ i : Fin π.m, u ∈ Ico (π.left i) (π.right i)
    · obtain ⟨i, hi⟩ := h
      exact (π.eta_le_of_mem_Ico hi).1
    · rw [hnot u h]; exact hu
  have hrep : (fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T =>
      g (CanonicalWienerSpace.path p.2 (π.eta p.1))) =
      fun p => ∑ v ∈ S, if π.eta p.1 = v then g (CanonicalWienerSpace.path p.2 v) else 0 := by
    funext p
    rw [Finset.sum_ite_eq, ite_eq_left (hmemS _)]
  rw [hrep]
  refine Finset.measurable_fun_sum _ fun v hv => ?_
  by_cases hvr : v ≤ r
  · have hs : MeasurableSet {p : Icc (0 : ℝ) r × CanonicalWienerSpace d T | π.eta p.1 = v} :=
      (measurableSet_singleton v).preimage
        (π.measurable_eta.comp (measurable_subtype_coe.comp measurable_fst))
    exact Measurable.ite hs (hg.measurable.comp
      ((itoL2.measurable_path_naturalSigma (hS0 v hv) hvr).comp measurable_snd)) measurable_const
  · have h0 : (fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T =>
        if π.eta p.1 = v then g (CanonicalWienerSpace.path p.2 v) else 0) = fun _ => 0 := by
      funext p
      rw [ite_eq_right]
      intro h
      exact hvr (h ▸ (hle _ p.1.2.1).trans p.1.2.2)
    rw [h0]; exact measurable_const

/-- **Subgoal** (P53.D, `S` as an elementary integral): the Itô Riemann sum is the elementary
integral on the grid `min(t_j, t)` with coefficients `g(B(t_j))`. -/
theorem itoRiemannSum_eq_elementaryIntegral (π : Partition T) (g : Rd d → Rd d) (t : ℝ)
    (ω : CanonicalWienerSpace d T) :
    itoRiemannSum π g t ω = IsItoIntegral.elementaryIntegral (fun j => min (π.t j) t)
      (fun j ω => g (CanonicalWienerSpace.path ω (π.t j.castSucc))) ω := by
  rfl

/-- **Subgoal** (P53.D, the `L²` integral only sees the integrand a.e. in time): if `H = H'` for
a.e. `u ∈ (0, t]` on every path and `H'` is progressive, an integral of `H` is one of `H'`. -/
theorem isL2ItoIntegral_congr_integrand (x : Rd d) {H H' : ℝ → CanonicalWienerSpace d T → Rd d}
    {t : ℝ} {I : CanonicalWienerSpace d T → ℝ} (hI : IsL2ItoIntegral x H t I)
    (hH' : IsProgressive H') (h : ∀ ω, ∀ᵐ u ∂(volume.restrict (Ioc 0 t)), H u ω = H' u ω) :
    IsL2ItoIntegral x H' t I := by
  obtain ⟨hP, hm, hfin, k, s, ξ, hs, hξ, hξm, hconv, hI⟩ := hI
  refine ⟨hH', hm, ?_, k, s, ξ, hs, hξ, hξm, ?_, hI⟩
  · refine lt_of_eq_of_lt (lintegral_congr fun ω => ?_) hfin
    exact lintegral_congr_ae ((h ω).mono fun u hu => by simp only [hu])
  · refine hconv.congr fun n => lintegral_congr fun ω => ?_
    exact lintegral_congr_ae ((h ω).mono fun u hu => by simp only [hu])

/-- **Subgoal** (P53.D, helper): under `ℙ_x` the path starts at `x`: `B(0) = x` a.s. (each
`W^i_0 = 0` a.s.). -/
theorem ae_B_zero_eq (x : Rd d) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, CanonicalWienerSpace.B 0 ω = x := by
  obtain ⟨Ω', _, Q, W, hW, hQ, hB, hind, hP⟩ := CanonicalWienerSpace.isLaw_P (T := T) x
  have hG : AEMeasurable (fun ω' => CanonicalWienerSpace.ofCoords (T := T) x
      (fun i t => W i t ω') fun i => hW i ω') Q := by
    refine CanonicalWienerSpace.aemeasurable_of_aemeasurable_eval fun r => ?_
    simp only [CanonicalWienerSpace.ofCoords, ContinuousMap.coe_mk]
    exact aemeasurable_const.add (Finset.aemeasurable_fun_sum _ fun i _ =>
      ((hB i).toIsPreBrownianReal.aemeasurable _).smul_const _)
  rw [hP, ae_map_iff hG (measurableSet_eq_fun (measurable_B 0) measurable_const)]
  have h0 : ∀ᵐ ω' ∂Q, ∀ i, W i 0 ω' = 0 :=
    ae_all_iff.2 fun i => (hB i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [h0] with ω' hω'
  have h0I : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  simp [CanonicalWienerSpace.B, h0I, CanonicalWienerSpace.ofCoords, hω']

/-- **Subgoal** (P53.D, the coefficients `g(B(t_j))` are adapted and in `L²` for Lipschitz `g`
(Gaussian moments)). -/
theorem memLp_comp_path_of_lipschitz (x : Rd d) {g : Rd d → Rd d} {K : ℝ≥0}
    (hg : LipschitzWith K g) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Measurable[IsItoIntegral.naturalSigma d T s]
        (fun ω : CanonicalWienerSpace d T => g (CanonicalWienerSpace.path ω s)) ∧
      MemLp (fun ω : CanonicalWienerSpace d T => g (CanonicalWienerSpace.path ω s)) 2
        (CanonicalWienerSpace.P (T := T) x) := by
  refine ⟨hg.continuous.measurable.comp (itoL2.measurable_path_naturalSigma hs.1 le_rfl), ?_⟩
  have := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  obtain ⟨hD2, -, -⟩ := proposition_5_3.increment_moments x le_rfl hs.1 hs.2
  have hf : MemLp (fun ω : CanonicalWienerSpace d T =>
      g (CanonicalWienerSpace.path ω s) - g x) 2 (CanonicalWienerSpace.P (T := T) x) := by
    refine hD2.of_le_mul (c := K) ?_ ?_
    · exact ((hg.continuous.measurable.comp (proposition_5_3.measurable_B s)).sub
        measurable_const).aestronglyMeasurable
    · filter_upwards [proposition_5_3.ae_B_zero_eq x (hs.1.trans hs.2)] with ω hω
      rw [hω, ← dist_eq_norm, ← dist_eq_norm]
      exact hg.dist_le_mul _ _
  convert hf.add (memLp_const (g x)) using 1
  funext ω; simp

/-- **Subgoal** (P53.D, `S_n^m` is an elementary integral): since the integrand is a
predictable step process, `S(t) = ∫_0^t g(B(η(s))) dB(s)` (the paper's
`S_n^m(t) = ∫_0^t ∇F_m(B(η_n(s))) dB(s)`). -/
theorem isL2ItoIntegral_itoRiemannSum (x : Rd d) (π : Partition T) {g : Rd d → Rd d}
    (hg : Continuous g) (hgb : ∃ C, ∀ y, ‖g y‖ ≤ C) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsL2ItoIntegral x (fun u ω => g (CanonicalWienerSpace.path ω (π.eta u))) t
      (itoRiemannSum π g t) := by
  obtain ⟨C, hC⟩ := hgb
  have h0 : ∀ j : Fin π.m, 0 ≤ π.t j.castSucc := fun j =>
    π.t_zero ▸ π.strictMono.monotone (Fin.zero_le _)
  have hξ : ∀ j : Fin π.m, Measurable[IsItoIntegral.naturalSigma d T (π.t j.castSucc)]
      (fun ω : CanonicalWienerSpace d T => g (CanonicalWienerSpace.path ω (π.t j.castSucc))) :=
    fun j => hg.measurable.comp (itoL2.measurable_path_naturalSigma (h0 j) le_rfl)
  have hξ2 : ∀ j : Fin π.m, MemLp
      (fun ω : CanonicalWienerSpace d T => g (CanonicalWienerSpace.path ω (π.t j.castSucc))) 2
      (CanonicalWienerSpace.P (T := T) x) := fun j =>
    itoL2.memLp_two_of_bounded x ((hξ j).mono (itoL2.naturalSigma_le _) le_rfl) fun ω => hC _
  have hI := itoL2.isL2ItoIntegral_elementary x ht π.strictMono.monotone π.t_zero
    (π.t_last.symm ▸ ht.2) π.t_last.le hξ hξ2
  have he : itoRiemannSum π g t = IsItoIntegral.elementaryIntegral (fun j => min (π.t j) t)
      (fun j ω => g (CanonicalWienerSpace.path ω (π.t j.castSucc))) :=
    funext (itoRiemannSum_eq_elementaryIntegral π g t)
  rw [he]
  exact isL2ItoIntegral_congr_integrand x hI (isProgressive_comp_eta π hg) fun ω =>
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2)
      (elementaryValue_eta_ae_eq π g ω)

/-- **Subgoal** (P53.D, helper): `E |B(t) - B(s)|² = d (t - s)` for `0 ≤ s ≤ t ≤ T`
(`∫⁻` form; the second moment of a Brownian increment). -/
theorem lintegral_increment_sq (x : Rd d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ∫⁻ ω, ‖CanonicalWienerSpace.B t ω - CanonicalWienerSpace.B s ω‖ₑ ^ 2
      ∂CanonicalWienerSpace.P (T := T) x = ENNReal.ofReal (d * (t - s)) := by
  obtain ⟨hD2, -, hcov⟩ := increment_moments x hs hst ht
  set P := CanonicalWienerSpace.P (T := T) x
  set D : CanonicalWienerSpace d T → Rd d :=
    fun ω => CanonicalWienerSpace.B t ω - CanonicalWienerSpace.B s ω with hD
  have hcoord : ∀ i, Integrable (fun ω => Rd.coord i (D ω) ^ 2) P := fun i =>
    (hD2.inner_const _).integrable_sq
  have hint : ∫ ω, ‖D ω‖ ^ 2 ∂P = d * (t - s) := by
    simp_rw [norm_sq_eq_sum_coord]
    rw [integral_finsetSum _ fun i _ => hcoord i]
    have : ∀ i, ∫ ω, Rd.coord i (D ω) ^ 2 ∂P = t - s := fun i => by
      have := hcov i i
      simpa [sq] using this
    simp [this]
    ring
  have hnn : 0 ≤ᵐ[P] fun ω => ‖D ω‖ ^ 2 := Filter.Eventually.of_forall fun _ => by positivity
  have hI : Integrable (fun ω => ‖D ω‖ ^ 2) P := by
    simp_rw [norm_sq_eq_sum_coord]
    exact integrable_finsetSum _ fun i _ => hcoord i
  rw [← hint, ofReal_integral_eq_lintegral_ofReal hI hnn]
  refine lintegral_congr fun ω => ?_
  show _ = ENNReal.ofReal (‖D ω‖ ^ 2)
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Subgoal** (P53.D, helper): the pathwise bound `E |B(η(u)) - B(u)|² ≤ d |π|` for
`u ∈ [0, T)`. -/
theorem lintegral_eta_sub_sq_le (x : Rd d) (π : Partition T) {u : ℝ} (hu : u ∈ Ico 0 T) :
    ∫⁻ ω, ‖CanonicalWienerSpace.path ω (π.eta u) - CanonicalWienerSpace.path ω u‖ₑ ^ 2
      ∂CanonicalWienerSpace.P (T := T) x ≤ ENNReal.ofReal (d * π.mesh) := by
  obtain ⟨i, hi⟩ := π.exists_mem_Ico hu
  obtain ⟨h1, h2⟩ := π.eta_le_of_mem_Ico hi
  have hη := π.eta_of_mem_Ico hi
  have h0 : 0 ≤ π.eta u := by rw [hη]; exact (π.t_mem _).1
  have key := lintegral_increment_sq (T := T) x h0 h1 hu.2.le
  simp_rw [CanonicalWienerSpace.path]
  have : ∀ ω : CanonicalWienerSpace d T,
      ‖CanonicalWienerSpace.B (π.eta u) ω - CanonicalWienerSpace.B u ω‖ₑ =
      ‖CanonicalWienerSpace.B u ω - CanonicalWienerSpace.B (π.eta u) ω‖ₑ := fun ω => by
    rw [← enorm_neg, neg_sub]
  simp_rw [this]
  rw [key]
  exact ENNReal.ofReal_le_ofReal (by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    exact mul_le_mul_of_nonneg_left h2 this)

/-- **Subgoal** (P53.D, helper): for measurable `η : ℝ → ℝ`, the process
`(u, ω) ↦ |ω(proj η(u)) - ω(proj u)|²` is jointly measurable on `ℝ × Ω` (`ω(proj u)` is
continuous in `u` and measurable in `ω`; `proj` is the projection onto `[0, T]`, which agrees
with `B(u)` on `[0, T]`). -/
theorem measurable_sq_sub_proj {d : ℕ} (hT : 0 ≤ T) {η : ℝ → ℝ} (hη : Measurable η) :
    Measurable (Function.uncurry fun (u : ℝ) (ω : CanonicalWienerSpace d T) =>
      ‖ω (Set.projIcc 0 T hT (η u)) - ω (Set.projIcc 0 T hT u)‖ₑ ^ 2) := by
  have hE : Measurable (Function.uncurry fun (u : ℝ) (ω : CanonicalWienerSpace d T) =>
      ω (Set.projIcc 0 T hT u)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => ω.continuous.comp (continuous_projIcc (h := hT)))
      fun u => ContinuousMap.measurable_eval _
  have h1 : Measurable (fun p : ℝ × CanonicalWienerSpace d T => p.2 (Set.projIcc 0 T hT (η p.1))) :=
    hE.comp ((hη.comp measurable_fst).prodMk measurable_snd)
  exact (h1.sub hE).enorm.pow_const 2

/-- **Subgoal** (P53.D, the last step of the BDG bound):
`E ∫_0^T |B(η(s)) - B(s)|² ds ≤ d T |π|` (the source of `C_{d,T} |π_n|`). -/
theorem lintegral_path_eta_sub_le (x : Rd d) (π : Partition T) :
    ∫⁻ ω, (∫⁻ u in Ioc 0 T,
        ‖CanonicalWienerSpace.path ω (π.eta u) - CanonicalWienerSpace.path ω u‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x ≤ ENNReal.ofReal (d * T * π.mesh) := by
  have hT : 0 ≤ T := by
    have h := π.t_mem 0
    rw [π.t_zero] at h
    exact h.1.trans h.2
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set P := CanonicalWienerSpace.P (T := T) x
  have hB : ∀ (ω : CanonicalWienerSpace d T) {t : ℝ} (ht : t ∈ Icc 0 T),
      CanonicalWienerSpace.path ω t = ω (Set.projIcc 0 T hT t) := fun ω t ht => by
    simp [CanonicalWienerSpace.path, CanonicalWienerSpace.B, ht, Set.projIcc_of_mem hT ht]
  -- replace `B` by the continuous-in-`u` version on `Ioc 0 T`
  have hcongr : ∀ ω : CanonicalWienerSpace d T,
      ∫⁻ u in Ioc 0 T,
        ‖CanonicalWienerSpace.path ω (π.eta u) - CanonicalWienerSpace.path ω u‖ₑ ^ 2 =
      ∫⁻ u in Ioc 0 T, ‖ω (Set.projIcc 0 T hT (π.eta u)) - ω (Set.projIcc 0 T hT u)‖ₑ ^ 2 :=
    fun ω => setLIntegral_congr_fun measurableSet_Ioc fun u hu => by
      rw [hB ω (π.eta_mem_Icc u), hB ω ⟨hu.1.le, hu.2⟩]
  simp_rw [hcongr]
  rw [lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Ioc 0 T))
    (f := fun ω u => ‖ω (Set.projIcc 0 T hT (π.eta u)) - ω (Set.projIcc 0 T hT u)‖ₑ ^ 2)
    ((measurable_sq_sub_proj hT π.measurable_eta).comp measurable_swap).aemeasurable]
  have hae : ∀ᵐ u ∂(volume.restrict (Ioc 0 T)), u ≠ T :=
    ae_restrict_of_ae (by simp [ae_iff])
  calc ∫⁻ u in Ioc 0 T, ∫⁻ ω, ‖ω (Set.projIcc 0 T hT (π.eta u)) -
          ω (Set.projIcc 0 T hT u)‖ₑ ^ 2 ∂P
      ≤ ∫⁻ u in Ioc 0 T, ENNReal.ofReal (d * π.mesh) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with u hu hne
        have hu' : u ∈ Ico 0 T := ⟨hu.1.le, lt_of_le_of_ne hu.2 hne⟩
        refine le_trans (le_of_eq (lintegral_congr fun ω => ?_))
          (lintegral_eta_sub_sq_le x π hu')
        rw [hB ω (π.eta_mem_Icc u), hB ω ⟨hu.1.le, hu.2⟩]
    _ = ENNReal.ofReal (d * T * π.mesh) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul
          (mul_nonneg (Nat.cast_nonneg d) π.mesh_nonneg)]
        congr 1
        ring

/-- **Subgoal** (P53.D, `g(B(u))` is progressive) for continuous `g` (a special case of
`isProgressive_comp_path_of_measurable`). -/
theorem isProgressive_comp_path {g : Rd d → Rd d} (hg : Continuous g) :
    IsProgressive (fun u (ω : CanonicalWienerSpace d T) => g (CanonicalWienerSpace.path ω u)) := by
  exact isProgressive_comp_path_of_measurable hg.measurable

/-- **Subgoal** (P53.D, finite energy of `g(B)` for Lipschitz `g`): `|g(y)| ≤ |g(0)| + K|y|` and
`E|B(u)|² = |x|² + d u` give `E ∫_0^T |g(B(u))|² du < ∞`. -/
theorem lintegral_comp_path_sq_lt_top (x : Rd d) {g : Rd d → Rd d} {K : ℝ≥0}
    (hg : LipschitzWith K g) :
    ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖g (CanonicalWienerSpace.path ω u)‖ₑ ^ 2)
      ∂CanonicalWienerSpace.P (T := T) x < ∞ := by
  have := @lintegral_increment_sq
  have := @ae_B_zero_eq
  rcases le_or_gt T 0 with hT | hT
  · simp [Ioc_eq_empty_of_le hT]
  set P := CanonicalWienerSpace.P (T := T) x
  have := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set c : ℝ := ‖g x‖ with hc
  set A : ℝ≥0∞ := ENNReal.ofReal (2 * c ^ 2) with hA
  set C : ℝ≥0∞ := ENNReal.ofReal (2 * (K : ℝ) ^ 2) with hC
  have hpt : ∀ y : Rd d, ‖g y‖ₑ ^ 2 ≤ A + C * ‖y - x‖ₑ ^ 2 := by
    intro y
    have h1 : ‖g y‖ ≤ c + K * ‖y - x‖ := by
      have h := hg.dist_le_mul y x
      rw [dist_eq_norm, dist_eq_norm] at h
      linarith [norm_sub_norm_le (g y) (g x)]
    have h2 : ‖g y‖ ^ 2 ≤ 2 * c ^ 2 + 2 * (K : ℝ) ^ 2 * ‖y - x‖ ^ 2 := by
      have h3 : ‖g y‖ ^ 2 ≤ (c + K * ‖y - x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (c - K * ‖y - x‖)]
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), hA, hC, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h2
  set Φ : CanonicalWienerSpace d T × ℝ → ℝ≥0∞ := fun q =>
    ‖q.1 (projIcc 0 T hT.le q.2) - q.1 (projIcc 0 T hT.le 0)‖ₑ ^ 2 with hΦdef
  have hΦ : Measurable Φ := by
    have hc1 : Continuous fun q : CanonicalWienerSpace d T × ℝ => q.1 (projIcc 0 T hT.le q.2) :=
      continuous_fst.eval ((continuous_projIcc).comp continuous_snd)
    have hc2 : Continuous fun q : CanonicalWienerSpace d T × ℝ => q.1 (projIcc 0 T hT.le 0) :=
      continuous_fst.eval continuous_const
    exact ((hc1.sub hc2).measurable.enorm).pow_const 2
  have hBΦ : ∀ ω, ∀ u ∈ Ioc 0 T,
      ‖CanonicalWienerSpace.B u ω - CanonicalWienerSpace.B 0 ω‖ₑ ^ 2 = Φ (ω, u) := by
    intro ω u hu
    have huI : u ∈ Icc 0 T := Ioc_subset_Icc_self hu
    have h0I : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    simp only [hΦdef, CanonicalWienerSpace.B, huI, h0I, dite_true, projIcc_of_mem hT.le huI,
      projIcc_of_mem hT.le h0I]
  have hI : ∫⁻ ω, (∫⁻ u in Ioc 0 T,
      ‖CanonicalWienerSpace.B u ω - CanonicalWienerSpace.B 0 ω‖ₑ ^ 2) ∂P ≤
        ENNReal.ofReal (d * T) * volume (Ioc 0 T) := by
    calc ∫⁻ ω, (∫⁻ u in Ioc 0 T,
          ‖CanonicalWienerSpace.B u ω - CanonicalWienerSpace.B 0 ω‖ₑ ^ 2) ∂P
        = ∫⁻ ω, (∫⁻ u in Ioc 0 T, Φ (ω, u)) ∂P :=
          lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Ioc
            fun u hu => hBΦ ω u hu
      _ = ∫⁻ u in Ioc 0 T, ∫⁻ ω, Φ (ω, u) ∂P :=
          lintegral_lintegral_swap (f := fun ω u => Φ (ω, u)) hΦ.aemeasurable
      _ = ∫⁻ u in Ioc 0 T, ENNReal.ofReal (d * u) := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
          rw [← sub_zero u, ← lintegral_increment_sq x le_rfl hu.1.le hu.2, sub_zero]
          exact lintegral_congr fun ω => (hBΦ ω u hu).symm
      _ ≤ ∫⁻ u in Ioc 0 T, ENNReal.ofReal (d * T) :=
          setLIntegral_mono' measurableSet_Ioc fun u hu =>
            ENNReal.ofReal_le_ofReal (by gcongr; exact hu.2)
      _ = ENNReal.ofReal (d * T) * volume (Ioc 0 T) := setLIntegral_const _ _
  calc ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖g (CanonicalWienerSpace.path ω u)‖ₑ ^ 2) ∂P
      ≤ ∫⁻ ω, (∫⁻ u in Ioc 0 T, (A + C *
          ‖CanonicalWienerSpace.B u ω - CanonicalWienerSpace.B 0 ω‖ₑ ^ 2)) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_B_zero_eq x hT.le] with ω hω
        refine lintegral_mono fun u => ?_
        rw [hω]
        exact hpt _
    _ = A * volume (Ioc 0 T) + C * ∫⁻ ω, (∫⁻ u in Ioc 0 T,
          ‖CanonicalWienerSpace.B u ω - CanonicalWienerSpace.B 0 ω‖ₑ ^ 2) ∂P := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have : ∀ ω : CanonicalWienerSpace d T, (∫⁻ u in Ioc 0 T, (A + C *
            ‖CanonicalWienerSpace.B u ω - CanonicalWienerSpace.B 0 ω‖ₑ ^ 2)) =
            A * volume (Ioc 0 T) + C * ∫⁻ u in Ioc 0 T,
              ‖CanonicalWienerSpace.B u ω - CanonicalWienerSpace.B 0 ω‖ₑ ^ 2 := fun ω => by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp_rw [this]
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ < ∞ := by
        refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hI.trans_lt
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_))⟩ <;>
        simp

/-- **Subgoal** (P53.D, existence of `J_m`): for globally Lipschitz `g` (the paper's `∇F_m`,
`F_m ∈ C^2_b`), `J_m(t) = ∫_0^t g(B(s)) dB(s)` exists as an `L²` stochastic integral with
continuous paths on `[0, T]`. -/
theorem exists_isL2ItoIntegral_of_lipschitz (x : Rd d) {g : Rd d → Rd d} {K : ℝ≥0}
    (hg : LipschitzWith K g) :
    ∃ J : ℝ → CanonicalWienerSpace d T → ℝ,
      (∀ t ∈ Icc 0 T, IsL2ItoIntegral x (fun u ω => g (CanonicalWienerSpace.path ω u)) t (J t)) ∧
      ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ContinuousOn (fun t => J t ω) (Icc 0 T) := by
  exact itoL2.exists_continuous_isL2ItoIntegral x (isProgressive_comp_path hg.continuous)
    (lintegral_comp_path_sq_lt_top x hg)

/-- **Subgoal** (P53.D, `S` is an `L²` integral also for unbounded Lipschitz `g`, the case
needed in the BDG bound for `S_n^m - J_m`). -/
theorem isL2ItoIntegral_itoRiemannSum_of_lipschitz (x : Rd d) (π : Partition T)
    {g : Rd d → Rd d} {K : ℝ≥0} (hg : LipschitzWith K g) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsL2ItoIntegral x (fun u ω => g (CanonicalWienerSpace.path ω (π.eta u))) t
      (itoRiemannSum π g t) := by
  have hmem : ∀ j : Fin π.m, π.t j.castSucc ∈ Icc 0 T := fun j => π.t_mem _
  have hξ : ∀ j : Fin π.m, Measurable[IsItoIntegral.naturalSigma d T (π.t j.castSucc)]
      (fun ω : CanonicalWienerSpace d T => g (CanonicalWienerSpace.path ω (π.t j.castSucc))) :=
    fun j => (memLp_comp_path_of_lipschitz x hg (hmem j)).1
  have hξ2 : ∀ j : Fin π.m, MemLp
      (fun ω : CanonicalWienerSpace d T => g (CanonicalWienerSpace.path ω (π.t j.castSucc))) 2
      (CanonicalWienerSpace.P (T := T) x) := fun j =>
    (memLp_comp_path_of_lipschitz x hg (hmem j)).2
  have hI := itoL2.isL2ItoIntegral_elementary x ht π.strictMono.monotone π.t_zero
    (π.t_last.symm ▸ ht.2) π.t_last.le hξ hξ2
  have he : itoRiemannSum π g t = IsItoIntegral.elementaryIntegral (fun j => min (π.t j) t)
      (fun j ω => g (CanonicalWienerSpace.path ω (π.t j.castSucc))) :=
    funext (itoRiemannSum_eq_elementaryIntegral π g t)
  rw [he]
  exact isL2ItoIntegral_congr_integrand x hI (isProgressive_comp_eta π hg.continuous) fun ω =>
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2)
      (elementaryValue_eta_ae_eq π g ω)

/-- **Subgoal** (P53.D, `S` has continuous paths on `[0, T]`). -/
theorem continuousOn_itoRiemannSum (π : Partition T) (g : Rd d → Rd d)
    (ω : CanonicalWienerSpace d T) :
    ContinuousOn (fun t => itoRiemannSum π g t ω) (Icc 0 T) := by
  have hp := theorem_5_2.continuousOn_path ω
  have hT : 0 ≤ T := π.nonneg
  have hmin : ∀ r ∈ Icc 0 T,
      ContinuousOn (fun t => CanonicalWienerSpace.path ω (min r t)) (Icc 0 T) :=
    fun r hr => hp.comp (continuous_const.min continuous_id).continuousOn fun t ht =>
      ⟨le_min hr.1 ht.1, (min_le_right _ _).trans ht.2⟩
  unfold itoRiemannSum
  refine continuousOn_finsetSum _ fun i _ => continuousOn_const.inner ?_
  exact (hmin _ (π.t_mem _)).sub (hmin _ (π.t_mem _))

/-- **Subgoal** (P53.D, Lipschitz step of the BDG bound):
`E ∫_0^T |g(B(η(u))) - g(B(u))|² du ≤ K² d T |π|`. -/
theorem lintegral_lipschitz_comp_sub_le (x : Rd d) (π : Partition T) {g : Rd d → Rd d}
    {K : ℝ≥0} (hg : LipschitzWith K g) :
    ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖g (CanonicalWienerSpace.path ω (π.eta u)) -
        g (CanonicalWienerSpace.path ω u)‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x ≤
      (K : ℝ≥0∞) ^ 2 * ENNReal.ofReal (d * T * π.mesh) := by
  have hpt : ∀ a b : Rd d, ‖g a - g b‖ₑ ^ 2 ≤ (K : ℝ≥0∞) ^ 2 * ‖a - b‖ₑ ^ 2 := fun a b => by
    rw [← mul_pow, ← edist_eq_enorm_sub, ← edist_eq_enorm_sub]
    exact pow_le_pow_left₀ bot_le (hg.edist_le_mul a b) 2
  have hK : (K : ℝ≥0∞) ^ 2 ≠ ⊤ := by simp
  calc ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖g (CanonicalWienerSpace.path ω (π.eta u)) -
        g (CanonicalWienerSpace.path ω u)‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x
      ≤ ∫⁻ ω, (K : ℝ≥0∞) ^ 2 * (∫⁻ u in Ioc 0 T,
          ‖CanonicalWienerSpace.path ω (π.eta u) - CanonicalWienerSpace.path ω u‖ₑ ^ 2)
          ∂CanonicalWienerSpace.P (T := T) x := by
        refine lintegral_mono fun ω => ?_
        rw [← lintegral_const_mul' _ _ hK]
        exact lintegral_mono fun u => hpt _ _
    _ = (K : ℝ≥0∞) ^ 2 * ∫⁻ ω, (∫⁻ u in Ioc 0 T,
          ‖CanonicalWienerSpace.path ω (π.eta u) - CanonicalWienerSpace.path ω u‖ₑ ^ 2)
          ∂CanonicalWienerSpace.P (T := T) x := lintegral_const_mul' _ _ hK
    _ ≤ _ := by gcongr; exact lintegral_path_eta_sub_le x π

/-- **Subgoal** (P53.D, BDG bound for `S_n^m - J_m`): with `∇F_m` globally Lipschitz
(constant `K`, the paper's `‖∇²F_m‖_∞`),
`E sup_{t ≤ T} |S_n^m(t) - J_m(t)|² ≤ C E ∫_0^T |∇F_m(B(η_n(s))) - ∇F_m(B(s))|² ds
≤ C K² E ∫_0^T |B(η_n(s)) - B(s)|² ds ≤ C K² d T |π_n|`. -/
theorem lintegral_sup_itoRiemannSum_sub_le : ∃ C : ℝ≥0, ∀ (x : Rd d) (π : Partition T)
    (g : Rd d → Rd d) (K : ℝ≥0), LipschitzWith K g →
    ∀ J : ℝ → CanonicalWienerSpace d T → ℝ,
    (∀ t ∈ Icc 0 T, IsL2ItoIntegral x (fun u ω => g (CanonicalWienerSpace.path ω u)) t (J t)) →
    (∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ContinuousOn (fun t => J t ω) (Icc 0 T)) →
    ∫⁻ ω, (⨆ t ∈ Icc 0 T, ‖itoRiemannSum π g t ω - J t ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x ≤
      C * (K : ℝ≥0∞) ^ 2 * ENNReal.ofReal (d * T * π.mesh) := by
  obtain ⟨C, hC⟩ := bdg_two (d := d) (T := T)
  refine ⟨C, fun x π g K hg J hJ hJc => ?_⟩
  -- `S - J` is the `L²` integral of `g(B(η(u))) - g(B(u))`, with continuous paths
  have hI : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x (fun u ω => g (CanonicalWienerSpace.path ω
      (π.eta u)) - g (CanonicalWienerSpace.path ω u)) t
      (fun ω => itoRiemannSum π g t ω - J t ω) := fun t ht =>
    itoL2.isL2ItoIntegral_sub x (isL2ItoIntegral_itoRiemannSum_of_lipschitz x π hg ht) (hJ t ht)
  have hc : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      ContinuousOn (fun t => itoRiemannSum π g t ω - J t ω) (Icc 0 T) := by
    filter_upwards [hJc] with ω hω
    exact (continuousOn_itoRiemannSum π g ω).sub hω
  calc _ ≤ C * ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖g (CanonicalWienerSpace.path ω (π.eta u)) -
        g (CanonicalWienerSpace.path ω u)‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x :=
        hC x _ (fun t ω => itoRiemannSum π g t ω - J t ω) hI hc
    _ ≤ C * ((K : ℝ≥0∞) ^ 2 * ENNReal.ofReal (d * T * π.mesh)) := by
        gcongr; exact lintegral_lipschitz_comp_sub_le x π hg
    _ = _ := (mul_assoc _ _ _).symm

/-- **Subgoal** (P53.D, `sup |·|² → 0` gives `sup |·| → 0`): `(⨆ a)² = ⨆ a²` in `ℝ≥0∞`. -/
theorem tendsto_iSup_of_tendsto_iSup_sq {f : ℕ → ℝ → ℝ} {S : Set ℝ}
    (h : Tendsto (fun n => ⨆ t ∈ S, ‖f n t‖ₑ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ t ∈ S, ‖f n t‖ₑ) atTop (𝓝 0) := by
  have hsq : ∀ n, (⨆ t ∈ S, ‖f n t‖ₑ) ^ 2 = ⨆ t ∈ S, ‖f n t‖ₑ ^ 2 := fun n => by
    rw [ENNReal.iSup_pow_of_ne_zero two_ne_zero]
    exact iSup_congr fun t => ENNReal.iSup_pow_of_ne_zero two_ne_zero _
  have hc := ((ENNReal.continuous_rpow_const (y := ((2 : ℕ) : ℝ)⁻¹)).tendsto 0).comp h
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hc
  refine hc.congr fun n => ?_
  simp only [Function.comp, ← hsq]
  exact ENNReal.pow_rpow_inv_natCast two_ne_zero _

/-- **Subgoal** (P53.D, measurability of the running supremum): for a.s. continuous processes
with measurable time slices, `sup_{t ∈ [0, T]} |X(t)|²` is a.e.-measurable (a countable supremum
over rational times a.s.). -/
theorem aemeasurable_iSup_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : ∀ t, AEMeasurable (X t) μ) (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t => X t ω) (Icc 0 T)) :
    AEMeasurable (fun ω => ⨆ t ∈ Icc 0 T, ‖X t ω‖ₑ ^ 2) μ := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  have hm : AEMeasurable (fun ω => ⨆ t ∈ D, ‖X t ω‖ₑ ^ 2) μ :=
    AEMeasurable.biSup D hDc fun t _ => ((hX t).enorm).pow_const 2
  refine hm.congr ?_
  filter_upwards [hc] with ω hω
  have hcont : Continuous fun t : Icc (0 : ℝ) T => ‖X t ω‖ₑ ^ 2 :=
    (ENNReal.continuous_pow 2).comp (continuousOn_iff_continuous_domRestrict.1 hω).enorm
  apply le_antisymm
  · exact iSup₂_le fun t _ => le_iSup₂ (f := fun t (_ : t ∈ Icc (0:ℝ) T) => ‖X t ω‖ₑ ^ 2) t t.2
  · refine iSup₂_le fun t ht => ?_
    set c := ⨆ t ∈ D, ‖X t ω‖ₑ ^ 2
    have hclosed : IsClosed {s : Icc (0 : ℝ) T | ‖X s ω‖ₑ ^ 2 ≤ c} :=
      isClosed_le hcont continuous_const
    have hsub : D ⊆ {s : Icc (0 : ℝ) T | ‖X s ω‖ₑ ^ 2 ≤ c} := fun s hs =>
      le_iSup₂ (f := fun s (_ : s ∈ D) => ‖X s ω‖ₑ ^ 2) s hs
    have := hclosed.closure_subset_iff.2 hsub
      (hDd.closure_eq.symm ▸ mem_univ (⟨t, ht⟩ : Icc (0:ℝ) T))
    exact this

/-- **Subgoal** (P53.D, Tonelli for `S_n^m`): by the BDG bound and `∑_n |π_n| < ∞`,
`∑_n E sup_{t ≤ T} |S_n^m(t) - J_m(t)|² < ∞`, so by Tonelli
`sup_{t ≤ T} |S_n^m(t) - J_m(t)| → 0` almost surely. -/
theorem ae_tendsto_sup_itoRiemannSum_sub (hT : 0 < T) {π : ℕ → Partition T}
    (h2 : GeometricMeshDecay π) (x : Rd d) {g : Rd d → Rd d} {K : ℝ≥0} (hg : LipschitzWith K g)
    (J : ℝ → CanonicalWienerSpace d T → ℝ)
    (hJ : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x (fun u ω => g (CanonicalWienerSpace.path ω u)) t (J t))
    (hJc : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ContinuousOn (fun t => J t ω) (Icc 0 T)) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      Tendsto (fun n => ⨆ t ∈ Icc 0 T, ‖itoRiemannSum (π n) g t ω - J t ω‖ₑ) atTop (𝓝 0) := by
  set P := CanonicalWienerSpace.P (T := T) x with hPdef
  obtain ⟨C, hC⟩ := lintegral_sup_itoRiemannSum_sub_le (d := d) (T := T)
  set X : ℕ → CanonicalWienerSpace d T → ℝ≥0∞ := fun n ω =>
    ⨆ t ∈ Icc 0 T, ‖itoRiemannSum (π n) g t ω - J t ω‖ₑ ^ 2 with hXdef
  -- the running supremum is a.e.-measurable (extend by `0` off `[0, T]`)
  have hXm : ∀ n, AEMeasurable (X n) P := by
    intro n
    classical
    set D' : ℝ → CanonicalWienerSpace d T → ℝ := fun t ω =>
      if t ∈ Icc 0 T then itoRiemannSum (π n) g t ω - J t ω else 0 with hD'
    have h1 : ∀ t, AEMeasurable (D' t) P := by
      intro t
      by_cases ht : t ∈ Icc 0 T
      · simp only [hD', ht, ite_true]
        exact ((isL2ItoIntegral_itoRiemannSum_of_lipschitz x (π n) hg ht).2.1.sub
          (hJ t ht).2.1).aestronglyMeasurable.aemeasurable
      · simp only [hD', ht, ite_false]
        exact aemeasurable_const
    have h2' : ∀ᵐ ω ∂P, ContinuousOn (fun t => D' t ω) (Icc 0 T) := by
      filter_upwards [hJc] with ω hω
      exact ((continuousOn_itoRiemannSum (π n) g ω).sub hω).congr fun t ht => by
        simp only [hD', ht, ite_true, Pi.sub_apply]
    refine (aemeasurable_iSup_Icc h1 h2').congr (Eventually.of_forall fun ω => ?_)
    exact iSup_congr fun t => iSup_congr fun ht => by simp only [hD', ht, ite_true]
  -- BDG bound and `∑ |π_n| < ∞`
  have hs : Summable fun n => (d : ℝ) * T * (π n).mesh := (summable_mesh hT h2).mul_left _
  have hsum : ∑' n, ∫⁻ ω, X n ω ∂P < ∞ := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => hC x (π n) g K hg J hJ hJc) ?_
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hT.le) (π n).mesh_nonneg) hs]
    exact ENNReal.mul_lt_top (by simp [ENNReal.mul_lt_top]) ENNReal.ofReal_lt_top
  filter_upwards [ae_tendsto_zero_of_tsum_lintegral_lt_top hXm hsum] with ω hω
  exact tendsto_iSup_of_tendsto_iSup_sq (f := fun n t => itoRiemannSum (π n) g t ω - J t ω) hω

/-- **Subgoal** (P53.D, `S_n^m` is the Föllmer Riemann sum along `B`): the left Riemann sum of
the pathwise integral (Theorem 5.1) along `B` equals the paper's `S_n^m(t)`; for `t_i > t` both
increments vanish. -/
theorem riemannSum_path_eq_itoRiemannSum (π : Partition T) (g : Rd d → Rd d) (t : ℝ)
    (ω : CanonicalWienerSpace d T) :
    follmerIntegral.riemannSum π g (CanonicalWienerSpace.path ω) t = itoRiemannSum π g t ω := by
  simp only [follmerIntegral.riemannSum, itoRiemannSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total (π.left i) t with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, min_eq_right (h.trans (π.left_lt_right i).le)]
    simp

/-- **Subgoal** (P53.D, pathwise integral of `∇F_m` is `J_m`): if for every `m`,
`sup_{t ≤ T} |S_n^m(t) - J_m(t)| → 0` almost surely, then outside one null set (countably many
`m`), `∫_0^t ∇F_m(B(s)) d^π B(s) = J_m(t)` for every `m` and every `t ∈ [0, T]`. -/
theorem ae_follmerIntegral_eq {π : ℕ → Partition T} (x : Rd d) (g : ℕ → Rd d → Rd d)
    (J : ℕ → ℝ → CanonicalWienerSpace d T → ℝ)
    (h : ∀ m, ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      Tendsto (fun n => ⨆ t ∈ Icc 0 T, ‖itoRiemannSum (π n) (g m) t ω - J m t ω‖ₑ) atTop
        (𝓝 0)) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ∀ m, ∀ t ∈ Icc 0 T,
      follmerIntegral π (g m) (CanonicalWienerSpace.path ω) t = J m t ω := by
  filter_upwards [ae_all_iff.2 h] with ω hω m t ht
  have hlim : Tendsto (fun n => follmerIntegral.riemannSum (π n) (g m)
      (CanonicalWienerSpace.path ω) t) atTop (𝓝 (J m t ω)) := by
    simp_rw [riemannSum_path_eq_itoRiemannSum]
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hω m) (fun _ => zero_le)
      fun n => ?_
    rw [edist_eq_enorm_sub]
    exact le_iSup₂ (f := fun t (_ : t ∈ Icc 0 T) =>
      ‖itoRiemannSum (π n) (g m) t ω - J m t ω‖ₑ) t ht
  exact hlim.limUnder_eq

/-- **Subgoal** (P53.D, `D_m^R → 0`): for `D_m^R(t) := ∫_0^{t∧τ_R} (g_m(B) - G(B)) dB`, BDG and
Tonelli with `∑_m E ∫_0^{T∧τ_R} |g_m(B(s)) - G(B(s))|² ds < ∞` (bounded through `H_R`) give
`sup_{t ≤ T} |D_m^R(t)| → 0` almost surely. -/
theorem ae_tendsto_sup_stopped (x₀ : Rd d) (R : ℕ) (g : ℕ → Rd d → Rd d) (G : Rd d → Rd d)
    (D : ℕ → ℝ → CanonicalWienerSpace d T → ℝ)
    (hD : ∀ m, ∀ t ∈ Icc 0 T, IsL2ItoIntegral x₀ (stoppedIntegrand
      (fun u ω => g m (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)) R)
        t (D m t))
    (hDc : ∀ m, ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀,
      ContinuousOn (fun t => D m t ω) (Icc 0 T))
    (h : ∑' m, ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖stoppedIntegrand
      (fun u ω => g m (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)) R
        u ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x₀ < ∞) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀,
      Tendsto (fun m => ⨆ t ∈ Icc 0 T, ‖D m t ω‖ₑ) atTop (𝓝 0) := by
  set P := CanonicalWienerSpace.P (T := T) x₀ with hPdef
  obtain ⟨C, hC⟩ := bdg_two (d := d) (T := T)
  set X : ℕ → CanonicalWienerSpace d T → ℝ≥0∞ := fun m ω => ⨆ t ∈ Icc 0 T, ‖D m t ω‖ₑ ^ 2
    with hXdef
  -- the running supremum is a.e.-measurable (extend `D m` by `0` off `[0, T]`)
  have hXm : ∀ m, AEMeasurable (X m) P := by
    intro m
    classical
    set D' : ℝ → CanonicalWienerSpace d T → ℝ := fun t ω =>
      if t ∈ Icc 0 T then D m t ω else 0 with hD'
    have h1 : ∀ t, AEMeasurable (D' t) P := by
      intro t
      by_cases ht : t ∈ Icc 0 T
      · simp only [hD', ht, ite_true]
        exact (hD m t ht).2.1.aestronglyMeasurable.aemeasurable
      · simp only [hD', ht, ite_false]
        exact aemeasurable_const
    have h2 : ∀ᵐ ω ∂P, ContinuousOn (fun t => D' t ω) (Icc 0 T) := by
      filter_upwards [hDc m] with ω hω
      exact hω.congr fun t ht => by simp only [hD', ht, ite_true]
    refine (aemeasurable_iSup_Icc h1 h2).congr (Eventually.of_forall fun ω => ?_)
    exact iSup_congr fun t => iSup_congr fun ht => by simp only [hD', ht, ite_true]
  -- BDG and summability
  have hsum : ∑' m, ∫⁻ ω, X m ω ∂P < ∞ := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun m => hC x₀ _ (D m) (hD m) (hDc m)) ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top h
  filter_upwards [ae_tendsto_zero_of_tsum_lintegral_lt_top hXm hsum] with ω hω
  exact tendsto_iSup_of_tendsto_iSup_sq (f := fun m t => D m t ω) hω

/-- **Subgoal** (P53.D, `D_m^R = J_m - J` when `τ_R > T`): almost surely, on paths with
`τ_R = ∞` (the path stays in `B_R` on `[0, T]`), `D_m^R(t) = J_m(t) - J(t)` for `t ∈ [0, T]`. -/
theorem ae_stopped_eq_sub (x₀ : Rd d) {R : ℕ} (hR : 1 ≤ R) (g G : Rd d → Rd d)
    (D Jm J : ℝ → CanonicalWienerSpace d T → ℝ)
    (hD : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x₀ (stoppedIntegrand
      (fun u ω => g (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)) R)
        t (D t))
    (hDc : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, ContinuousOn (fun t => D t ω) (Icc 0 T))
    (hJm : ∀ t ∈ Icc 0 T,
      IsL2ItoIntegral x₀ (fun u ω => g (CanonicalWienerSpace.path ω u)) t (Jm t))
    (hJmc : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, ContinuousOn (fun t => Jm t ω) (Icc 0 T))
    (hJ : IsLocalItoIntegral x₀ (fun u ω => G (CanonicalWienerSpace.path ω u)) J) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, CanonicalWienerSpace.exitTime R ω = ⊤ →
      ∀ t ∈ Icc 0 T, D t ω = Jm t ω - J t ω := by
  obtain ⟨JR, -, hJR, hJRc, -, -, -, hJJR⟩ := hJ
  -- `D - (J_m - J^R)` integrates an integrand vanishing on `{u ≤ τ_R}`
  have hfix : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀,
      ENNReal.ofReal t ≤ CanonicalWienerSpace.exitTime R ω →
        D t ω = Jm t ω - JR R t ω := by
    intro t ht
    have h := itoL2.isL2ItoIntegral_sub x₀ (hD t ht)
      (itoL2.isL2ItoIntegral_sub x₀ (hJm t ht) (hJR R hR t ht))
    have h0 := ae_eq_zero_of_eq_zero_before_exitTime x₀ (R := (R : ℝ)) (fun u ω hu => by
      simp only [stoppedIntegrand, hu]
      simp) ht h
    filter_upwards [h0] with ω hω hτ
    have := hω hτ
    simp only [Pi.sub_apply] at this
    linarith
  have hall := ae_forall_of_continuousOn (T := T)
    (σ := CanonicalWienerSpace.exitTime (T := T) (R : ℝ)) hDc
    (by filter_upwards [hJmc, hJRc R hR] with ω h1 h2 using h1.sub h2) hfix
  filter_upwards [hall, hJJR R hR] with ω h1 h2 hτ t ht
  have hle : ENNReal.ofReal t ≤ CanonicalWienerSpace.exitTime R ω := by rw [hτ]; exact le_top
  rw [h1 t ht hle, h2 t ht hle]

end proposition_5_3

end WeakPathwiseIto
