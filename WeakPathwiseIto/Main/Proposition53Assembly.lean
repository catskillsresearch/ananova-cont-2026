/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Main.Proposition53Proof
public import WeakPathwiseIto.Main.Theorem52
public import WeakPathwiseIto.Main.Theorem51
public import WeakPathwiseIto.Main.WeakPathwiseIntegral
public import WeakPathwiseIto.Main.WeakCovariation
public import WeakPathwiseIto.Sobolev.PreciseRepresentative
public import WeakPathwiseIto.Sobolev.IsLebesguePoint

/-! # Proposition 5.3, assembly (P53.E)

Steps of the paper's proof of Proposition 5.3 that combine Theorem 5.2's smooth sequence, the
`L²_loc` convergence of the gradients, the stopped integrals and Theorem 5.1:

* the gradients of the mollifications converge in `L²_loc` (`F ∈ W^{1,2}_loc`);
* Theorem 5.2's construction, keeping track of `∇F_m → ∇F` in `L²_loc`;
* subsequences keep Theorem 5.2's two conclusions;
* `∇F_m` is Lipschitz (`F_m ∈ C²_b`);
* the stopped energies are finite and summable (via `H_R`, `G_R` and the potential bound);
* Brownian paths have quadratic variation along `π` almost surely;
* `sup_t |J_m - J| → 0` almost surely;
* the weak pathwise integral is the limit of the Föllmer integrals;
* the final assembly. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace proposition_5_3

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (P53.E, G.1): for `F ∈ W^{1,2}_loc` with weak gradient `G`, each
`1_{B̄_r} ∂_i F` is in `L²` (uniqueness of weak derivatives). -/
theorem memLp_indicator_coord_of_memWLoc {F : Rd d → ℝ} (hFloc : MemWLoc 1 2 F) {G : Rd d → Rd d}
    (hG : IsWeakGradient F G)
    (i : Fin d) (r : ℝ) :
    MemLp ((Metric.closedBall (0 : Rd d) r).indicator fun z => Rd.coord i (G z)) 2 volume := by
  have hord : IsWeakDerivative.order (Pi.single i 1 : Fin d → ℕ) ≤ 1 := by
    simp [IsWeakDerivative.order]
  obtain ⟨g, hg, hgK⟩ := hFloc.2 _ hord
  have hae : (fun z => Rd.coord i (G z)) =ᵐ[volume] g := IsWeakDerivative.ae_unique (hG i) hg
  have hK := hgK _ (isCompact_closedBall (0 : Rd d) r)
  rw [memLp_indicator_iff_restrict Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]
  exact hK.ae_eq (hae.filter_mono ae_restrict_le).symm


/-- **Subgoal** (P53.E, G.2): if `supp ψ ⊆ B(0, 1)` and `|y| < R`, then
`∫ f(z) ψ(y - z) dz` only sees `f` on `B̄(0, R + 1)`. -/
theorem mollify_eq_indicator_of_mem_ball {f ψ : Rd d → ℝ}
    (hψs : Function.support ψ ⊆ Metric.ball 0 1) {R : ℝ} {y : Rd d}
    (hy : y ∈ Metric.ball (0 : Rd d) R) :
    ∫ z, f z * ψ (y - z) =
      ∫ z, (Metric.closedBall (0 : Rd d) (R + 1)).indicator f z * ψ (y - z) := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : ψ (y - z) = 0
  · simp [hz]
  have hm : y - z ∈ Metric.ball (0 : Rd d) 1 := hψs hz
  have hzR : z ∈ Metric.closedBall (0 : Rd d) (R + 1) := by
    rw [Metric.mem_ball, dist_zero_right] at hm hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have : ‖z‖ ≤ ‖y‖ + ‖y - z‖ := by
      calc ‖z‖ = ‖y - (y - z)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖y‖ + ‖y - z‖ := norm_sub_le _ _
    linarith
  simp [Set.indicator_of_mem hzR]


/-- **Subgoal** (P53.E, G.3): `∫_{B_R} |f|² ≤ ‖f‖_2²`. -/
theorem setLIntegral_ball_sq_le_eLpNorm {f : Rd d → ℝ} (hf : AEStronglyMeasurable f volume)
    (R : ℝ) :
    ∫⁻ y in Metric.ball (0 : Rd d) R, ‖f y‖ₑ ^ 2 ≤ eLpNorm f 2 volume ^ 2 := by
  calc ∫⁻ y in Metric.ball (0 : Rd d) R, ‖f y‖ₑ ^ 2 ≤ ∫⁻ y, ‖f y‖ₑ ^ 2 :=
        setLIntegral_le_lintegral _ _
    _ = eLpNorm f 2 volume ^ 2 := by
        have := hf
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
        all_goals exact hf


/-- **Subgoal** (P53.E, G.4): `|v|² = ∑_i |v^i|²`. -/
theorem enorm_sq_eq_sum_coord (v : Rd d) : ‖v‖ₑ ^ 2 = ∑ i, ‖Rd.coord i v‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [proposition_5_3.coord_apply, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    Real.norm_eq_abs, sq_abs]


/-- **Subgoal** (P53.E, G.5): for `f ∈ L²` and a mollifier `ψ`, `‖ψ ⋆ f - f‖_2 < ∞`. -/
theorem eLpNorm_mollify_sub_lt_top {f : Rd d → ℝ} (hf : MemLp f 2 volume) {ψ : Rd d → ℝ}
    (hψc : Continuous ψ) (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∫ x, ψ x = 1) {r : ℝ}
    (hψs : Function.support ψ ⊆ Metric.ball 0 r) :
    eLpNorm (fun x => (∫ y, ψ (x - y) • f y) - f x) 2 volume < ∞ := by
  have hf' : MemLp f (ENNReal.ofReal 2) volume := by simpa using hf
  have := theorem_5_2.eLpNorm_mollify_sub_le (by norm_num : (1 : ℝ) ≤ 2) hf' hψc hψ0 hψ1 hψs
  rw [show (ENNReal.ofReal 2) = 2 by simp] at this
  refine this.trans_lt ?_
  refine lt_of_le_of_lt (iSup₂_le fun z _ => ?_ : _ ≤ eLpNorm f 2 volume + eLpNorm f 2 volume)
    (ENNReal.add_lt_top.2 ⟨hf.eLpNorm_lt_top, hf.eLpNorm_lt_top⟩)
  refine (eLpNorm_sub_le (f := fun x => f (x - z)) (g := f) (p := 2) (μ := volume)
    (by norm_num)).trans_eq ?_
  have := eLpNorm_comp_measurePreserving (p := 2) hf.aestronglyMeasurable
    (measurePreserving_sub_right volume z)
  rw [← this]; rfl


/-- **Subgoal** (P53.E, G.6): `x ↦ ∫ h(z) ψ(x - z) dz` is continuous for `h ∈ L¹_loc`, `ψ ∈ C_c`. -/
theorem continuous_mollify {h : Rd d → ℝ} (hh : LocallyIntegrable h) {ψ : Rd d → ℝ}
    (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) : Continuous fun x => ∫ z, h z * ψ (x - z) := by
  have := hψc.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hh hψ
  convert this using 1
  funext x
  rw [convolution_def]
  rfl


/-- **Subgoal** (P53.E, mollified gradients converge in `L²_loc`): for `F ∈ W^{1,2}_loc` with weak
gradient `G` and a standard mollifier `ψ_n` (support in `B(0, 1/(n+1))`), `∇(ψ_n ⋆ F) = ψ_n ⋆ G`
is finite in `L²(B_R)` and converges to `G` in `L²(B_R)` for every `R` ("Since `F_m` are
standard mollifications of `F ∈ W^{1,2}_loc`, `∇F_m → ∇F` in `L²_loc`"). -/
theorem tendsto_gradient_mollify_L2loc {F : Rd d → ℝ} (hFloc : MemWLoc 1 2 F)
    {G : Rd d → Rd d} (hG : IsWeakGradient F G) {ψ : ℕ → Rd d → ℝ}
    (hψ : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ n)) (hψc : ∀ n, HasCompactSupport (ψ n))
    (hψ0 : ∀ n x, 0 ≤ ψ n x) (hψ1 : ∀ n, ∫ x, ψ n x = 1)
    (hψs : ∀ n, Function.support (ψ n) ⊆ Metric.ball 0 (1 / ((n : ℝ) + 1))) :
    (∀ n R : ℕ, ∫⁻ y in Metric.ball (0 : Rd d) R,
      ‖gradient (fun x => ∫ z, F z * ψ n (x - z)) y - G y‖ₑ ^ 2 < ∞) ∧
    ∀ R : ℕ, Tendsto (fun n => ∫⁻ y in Metric.ball (0 : Rd d) R,
      ‖gradient (fun x => ∫ z, F z * ψ n (x - z)) y - G y‖ₑ ^ 2) atTop (𝓝 0) := by
  have hψs1 : ∀ n, Function.support (ψ n) ⊆ Metric.ball 0 1 := fun n =>
    (hψs n).trans (Metric.ball_subset_ball (by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
  set Gi : Fin d → Rd d → ℝ := fun i z => Rd.coord i (G z)
  have hGl : ∀ i, LocallyIntegrable (Gi i) := fun i => (hG i).2.1
  set f : ℕ → Fin d → Rd d → ℝ := fun R i =>
    (Metric.closedBall (0 : Rd d) ((R : ℝ) + 1)).indicator (Gi i)
  have hf2 : ∀ R i, MemLp (f R i) 2 volume := fun R i =>
    memLp_indicator_coord_of_memWLoc hFloc hG i _
  set D : ℕ → ℕ → Fin d → Rd d → ℝ := fun n R i x =>
    (∫ y, ψ n (x - y) • f R i y) - f R i x
  -- on the ball, the coordinates of `∇(ψ_n ⋆ F) - G` are `D`
  have hcoord : ∀ n (R : ℕ) i, ∀ y ∈ Metric.ball (0 : Rd d) R,
      Rd.coord i (gradient (fun x => ∫ z, F z * ψ n (x - z)) y - G y) = D n R i y := by
    intro n R i y hy
    rw [(theorem_2_1_first.contDiff_convolution hG (hψ n) (hψc n)).2 y]
    have hyR : y ∈ Metric.closedBall (0 : Rd d) ((R : ℝ) + 1) := by
      rw [Metric.mem_ball, dist_zero_right] at hy
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    simp only [D, f, Set.indicator_of_mem hyR]
    rw [Rd.coord, inner_sub_left, ← Rd.coord, ← Rd.coord, proposition_5_3.coord_sum_smul_basisVec,
      mollify_eq_indicator_of_mem_ball (hψs1 n) hy]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [smul_eq_mul, mul_comm]
    rfl
  have hmeasG : ∀ n i, AEMeasurable (fun y =>
      ‖Rd.coord i (gradient (fun x => ∫ z, F z * ψ n (x - z)) y - G y)‖ₑ ^ 2) volume := by
    intro n i
    have hc : Continuous fun y => ∫ z, Gi i z * ψ n (y - z) :=
      continuous_mollify (hGl i) (hψ n).continuous (hψc n)
    have heq : (fun y => Rd.coord i (gradient (fun x => ∫ z, F z * ψ n (x - z)) y - G y)) =
        fun y => (∫ z, Gi i z * ψ n (y - z)) - Gi i y := by
      funext y
      rw [(theorem_2_1_first.contDiff_convolution hG (hψ n) (hψc n)).2 y, Rd.coord,
        inner_sub_left, ← Rd.coord, ← Rd.coord, proposition_5_3.coord_sum_smul_basisVec]
    refine (AEMeasurable.enorm ?_).pow_const 2
    rw [heq]
    exact (hc.aestronglyMeasurable.sub (hGl i).aestronglyMeasurable).aemeasurable
  have hsplit : ∀ n (R : ℕ), ∫⁻ y in Metric.ball (0 : Rd d) R,
      ‖gradient (fun x => ∫ z, F z * ψ n (x - z)) y - G y‖ₑ ^ 2 ≤
        ∑ i, eLpNorm (D n R i) 2 volume ^ 2 := by
    intro n R
    simp_rw [enorm_sq_eq_sum_coord]
    rw [lintegral_finsetSum' _ fun i _ => (hmeasG n i).restrict]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [setLIntegral_congr_fun measurableSet_ball fun y hy => by rw [hcoord n R i y hy]]
    have hc : Continuous fun x => ∫ y, ψ n (x - y) • f R i y := by
      have := continuous_mollify ((hf2 R i).locallyIntegrable one_le_two) (hψ n).continuous (hψc n)
      refine this.congr fun x => ?_
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [smul_eq_mul, mul_comm]
    have hDm : AEStronglyMeasurable (D n R i) volume :=
      hc.aestronglyMeasurable.sub (hf2 R i).aestronglyMeasurable
    exact setLIntegral_ball_sq_le_eLpNorm hDm R
  have hD2 : ∀ (R : ℕ) i, MemLp (f R i) (ENNReal.ofReal 2) volume := fun R i => by
    simpa using hf2 R i
  refine ⟨fun n R => (hsplit n R).trans_lt ?_, fun R => ?_⟩
  · refine ENNReal.sum_lt_top.2 fun i _ => ENNReal.pow_lt_top ?_
    exact eLpNorm_mollify_sub_lt_top (hf2 R i) (hψ n).continuous (hψ0 n) (hψ1 n) (hψs n)
  · have hlim : Tendsto (fun n => ∑ i, eLpNorm (D n R i) 2 volume ^ 2) atTop (𝓝 0) := by
      have : ∀ i, Tendsto (fun n => eLpNorm (D n R i) 2 volume ^ 2) atTop (𝓝 0) := fun i => by
        have h := theorem_5_2.tendsto_eLpNorm_mollify_sub (by norm_num : (1 : ℝ) ≤ 2) (hD2 R i)
          (fun n => (hψ n).continuous) hψ0 hψ1 hψs
        rw [show ENNReal.ofReal 2 = 2 by simp] at h
        have := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp h
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
        exact this
      simpa using tendsto_finsetSum Finset.univ fun i _ => this i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => zero_le) fun n => hsplit n R


/-- **Subgoal** (P53.E, Theorem 5.2's construction with gradient convergence): the deterministic
sequence `F_m = ψ_{φ(m)+N} ⋆ F` of Theorem 5.2's proof satisfies Theorem 5.2's conclusions and,
when `F ∈ W^{1,2}_loc`, also `∇F_m → ∇F` in `L²_loc` (it is a subsequence of the mollifications). -/
theorem theorem_5_2_deterministic_grad {π : ℕ → Partition T}
    (hT : 0 < T) (h1 : BalancedPartitions π) (h2 : GeometricMeshDecay π) {p : ℝ} (hp : 1 < p)
    {F : Rd d → ℝ} (hF : MemW2Plus p F) (hF1 : MemW 2 1 F) (hFloc : MemWLoc 1 2 F)
    {G : Rd d → Rd d} (hG : IsWeakGradient F G)
    (hFrep : ∀ x, IsLebesguePoint F x → F x = preciseRepresentative F x) :
    ∃ H : Rd d → (Rd d →L[ℝ] Rd d), IsWeakHessian F H ∧ ∃ Fm : ℕ → Rd d → ℝ,
      (∀ m, 1 ≤ m → ContDiffBounded 2 (Fm m) ∧ MemW 2 1 (Fm m)) ∧
      (∀ m R : ℕ, ∫⁻ y in Metric.ball (0 : Rd d) R, ‖gradient (Fm m) y - G y‖ₑ ^ 2 < ∞) ∧
      (∀ R : ℕ, Tendsto (fun m => ∫⁻ y in Metric.ball (0 : Rd d) R,
        ‖gradient (Fm m) y - G y‖ₑ ^ 2) atTop (𝓝 0)) ∧
      ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x₀ ∉ E,
        ∀ᵐ ω ∂(CanonicalWienerSpace.P (T := T) x₀),
          (∀ t ∈ Icc 0 T, Tendsto (fun m => Fm m (CanonicalWienerSpace.path ω t)) atTop
            (𝓝 (F (CanonicalWienerSpace.path ω t)))) ∧
          Tendsto (fun m => occupationSeminorm π (CanonicalWienerSpace.path ω)
            (fun x => smoothHessian (Fm m) x - H x)) atTop (𝓝 0) := by
  open theorem_5_2 in (
  -- Theorem 5.2's construction (`theorem_5_2_deterministic`), keeping `F_m = ψ_{φ(m)+N} ⋆ F`
  obtain ⟨s, hs, hFs⟩ := hF
  obtain ⟨H, hH⟩ := exists_isWeakHessian hF1
  obtain ⟨ψ, hψ, hψc, hψ0, hψ1, hψs, hψb⟩ := exists_mollifier d
  set Fn : ℕ → Rd d → ℝ := fun n x => ∫ y, F y * ψ n (x - y) with hFn
  have hmem : ∀ n, ContDiffBounded 2 (Fn n) ∧ MemW 2 1 (Fn n) := fun n =>
    mollify_mem hF1 (hψ n) (hψc n)
  obtain ⟨hA, hGh⟩ := tendsto_mollify_hessian hs.1 hp hFs hH hψ hψ0 hψ1 hψs
  obtain ⟨N, hN⟩ := exists_index_memLp_gagliardo hA hGh
  set v : ℕ → Rd d → ℝ := fun m x => ‖smoothHessian (Fn (m + N)) x - H x‖ with hv
  have hvp : ∀ m, MemLp (v m) (ENNReal.ofReal p) := fun m => (hN (m + N) (by omega)).1
  have hvs : ∀ m, ∫⁻ x, ∫⁻ y, ‖v m x - v m y‖ₑ ^ p / edist x y ^ (s * p + d) < ⊤ := fun m =>
    (hN (m + N) (by omega)).2
  have hvint : ∀ m, Integrable (v m) := fun m =>
    integrable_norm_hessian_sub hF1 hH (hmem _).1 (hmem _).2
  have hvlim : Tendsto (fun m => eLpNorm (v m) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_add_atTop_iff_nat N).2 hA) (fun _ => zero_le) fun m => ?_
    exact eLpNorm_mono_enorm (hvp m).aestronglyMeasurable fun x => by
      simp only [v, enorm_norm]; exact le_rfl
  have hhyp := fun m => lemma_B_2_hyps_maximal hs.1 hp (hvp m) (hvs m)
  obtain ⟨E2, hE2, φ, hφ, -, hB2⟩ := lemma_B_2 hT h1 h2
    (h := fun m x => (localMaximalFunction 1 (v m) x).toReal ^ p)
    (fun m _ => (hhyp m).1) (fun m _ => (hhyp m).2.1) (fun m _ => (hhyp m).2.2.1)
    (tendsto_eLpNorm_maximal_rpow hp hvlim) (fun m _ => (hhyp m).2.2.2)
  obtain ⟨E1, hE1, hpot⟩ := exists_polar_forall_potential_lt_top T hvint
  have hφN : StrictMono fun m => φ m + N := fun a b hab => Nat.add_lt_add_right (hφ hab) N
  -- `∇F_m → ∇F` in `L²_loc` along the subsequence of the mollifications
  obtain ⟨hgf, hgl⟩ := tendsto_gradient_mollify_L2loc hFloc hG hψ hψc hψ0 hψ1 hψs
  refine ⟨H, hH, fun m => Fn (φ m + N), fun m _ => hmem _, fun m R => hgf _ R,
    fun R => (hgl R).comp hφN.tendsto_atTop, ({x | ¬ IsLebesguePoint F x} ∪ E2) ∪ E1,
    isBrownianPolar_union (isBrownianPolar_union
    (isBrownianPolar_nonLebesgue hT hp ⟨s, hs, hFs⟩) hE2) hE1, fun x₀ hx₀ => ?_⟩
  have hx₂ : x₀ ∉ E2 := fun h => hx₀ (Or.inl (Or.inr h))
  have hx₁ : x₀ ∉ E1 := fun h => hx₀ (Or.inr h)
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp
  have hFl : LocallyIntegrable F := (memLp_one_iff_integrable.1 hF1.1).locallyIntegrable
  have hnull := volume_iUnion_maximal_eq_top hp (u := fun k => v (φ k)) fun k => hvp _
  filter_upwards [ae_tendsto_mollify_path hT.le hFl hFrep hψ0 hψ1 hψs hψb
      (isBrownianPolar_union (isBrownianPolar_union
        (isBrownianPolar_nonLebesgue hT hp ⟨s, hs, hFs⟩) hE2) hE1)
      (fun x hx => Or.inl (Or.inl hx)) hx₀ hφN,
    hB2 x₀ hx₂, lemma_A_1_bounded (h2.summable_mesh hT) hpq.symm.lt x₀, ae_path_zero hT.le x₀,
    ae_forall_partition_not_mem hnull π x₀] with ω hconv hlim hρ h0 hfin
  refine ⟨hconv, ?_⟩
  have heq : ∀ m, occupationSeminorm π (CanonicalWienerSpace.path ω)
      (fun x => smoothHessian (Fn (φ m + N)) x - H x) =
      occupationSeminorm π (CanonicalWienerSpace.path ω) (v (φ m)) := fun m =>
    occupationSeminorm_norm _ _ _
  refine Tendsto.congr (fun m => (heq m).symm) ?_
  refine tendsto_occupationSeminorm_of_maximal hpq π _ (continuousOn_path ω)
    (vanishes_path hT h2 ω) hρ (u := fun k => v (φ k)) (fun k => (hvint _).locallyIntegrable)
    (fun k n j hj hc => hfin n j hj (mem_iUnion.2 ⟨k, hc⟩)) (fun k => ?_) hlim
  rw [h0]
  exact tendsto_lintegral_closedBall_kernel (hpot x₀ hx₁ (φ k)) (vanishes_path hT h2 ω))


/-- **Subgoal** (P53.E, "Passing to this subsequence does not affect the two conclusions obtained
from Theorem 5.2"): along a strictly increasing `φ`, `F_{φ(m)}` still converges along the path and
in the occupation seminorm, and `φ(m) ≥ 1` for `m ≥ 1`. -/
theorem theorem52_subseq {π : ℕ → Partition T} {F : Rd d → ℝ}
    {H : Rd d → (Rd d →L[ℝ] Rd d)} {Fm : ℕ → Rd d → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ω : ℝ → Rd d}
    (h1 : ∀ t ∈ Icc 0 T, Tendsto (fun m => Fm m (ω t)) atTop (𝓝 (F (ω t))))
    (h2 : Tendsto (fun m => occupationSeminorm π ω (fun x => smoothHessian (Fm m) x - H x))
      atTop (𝓝 0)) :
    (∀ m, 1 ≤ m → 1 ≤ φ m) ∧
    (∀ t ∈ Icc 0 T, Tendsto (fun m => Fm (φ m) (ω t)) atTop (𝓝 (F (ω t)))) ∧
    Tendsto (fun m => occupationSeminorm π ω (fun x => smoothHessian (Fm (φ m)) x - H x))
      atTop (𝓝 0) := by
  exact ⟨fun m hm => hm.trans (hφ.id_le m), fun t ht => (h1 t ht).comp hφ.tendsto_atTop,
    h2.comp hφ.tendsto_atTop⟩


/-- **Subgoal** (P53.E, `∇F_m` is globally Lipschitz with constant `‖∇²F_m‖_∞` for
`F_m ∈ C²_b`). -/
theorem lipschitz_gradient_of_contDiffBounded {f : Rd d → ℝ} (hf : ContDiffBounded 2 f) :
    ∃ K : ℝ≥0, LipschitzWith K (gradient f) := by
  obtain ⟨hg1, hgb⟩ := follmer_ito_formula.contDiffBounded_gradient hf
  obtain ⟨C, hC⟩ := hgb 1 le_rfl
  refine ⟨C.toNNReal, lipschitzWith_of_nnnorm_fderiv_le
    (hg1.differentiable (by norm_num)) fun x => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal', ← norm_iteratedFDeriv_one]
  exact (hC x).trans (le_max_left _ _)

/-- **Subgoal** (P53.E, `E ∫_0^{T∧τ_R} |∇F(B(s))|² ds < ∞`): from the potential bound
(`lintegral_stopped_le_potential`, `d ≥ 1`; trivial for `d = 0`) and
`∫_{B_R} |∇F|² ν(|x - x₀|) dx < ∞` for `x₀ ∉ E_R^2`. -/
theorem lintegral_stopped_sq_lt_top (x₀ : Rd d) {G : Rd d → Rd d} (hGm : Measurable G) (R : ℕ)
    (hpot : ∫⁻ x, (Metric.ball (0 : Rd d) R).indicator (fun y => ‖G y‖ₑ ^ 2) x *
      ENNReal.ofReal (potentialProfile d ‖x - x₀‖) < ∞) :
    ∫⁻ ω, (∫⁻ u in Ioc 0 T,
      ‖stoppedIntegrand (fun u ω => G (CanonicalWienerSpace.path ω u)) R u ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x₀ < ∞ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : ∀ v : Rd 0, ‖v‖ₑ = 0 := fun v => by rw [Subsingleton.elim v 0, enorm_zero]
    simp [h0]
  obtain ⟨C, hC⟩ := lintegral_stopped_le_potential (T := T) hd x₀ R
  have hfm : Measurable fun y => ‖G y‖ₑ ^ 2 := hGm.enorm.pow_const 2
  have hpt : ∀ u (ω : CanonicalWienerSpace d T),
      ‖stoppedIntegrand (fun u ω => G (CanonicalWienerSpace.path ω u)) R u ω‖ₑ ^ 2
      = if ENNReal.ofReal u ≤ CanonicalWienerSpace.exitTime R ω
        then ‖G (CanonicalWienerSpace.path ω u)‖ₑ ^ 2 else 0 := fun u ω => by
    simp only [stoppedIntegrand]; split_ifs <;> simp
  simp_rw [hpt]
  refine (hC _ hfm).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_)
  rw [← lintegral_indicator measurableSet_ball]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) hpot
  by_cases hx : x ∈ Metric.ball (0 : Rd d) R <;> simp [hx]


/-- **Subgoal** (P53.E, `∑_m E ∫_0^{T∧τ_R} |∇F_m(B) - ∇F(B)|² ds < ∞`): Tonelli and the potential
bound with `H_R` and `x₀ ∉ E_R^1`. -/
theorem tsum_lintegral_stopped_sub_lt_top (x₀ : Rd d) (g : ℕ → Rd d → Rd d) (G : Rd d → Rd d)
    (hg : ∀ m, Measurable (g m)) (hG : Measurable G) (R : ℕ)
    (hpot : ∫⁻ x, (Metric.ball (0 : Rd d) R).indicator (fun y => ∑' m, ‖g m y - G y‖ₑ ^ 2) x *
      ENNReal.ofReal (potentialProfile d ‖x - x₀‖) < ∞) :
    ∑' m, ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖stoppedIntegrand (fun u ω =>
      g m (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)) R u ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x₀ < ∞ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : ∀ v : Rd 0, ‖v‖ₑ = 0 := fun v => by rw [Subsingleton.elim v 0, enorm_zero]
    simp [h0]
  obtain ⟨C, hC⟩ := lintegral_stopped_le_potential (T := T) hd x₀ R
  have hfm : Measurable fun y => ∑' m, ‖g m y - G y‖ₑ ^ 2 :=
    Measurable.tsum fun m => ((hg m).sub hG).enorm.pow_const 2
  have hpt : ∀ m u (ω : CanonicalWienerSpace d T), ‖stoppedIntegrand (fun u ω =>
      g m (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)) R u ω‖ₑ ^ 2
      = if ENNReal.ofReal u ≤ CanonicalWienerSpace.exitTime R ω
        then ‖g m (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)‖ₑ ^ 2
        else 0 := fun m u ω => by
    simp only [stoppedIntegrand]; split_ifs <;> simp
  simp_rw [hpt]
  calc ∑' m, ∫⁻ ω, (∫⁻ u in Ioc 0 T, if ENNReal.ofReal u ≤ CanonicalWienerSpace.exitTime R ω
        then ‖g m (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)‖ₑ ^ 2
        else 0) ∂CanonicalWienerSpace.P (T := T) x₀
      ≤ ∫⁻ ω, ∑' m, (∫⁻ u in Ioc 0 T, if ENNReal.ofReal u ≤ CanonicalWienerSpace.exitTime R ω
        then ‖g m (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)‖ₑ ^ 2
        else 0) ∂CanonicalWienerSpace.P (T := T) x₀ :=
        lemma_B_2.tsum_lintegral_le_lintegral_tsum _ _
    _ ≤ ∫⁻ ω, (∫⁻ u in Ioc 0 T, if ENNReal.ofReal u ≤ CanonicalWienerSpace.exitTime R ω
        then ∑' m, ‖g m (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)‖ₑ ^ 2
        else 0) ∂CanonicalWienerSpace.P (T := T) x₀ := by
        refine lintegral_mono fun ω => ?_
        refine (lemma_B_2.tsum_lintegral_le_lintegral_tsum _ _).trans (le_of_eq ?_)
        refine lintegral_congr fun u => ?_
        split_ifs <;> simp
    _ < ∞ := by
        refine (hC _ hfm).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_)
        rw [← lintegral_indicator measurableSet_ball]
        refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) hpot
        by_cases hx : x ∈ Metric.ball (0 : Rd d) R <;> simp [hx]


open ProbabilityTheory in
/-- **Subgoal** (P53.E, QV.1, fourth Gaussian moment): `∫ x⁴ dN(0, v) = 3 v²` (the fourth
derivative at `0` of the moment generating function `exp(v t² / 2)`). -/
theorem integral_pow_four_gaussianReal (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂ProbabilityTheory.gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  set w : ℝ := (v : ℝ) with hw
  set f : ℝ → ℝ := fun t => Real.exp (w * t ^ 2 / 2) with hf
  have hmgf : mgf id (gaussianReal 0 v) = f := by
    rw [mgf_id_gaussianReal]; funext t; simp [hf, w]
  have hd : ∀ (p : ℝ → ℝ) (p' : ℝ → ℝ), (∀ t, HasDerivAt p (p' t) t) →
      deriv (fun t => p t * f t) = fun t => (p' t + p t * (w * t)) * f t := by
    intro p p' hp
    funext t
    have hft : HasDerivAt f (f t * (w * t)) t := by
      have h1 : HasDerivAt (fun t : ℝ => w * t ^ 2 / 2) (w * t) t := by
        have := ((hasDerivAt_pow 2 t).const_mul w).div_const 2
        convert this using 1; push_cast; ring
      exact h1.exp
    rw [((hp t).fun_mul hft).deriv]; ring
  have h0 : deriv f = fun t => (w * t) * f t := by
    have := hd (fun _ => 1) (fun _ => 0) (fun t => hasDerivAt_const t 1)
    simp only [one_mul] at this
    rw [show f = fun t => f t from rfl, this]; funext t; ring
  have h1 : deriv (fun t => (w * t) * f t) = fun t => (w + w ^ 2 * t ^ 2) * f t := by
    rw [hd (fun t => w * t) (fun _ => w) (fun t => by simpa using (hasDerivAt_id t).const_mul w)]
    funext t; ring
  have h2 : deriv (fun t => (w + w ^ 2 * t ^ 2) * f t) =
      fun t => (3 * w ^ 2 * t + w ^ 3 * t ^ 3) * f t := by
    rw [hd (fun t => w + w ^ 2 * t ^ 2) (fun t => w ^ 2 * (2 * t)) (fun t => by
      simpa using ((hasDerivAt_pow 2 t).const_mul (w ^ 2)).const_add w)]
    funext t; ring
  have h3 : deriv (fun t => (3 * w ^ 2 * t + w ^ 3 * t ^ 3) * f t) =
      fun t => (3 * w ^ 2 + 3 * w ^ 3 * t ^ 2 + (3 * w ^ 2 * t + w ^ 3 * t ^ 3) * (w * t)) *
        f t := by
    rw [hd (fun t => 3 * w ^ 2 * t + w ^ 3 * t ^ 3) (fun t => 3 * w ^ 2 + w ^ 3 * (3 * t ^ 2))
      (fun t => by
        have := ((hasDerivAt_id t).const_mul (3 * w ^ 2)).fun_add
          ((hasDerivAt_pow 3 t).const_mul (w ^ 3))
        simp only [id] at this
        exact this.congr_deriv (by push_cast; ring))]
    funext t; ring
  have hit : iteratedDeriv 4 f 0 = 3 * w ^ 2 := by
    rw [iteratedDeriv_eq_iterate]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [h0, h1, h2, h3]; simp [hf]
  have := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v)
    (by simp [integrableExpSet_id_gaussianReal]) 4
  rw [hmgf, hit] at this
  rw [← this.symm.trans rfl]
  simp [Pi.pow_apply]


open ProbabilityTheory in
/-- **Subgoal** (P53.E, QV.2, variance of a squared centred Gaussian):
`∫ (x² - v)² dN(0, v) = 2 v²` (from `E x² = v`, `E x⁴ = 3 v²`). -/
theorem integral_sq_sub_sq_gaussianReal (v : ℝ≥0) :
    ∫ x, (x ^ 2 - v) ^ 2 ∂ProbabilityTheory.gaussianReal 0 v = 2 * (v : ℝ) ^ 2 := by
  have h4 := integral_pow_four_gaussianReal v
  have hm : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 v) := fun n =>
    (memLp_id_gaussianReal (μ := 0) (v := v) n).integrable_norm_pow' |>.mono'
      (by fun_prop) (Eventually.of_forall fun x => by simp [norm_pow])
  have h2 : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
    have := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral (by fun_prop)] at this
    simpa [integral_id_gaussianReal] using this
  have hexp : (fun x : ℝ => (x ^ 2 - v) ^ 2) =
      fun x => x ^ 4 - 2 * (v : ℝ) * x ^ 2 + (v : ℝ) ^ 2 := by funext x; ring
  rw [hexp, integral_add (f := fun x : ℝ => x ^ 4 - 2 * (v : ℝ) * x ^ 2)
      ((hm 4).sub ((hm 2).const_mul _)) (integrable_const _),
    integral_sub (hm 4) ((hm 2).const_mul _), integral_const_mul, h4, h2]
  simp; ring


open ProbabilityTheory in
/-- **Subgoal** (P53.E, QV.3, law of `⟨B(t) - B(s), a⟩`): under `ℙ_x`, for `0 ≤ s < t ≤ T`,
`⟨B(t) - B(s), a⟩ ∼ N(0, |a|² (t - s))` (Lemma A.1's `(t - s)^{-1/2}(B(t) - B(s)) ∼ N(0, I_d)` and
the image of the standard Gaussian under `⟨·, a⟩`). -/
theorem hasLaw_inner_increment (x a : Rd d) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    ProbabilityTheory.HasLaw (fun ω : CanonicalWienerSpace d T =>
        ⟪CanonicalWienerSpace.path ω t - CanonicalWienerSpace.path ω s, a⟫)
      (ProbabilityTheory.gaussianReal 0 (‖a‖ ^ 2 * (t - s)).toNNReal)
      (CanonicalWienerSpace.P (T := T) x) := by
  have hZ := lemma_A_1.hasLaw_increment (T := T) x hs hst ht
  set c : ℝ := (t - s) ^ (1 / 2 : ℝ) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (sub_pos.2 hst) _
  set L : StrongDual ℝ (Rd d) := innerSL ℝ a
  have hY : HasLaw (fun z : Rd d => c * L z)
      (gaussianReal 0 (‖a‖ ^ 2 * (t - s)).toNNReal) (stdGaussian (Rd d)) := by
    refine ⟨by fun_prop, ?_⟩
    have hmap : (stdGaussian (Rd d)).map (fun z => c * L z) =
        ((stdGaussian (Rd d)).map L).map (c * ·) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [hmap, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal', L, innerSL_apply_norm]
    rw [max_eq_left (by positivity), max_eq_left (by have := sub_pos.2 hst; positivity), hc,
      ← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.2 hst).le]
    norm_num; ring
  have := hY.comp hZ
  convert this using 1
  funext ω
  simp only [Function.comp_apply, L, innerSL_apply_apply, inner_smul_right]
  rw [real_inner_comm, ← mul_assoc, hc, ← Real.rpow_add (sub_pos.2 hst)]
  norm_num
  rfl


/-- **Subgoal** (P53.E, QV.4): `∑_{t_{i+1} ≤ t} Δt_i² ≤ |π| T`. -/
theorem sum_sq_gap_le (π : Partition T) (t : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => π.right i ≤ t), (π.right i - π.left i) ^ 2 ≤
      π.mesh * T := by
  calc ∑ i ∈ Finset.univ.filter (fun i => π.right i ≤ t), (π.right i - π.left i) ^ 2
      ≤ ∑ i ∈ Finset.univ.filter (fun i => π.right i ≤ t), π.mesh * (π.right i - π.left i) :=
        Finset.sum_le_sum fun i _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (π.gap_le_mesh i)
            (sub_pos.2 (π.left_lt_right i)).le
    _ ≤ ∑ i, π.mesh * (π.right i - π.left i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
          mul_nonneg π.mesh_nonneg (sub_pos.2 (π.left_lt_right i)).le
    _ = π.mesh * T := by rw [← Finset.mul_sum, π.sum_gap]


open ProbabilityTheory in
/-- **Subgoal** (P53.E, quadratic variation of Brownian paths, variance step): for a fixed
direction `a` and `t ∈ [0, T]`,
`E |∑_{t_{i+1} ≤ t} ⟨ΔB, a⟩² - |a|² ∑_{t_{i+1} ≤ t} Δt|² = 2|a|⁴ ∑ Δt² ≤ 2|a|⁴ T |π|`. -/
theorem lintegral_discreteQV_sub_sq_le (x a : Rd d) (π : Partition T) {t : ℝ}
    (_ht : t ∈ Icc 0 T) :
    ∫⁻ ω, ‖discreteQuadraticVariation π (fun s => ⟪CanonicalWienerSpace.path ω s, a⟫) t -
        ‖a‖ ^ 2 * ∑ i ∈ Finset.univ.filter (fun i => π.right i ≤ t), (π.right i - π.left i)‖ₑ ^ 2
      ∂CanonicalWienerSpace.P (T := T) x ≤ ENNReal.ofReal (2 * ‖a‖ ^ 4 * T * π.mesh) := by
  set P := CanonicalWienerSpace.P (T := T) x
  have hPprob := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set S := Finset.univ.filter (fun i : Fin π.m => π.right i ≤ t)
  set D : Fin π.m → CanonicalWienerSpace d T → Rd d := fun i ω =>
    CanonicalWienerSpace.path ω (π.right i) - CanonicalWienerSpace.path ω (π.left i) with hD
  set σ : Fin π.m → ℝ≥0 := fun i => (‖a‖ ^ 2 * (π.right i - π.left i)).toNNReal with hσ
  have hσv : ∀ i, (σ i : ℝ) = ‖a‖ ^ 2 * (π.right i - π.left i) := fun i =>
    Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (sub_pos.2 (π.left_lt_right i)).le)
  set g : Fin π.m → Rd d → ℝ := fun i z => ⟪z, a⟫ ^ 2 - σ i with hg
  set Y : Fin π.m → CanonicalWienerSpace d T → ℝ := fun i => g i ∘ D i with hY
  have hX : ∀ i, HasLaw (fun ω => ⟪D i ω, a⟫) (gaussianReal 0 (σ i)) P := fun i =>
    hasLaw_inner_increment x a (π.t_mem _).1 (π.left_lt_right i) (π.t_mem _).2
  have hm : ∀ (v : ℝ≥0) (n : ℕ), Integrable (fun y : ℝ => y ^ n) (gaussianReal 0 v) :=
    fun v n => (memLp_id_gaussianReal (μ := 0) (v := v) n).integrable_norm_pow' |>.mono'
      (by fun_prop) (Eventually.of_forall fun y => by simp [norm_pow])
  have hsec : ∀ v : ℝ≥0, ∫ y, y ^ 2 ∂gaussianReal 0 v = v := fun v => by
    have := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral (by fun_prop)] at this
    simpa [integral_id_gaussianReal] using this
  set q : Fin π.m → ℝ → ℝ := fun i y => y ^ 2 - σ i with hqdef
  have hYq : ∀ i, Y i = q i ∘ (fun ω => ⟪D i ω, a⟫) := fun i => rfl
  have hq2 : ∀ i, MemLp (q i) 2 (gaussianReal 0 (σ i)) := fun i => by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    have : (fun y : ℝ => q i y ^ 2) =
        fun y => y ^ 4 - 2 * (σ i : ℝ) * y ^ 2 + (σ i : ℝ) ^ 2 := by
      funext y; simp only [hqdef]; ring
    rw [this]
    exact ((hm _ 4).sub ((hm _ 2).const_mul _)).add (integrable_const _)
  have hYm : ∀ i, MemLp (Y i) 2 P := fun i => by rw [hYq]; exact (hX i).memLp_comp (hq2 i)
  have hY0 : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i => by
    rw [hYq, (hX i).integral_comp (by fun_prop)]
    simp only [hqdef]
    rw [integral_sub (hm _ 2) (integrable_const _), hsec]
    simp
  have hYsq : ∀ i, ∫ ω, Y i ω ^ 2 ∂P = 2 * (σ i : ℝ) ^ 2 := fun i => by
    have := (hX i).integral_comp (f := fun y => q i y ^ 2) (by fun_prop)
    rw [← integral_sq_sub_sq_gaussianReal]
    exact this
  have hind : iIndepFun Y P := by
    have := (lemma_A_1.iIndepFun_increments (T := T) x π).comp g fun i => by
      simp only [hg]; fun_prop
    exact this
  have hvar : variance (∑ i ∈ S, Y i) P = ∑ i ∈ S, 2 * (σ i : ℝ) ^ 2 := by
    rw [IndepFun.variance_sum (fun i _ => hYm i) fun i _ j _ hij => hind.indepFun hij]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [variance_eq_integral (hYm i).aestronglyMeasurable.aemeasurable, hY0 i]
    simpa using hYsq i
  have hsumm : MemLp (∑ i ∈ S, Y i) 2 P := memLp_finsetSum' S fun i _ => hYm i
  have hmean : ∫ ω, (∑ i ∈ S, Y i) ω ∂P = 0 := by
    rw [Finset.sum_fn, integral_finsetSum _ fun i _ => (hYm i).integrable one_le_two]
    simp [hY0]
  have hint2 : ∫ ω, ((∑ i ∈ S, Y i) ω) ^ 2 ∂P = ∑ i ∈ S, 2 * (σ i : ℝ) ^ 2 := by
    rw [← hvar, variance_eq_integral hsumm.aestronglyMeasurable.aemeasurable, hmean]
    simp
  have hpt : ∀ ω, discreteQuadraticVariation π (fun s => ⟪CanonicalWienerSpace.path ω s, a⟫) t -
      ‖a‖ ^ 2 * ∑ i ∈ S, (π.right i - π.left i) = (∑ i ∈ S, Y i) ω := fun ω => by
    simp only [discreteQuadraticVariation, Finset.sum_apply, hY, hg, hD, Function.comp_apply,
      Finset.mul_sum, hσv, inner_sub_left]
    rw [← Finset.sum_sub_distrib]
  simp_rw [hpt]
  have hsq : ∀ ω, ‖(∑ i ∈ S, Y i) ω‖ₑ ^ 2 = ENNReal.ofReal (((∑ i ∈ S, Y i) ω) ^ 2) :=
    fun ω => by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp_rw [hsq]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq hsumm.aestronglyMeasurable).1 hsumm)
    (Eventually.of_forall fun ω => sq_nonneg _), hint2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hS := sum_sq_gap_le π t
  calc ∑ i ∈ S, 2 * (σ i : ℝ) ^ 2 = 2 * ‖a‖ ^ 4 * ∑ i ∈ S, (π.right i - π.left i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [hσv]; ring
    _ ≤ 2 * ‖a‖ ^ 4 * (π.mesh * T) := by gcongr
    _ = 2 * ‖a‖ ^ 4 * T * π.mesh := by ring


/-- **Subgoal** (P53.E, QV.5, telescoping over a partition):
`∑_i (φ(t_{i+1}) - φ(t_i)) = φ(T) - φ(0)`. -/
theorem sum_telescope (π : Partition T) (φ : ℝ → ℝ) :
    ∑ i : Fin π.m, (φ (π.right i) - φ (π.left i)) = φ T - φ 0 := by
  set g : ℕ → ℝ := fun k => if h : k ≤ π.m then φ (π.t ⟨k, by omega⟩) else φ T with hg
  have h1 : ∑ i : Fin π.m, (φ (π.right i) - φ (π.left i)) = ∑ i : Fin π.m, (g (i + 1) - g i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (i : ℕ) + 1 ≤ π.m := i.isLt
    have h2 : (i : ℕ) ≤ π.m := i.isLt.le
    simp only [hg, dite_eq_left h1, dite_eq_left h2, Partition.right, Partition.left]
    rfl
  rw [h1, Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k), Finset.sum_range_sub]
  simp only [hg, dite_eq_left le_rfl, dite_eq_left (Nat.zero_le _)]
  rw [show (⟨π.m, by omega⟩ : Fin (π.m + 1)) = Fin.last π.m from rfl, π.t_last,
    show (⟨0, by omega⟩ : Fin (π.m + 1)) = 0 from rfl, π.t_zero]


/-- **Subgoal** (P53.E, quadratic variation, deterministic step): the cells of `π` ending by `t`
cover `[0, t]` up to one cell, `|∑_{t_{i+1} ≤ t} Δt - t| ≤ |π|`. -/
theorem abs_sum_cells_sub_le (π : Partition T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |∑ i ∈ Finset.univ.filter (fun i => π.right i ≤ t), (π.right i - π.left i) - t| ≤ π.mesh := by
  have htel := sum_telescope π (fun s => min s t)
  simp only [min_eq_right ht.2, min_eq_left ht.1] at htel
  rw [sub_zero, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i => π.right i ≤ t)] at htel
  have hin : ∀ i ∈ Finset.univ.filter (fun i => π.right i ≤ t),
      min (π.right i) t - min (π.left i) t = π.right i - π.left i := fun i hi => by
    have hr := (Finset.mem_filter.1 hi).2
    rw [min_eq_left hr, min_eq_left ((π.left_lt_right i).le.trans hr)]
  rw [Finset.sum_congr rfl hin] at htel
  set S := ∑ i ∈ Finset.univ.filter (fun i => π.right i ≤ t), (π.right i - π.left i)
  set c : Fin π.m → ℝ := fun i => min (π.right i) t - min (π.left i) t with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i => sub_nonneg.2 (min_le_min_right _ (π.left_lt_right i).le)
  have hcle : ∀ i, c i ≤ π.mesh := fun i => by
    refine le_trans ?_ (π.gap_le_mesh i)
    simp only [hc]
    rcases le_total (π.right i) t with h | h
    · rw [min_eq_left h, min_eq_left ((π.left_lt_right i).le.trans h)]
    · rw [min_eq_right h]
      rcases le_total (π.left i) t with h' | h'
      · rw [min_eq_left h']; linarith
      · rw [min_eq_right h']; linarith [π.left_lt_right i]
  -- at most one cell with `right > t` has `c > 0`
  have huniq : ∀ i ∈ Finset.univ.filter (fun i => ¬ π.right i ≤ t),
      ∀ j ∈ Finset.univ.filter (fun i => ¬ π.right i ≤ t), 0 < c i → 0 < c j → i = j := by
    intro i hi j hj hci hcj
    have hri := not_le.1 (Finset.mem_filter.1 hi).2
    have hrj := not_le.1 (Finset.mem_filter.1 hj).2
    have hli : π.left i < t := by
      by_contra hh; rw [not_lt] at hh
      simp only [hc, min_eq_right hri.le, min_eq_right hh, sub_self] at hci; exact lt_irrefl _ hci
    have hlj : π.left j < t := by
      by_contra hh; rw [not_lt] at hh
      simp only [hc, min_eq_right hrj.le, min_eq_right hh, sub_self] at hcj; exact lt_irrefl _ hcj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : π.right i ≤ π.left j := π.strictMono.monotone (by
        rw [Fin.le_def]; simp; omega)
      linarith
    · have : π.right j ≤ π.left i := π.strictMono.monotone (by
        rw [Fin.le_def]; simp; omega)
      linarith
  set R := ∑ i ∈ Finset.univ.filter (fun i => ¬ π.right i ≤ t), c i
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => hc0 i
  have hRle : R ≤ π.mesh := by
    by_cases hex : ∃ i ∈ Finset.univ.filter (fun i => ¬ π.right i ≤ t), 0 < c i
    · obtain ⟨i, hi, hci⟩ := hex
      rw [show R = c i from Finset.sum_eq_single_of_mem i hi fun j hj hji => by
        by_contra hne
        exact hji (huniq j hj i hi (lt_of_le_of_ne (hc0 j) (Ne.symm hne)) hci)]
      exact hcle i
    · simp only [not_exists, not_and, not_lt] at hex
      rw [show R = 0 from Finset.sum_eq_zero fun i hi => le_antisymm (hex i hi) (hc0 i)]
      exact π.mesh_nonneg
  rw [abs_le]; constructor <;> linarith


/-- **Subgoal** (P53.E, quadratic variation, from rational times to all times): monotone
functions converging at the rationals of `[0, T]` and at `T` to a continuous limit converge at every
`t ∈ [0, T]`. -/
theorem tendsto_forall_of_rat {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ n, Monotone (f n))
    (hg : ContinuousOn g (Icc 0 T))
    (h : ∀ q : ℚ, (q : ℝ) ∈ Icc 0 T → Tendsto (fun n => f n q) atTop (𝓝 (g q)))
    (hT : Tendsto (fun n => f n T) atTop (𝓝 (g T))) :
    ∀ t ∈ Icc 0 T, Tendsto (fun n => f n t) atTop (𝓝 (g t)) := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with htT | htT
  · rw [htT]; exact hT
  have hgt := hg t ht
  rw [tendsto_order]
  constructor
  · intro b hb
    -- a rational `q ≤ t` in `[0, T]` with `b < g q`
    obtain ⟨q, hq0, hqt, hbq⟩ : ∃ q : ℚ, (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ t ∧ b < g q := by
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · exact ⟨0, by simp, by simp [← h0], by simpa [← h0] using hb⟩
      have hev : ∀ᶠ y in 𝓝[Icc 0 T] t, b < g y := hgt (lt_mem_nhds hb)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt h0 (sub_lt_self t hε) :
        max 0 (t - ε) < t)
      refine ⟨q, (le_max_left _ _).trans hq1.le, hq2.le, hball ⟨?_, ?_, ?_⟩⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith [le_max_right 0 (t - ε)]
      · exact (le_max_left _ _).trans hq1.le
      · linarith
    filter_upwards [(h q ⟨hq0, hqt.trans ht.2⟩).eventually (lt_mem_nhds hbq)] with n hn
    exact hn.trans_le (hf n hqt)
  · intro b hb
    obtain ⟨q, hq0, hqt, hbq⟩ : ∃ q : ℚ, (q : ℝ) ≤ T ∧ t ≤ q ∧ g q < b := by
      have hev : ∀ᶠ y in 𝓝[Icc 0 T] t, g y < b := hgt (gt_mem_nhds hb)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min htT (lt_add_of_pos_right t hε) :
        t < min T (t + ε))
      refine ⟨q, hq2.le.trans (min_le_left _ _), hq1.le, hball ⟨?_, ?_, ?_⟩⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith [min_le_right T (t + ε)]
      · linarith [ht.1]
      · exact hq2.le.trans (min_le_left _ _)
    filter_upwards [(h q ⟨ht.1.trans hqt, hq0⟩).eventually (gt_mem_nhds hbq)] with n hn
    exact (hf n hqt).trans_lt hn


/-- **Subgoal** (P53.E, QV.7): `t ↦ ∑_{t_{i+1} ≤ t} (Δx_i)²` is monotone. -/
theorem monotone_discreteQV (π : Partition T) (x : ℝ → ℝ) :
    Monotone (discreteQuadraticVariation π x) := by
  intro s t hst
  simp only [discreteQuadraticVariation]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => sq_nonneg _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans hst


/-- **Subgoal** (P53.E, QV.6, fixed time): for `∑_n |π_n| < ∞` and `t ∈ [0, T]`, almost surely
`∑_{t_{i+1} ≤ t} ⟨ΔB, a⟩² → |a|² t` (Borel–Cantelli from the variance bound, and the cells ending
by `t` sum to `t` up to `|π_n|`). -/
theorem ae_tendsto_discreteQV_inner_at {π : ℕ → Partition T}
    (hπ : Summable fun n => (π n).mesh) (x a : Rd d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      Tendsto (fun n => discreteQuadraticVariation (π n)
        (fun s => ⟪CanonicalWienerSpace.path ω s, a⟫) t) atTop (𝓝 (‖a‖ ^ 2 * t)) := by
  set C : ℕ → ℝ := fun n =>
    ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t), ((π n).right i - (π n).left i)
  have hC : Tendsto C atTop (𝓝 t) := by
    have hm := hπ.tendsto_atTop_zero
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
      (fun n => ?_) hm)
    rw [Real.norm_eq_abs]; exact abs_sum_cells_sub_le (π n) ht
  set X : ℕ → CanonicalWienerSpace d T → ℝ := fun n ω =>
    discreteQuadraticVariation (π n) (fun s => ⟪CanonicalWienerSpace.path ω s, a⟫) t -
      ‖a‖ ^ 2 * C n
  have hXm : ∀ n, Measurable (X n) := fun n => by
    simp only [X, discreteQuadraticVariation]
    refine Measurable.sub (Finset.measurable_sum _ fun i _ => ?_) measurable_const
    exact (((measurable_B _).inner measurable_const).sub
      ((measurable_B _).inner measurable_const)).pow_const 2
  have hsum : ∑' n, ∫⁻ ω, ‖X n ω‖ₑ ^ 2 ∂CanonicalWienerSpace.P (T := T) x < ∞ := by
    calc ∑' n, ∫⁻ ω, ‖X n ω‖ₑ ^ 2 ∂CanonicalWienerSpace.P (T := T) x
        ≤ ∑' n, ENNReal.ofReal (2 * ‖a‖ ^ 4 * T * (π n).mesh) :=
          ENNReal.tsum_le_tsum fun n => lintegral_discreteQV_sub_sq_le x a (π n) ht
      _ = ENNReal.ofReal (∑' n, 2 * ‖a‖ ^ 4 * T * (π n).mesh) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by
            have := ht.1.trans ht.2; positivity) (π n).mesh_nonneg) (hπ.mul_left _)).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  filter_upwards [ae_tendsto_zero_of_tsum_lintegral_lt_top
    (fun n => ((hXm n).enorm.pow_const 2).aemeasurable) hsum] with ω hω
  have h0 : Tendsto (fun n => X n ω) atTop (𝓝 0) := by
    have : Tendsto (fun n => ‖X n ω‖ₑ) atTop (𝓝 0) := by
      have h2 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hω
      simp only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
      refine h2.congr fun n => ?_
      simp only [Function.comp_apply]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    exact tendsto_zero_iff_enorm_tendsto_zero.2 this
  have := h0.add (hC.const_mul (‖a‖ ^ 2))
  simp only [zero_add] at this
  refine this.congr fun n => ?_
  simp only [X]; ring


/-- **Subgoal** (P53.E, quadratic variation in a fixed direction): with `∑_n |π_n| < ∞`, almost
surely `∑_{t_{i+1} ≤ t} ⟨ΔB, a⟩² → |a|² t` for every `t ∈ [0, T]` (Borel–Cantelli via the
variance bound, then all `t` by monotonicity). -/
theorem ae_tendsto_discreteQV_inner (hT : 0 < T) {π : ℕ → Partition T}
    (hπ : Summable fun n => (π (n + 1)).mesh) (x a : Rd d) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ∀ t ∈ Icc 0 T,
      Tendsto (fun n => discreteQuadraticVariation (π n)
        (fun s => ⟪CanonicalWienerSpace.path ω s, a⟫) t) atTop (𝓝 (‖a‖ ^ 2 * t)) := by
  have hπ' : Summable fun n => (π n).mesh := (summable_nat_add_iff 1).1 hπ
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, (q : ℝ) ∈ Icc 0 T →
      Tendsto (fun n => discreteQuadraticVariation (π n)
        (fun s => ⟪CanonicalWienerSpace.path ω s, a⟫) q) atTop (𝓝 (‖a‖ ^ 2 * q)) := by
    intro q
    by_cases hqT : (q : ℝ) ∈ Icc 0 T
    · filter_upwards [ae_tendsto_discreteQV_inner_at hπ' x a hqT] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h => absurd h hqT
  filter_upwards [ae_all_iff.2 hq,
    ae_tendsto_discreteQV_inner_at hπ' x a (right_mem_Icc.2 hT.le)] with ω hω hωT
  exact tendsto_forall_of_rat (fun n => monotone_discreteQV (π n) _)
    (continuous_const.mul continuous_id).continuousOn hω hωT


/-- **Subgoal** (P53.E, Brownian paths have quadratic variation along `π`): under Assumption 2,
almost every path has `[B^i]_π(t) = t` and `[B^i + B^j]_π(t) = |e_i + e_j|² t` (directions `e_i`
and `e_i + e_j`; `Rd.coord i y = ⟨y, e_i⟩`). -/
theorem ae_hasQuadraticVariation_path (hT : 0 < T) {π : ℕ → Partition T}
    (h2 : GeometricMeshDecay π) (x : Rd d) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      Nonempty (HasQuadraticVariation π (CanonicalWienerSpace.path ω)) := by
  have hπ := h2.summable_mesh hT
  have hc := ae_all_iff.2 fun i : Fin d =>
    ae_tendsto_discreteQV_inner hT hπ x (Rd.basisVec i)
  have hp := ae_all_iff.2 fun i : Fin d => ae_all_iff.2 fun j : Fin d =>
    ae_tendsto_discreteQV_inner hT hπ x (Rd.basisVec i + Rd.basisVec j)
  filter_upwards [hc, hp] with ω hωc hωp
  have hmk : ∀ (c : ℝ), 0 ≤ c → ∀ (y : ℝ → ℝ),
      (∀ t ∈ Icc 0 T, Tendsto (fun n => discreteQuadraticVariation (π n) y t) atTop
        (𝓝 (c * t))) → HasScalarQuadraticVariation π y := fun c hc y hy =>
    { qv := fun t => c * t
      tendsto := hy
      continuousOn := (continuous_const.mul continuous_id).continuousOn
      monotoneOn := fun a _ b _ hab => mul_le_mul_of_nonneg_left hab hc }
  refine ⟨{ coord := fun i => hmk _ (sq_nonneg _) _ (hωc i)
            pair := fun i j => hmk (‖Rd.basisVec i + Rd.basisVec j‖ ^ 2) (sq_nonneg _) _
              fun t ht => by simpa only [Rd.coord, inner_add_right] using hωp i j t ht }⟩


/-- **Subgoal** (P53.E, `J_m → J` uniformly): with `D_m^R := ∫_0^{·∧τ_R} (g_m(B) - G(B)) dB`
(existing by the `L²` theory), `sup_t |D_m^R| → 0` a.s. for each `R`, `D_m^R = J_m - J` when
`τ_R = ∞`, and every path has `τ_R = ∞` for some `R`. -/
theorem ae_tendsto_sup_J (x₀ : Rd d) (g : ℕ → Rd d → Rd d) (G : Rd d → Rd d)
    (hg : ∀ m, Measurable (g m)) (hG : Measurable G)
    (Jm : ℕ → ℝ → CanonicalWienerSpace d T → ℝ) (J : ℝ → CanonicalWienerSpace d T → ℝ)
    (hJm : ∀ m, ∀ t ∈ Icc 0 T,
      IsL2ItoIntegral x₀ (fun u ω => g m (CanonicalWienerSpace.path ω u)) t (Jm m t))
    (hJmc : ∀ m, ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀,
      ContinuousOn (fun t => Jm m t ω) (Icc 0 T))
    (hJ : IsLocalItoIntegral x₀ (fun u ω => G (CanonicalWienerSpace.path ω u)) J)
    (hsum : ∀ R : ℕ, 1 ≤ R → ∑' m, ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖stoppedIntegrand (fun u ω =>
      g m (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)) R u ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x₀ < ∞) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀,
      Tendsto (fun m => ⨆ t ∈ Icc 0 T, ‖Jm m t ω - J t ω‖ₑ) atTop (𝓝 0) := by
  -- the stopped differences `D_m^R(t) = ∫_0^{t ∧ τ_R} (g_m(B) - G(B)) dB`, continuous versions
  have hex : ∀ R m : ℕ, ∃ D : ℝ → CanonicalWienerSpace d T → ℝ, 1 ≤ R →
      (∀ t ∈ Icc 0 T, IsL2ItoIntegral x₀ (stoppedIntegrand (fun u ω =>
        g m (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)) R) t (D t)) ∧
      ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, ContinuousOn (fun t => D t ω) (Icc 0 T) := by
    intro R m
    by_cases hR : 1 ≤ R
    · obtain ⟨D, h1, h2⟩ := itoL2.exists_continuous_isL2ItoIntegral x₀
        (isProgressive_stoppedIntegrand ((hg m).sub hG) R)
        (lt_of_le_of_lt (ENNReal.le_tsum (f := fun m => ∫⁻ ω, (∫⁻ u in Ioc 0 T,
          ‖stoppedIntegrand (fun u ω => g m (CanonicalWienerSpace.path ω u) -
            G (CanonicalWienerSpace.path ω u)) R u ω‖ₑ ^ 2)
              ∂CanonicalWienerSpace.P (T := T) x₀) m) (hsum R hR))
      exact ⟨D, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hR⟩
  choose D hD using hex
  have h1 : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, ∀ R : ℕ, 1 ≤ R →
      Tendsto (fun m => ⨆ t ∈ Icc 0 T, ‖D R m t ω‖ₑ) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun R => ?_
    by_cases hR : 1 ≤ R
    · exact (ae_tendsto_sup_stopped x₀ R g G (D R) (fun m => (hD R m hR).1)
        (fun m => (hD R m hR).2) (hsum R hR)).mono fun ω h _ => h
    · exact Eventually.of_forall fun ω h => absurd h hR
  have h2 : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, ∀ R m : ℕ, 1 ≤ R →
      CanonicalWienerSpace.exitTime R ω = ⊤ → ∀ t ∈ Icc 0 T, D R m t ω = Jm m t ω - J t ω := by
    refine ae_all_iff.2 fun R => ae_all_iff.2 fun m => ?_
    by_cases hR : 1 ≤ R
    · exact (ae_stopped_eq_sub x₀ hR (g m) G (D R m) (Jm m) J (hD R m hR).1 (hD R m hR).2
        (hJm m) (hJmc m) hJ).mono fun ω h _ => h
    · exact Eventually.of_forall fun ω h => absurd h hR
  filter_upwards [h1, h2] with ω h1 h2
  obtain ⟨R, hR, hτ⟩ := exists_exitTime_eq_top ω
  refine (h1 R hR).congr fun m => ?_
  exact iSup_congr fun t => iSup_congr fun ht => by rw [h2 R m hR hτ t ht]


/-- **Subgoal** (P53.E, Theorem 5.1 identifies the limit): if the Föllmer integrals of `∇F_m`
converge to `J(t)`, the weak pathwise integral of Theorem 5.1 is `J(t)` (uniqueness of limits in
`theorem_5_1_tendsto`). -/
theorem weakPathwiseIntegral_eq_limit {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) {F : Rd d → ℝ} (hF : MemW 2 1 F)
    {H : Rd d → (Rd d →L[ℝ] Rd d)} (hH : IsWeakHessian F H)
    (A : ApproximatingSequence π ω F H) {J : ℝ → ℝ}
    (hJ : ∀ t ∈ Icc 0 T,
      Tendsto (fun m => follmerIntegral π (gradient (A.seq m)) ω t) atTop (𝓝 (J t))) :
    ∀ t ∈ Icc 0 T, weakPathwiseIntegral A t = J t := by
  intro t ht
  exact tendsto_nhds_unique ((theorem_5_1_tendsto hω hQV hosc hF hH A t ht).1) (hJ t ht)


/-- **Subgoal** (P53.E, assembly of Proposition 5.3): `E = E_0 ∪ E_1`; for `x₀ ∉ E`, `J` is the
local Itô integral of `∇F(B)`, `J_m → J` uniformly, the Föllmer integrals of `∇F_m` are `J_m`,
so Theorem 5.1 gives `∫ ∇F(B) d^π B = J` and the Itô formula. Same statement as
`proposition_5_3`. -/
theorem proposition_5_3_proof {π : ℕ → Partition T} (hT : 0 < T)
    (h1 : BalancedPartitions π) (h2 : GeometricMeshDecay π) {p : ℝ} (hp : 1 < p)
    {F : Rd d → ℝ} (hF : MemW2Plus p F) (hF1 : MemW 2 1 F) (hFloc : MemWLoc 1 2 F)
    {G : Rd d → Rd d} (hG : IsWeakGradient F G) (hGm : Measurable G)
    (hFrep : ∀ x, IsLebesguePoint F x → F x = preciseRepresentative F x) :
    ∃ H : Rd d → (Rd d →L[ℝ] Rd d), IsWeakHessian F H ∧ ∃ Fm : ℕ → Rd d → ℝ,
      (∀ m, 1 ≤ m → ContDiffBounded 2 (Fm m) ∧ MemW 2 1 (Fm m)) ∧
      ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x₀ ∉ E,
        ∃ J : ℝ → CanonicalWienerSpace d T → ℝ,
          IsLocalItoIntegral x₀ (fun u ω => G (CanonicalWienerSpace.path ω u)) J ∧
          ∀ᵐ ω ∂(CanonicalWienerSpace.P (T := T) x₀),
            ∃ A : ApproximatingSequence π (CanonicalWienerSpace.path ω) F H, A.seq = Fm ∧
              ∀ t ∈ Icc 0 T, weakPathwiseIntegral A t = J t ω ∧
                F (CanonicalWienerSpace.path ω t) - F (CanonicalWienerSpace.path ω 0) =
                  J t ω + 1 / 2 * weakCovariation A t := by
  -- Theorem 5.2's deterministic sequence `F_m`, with `∇F_m → ∇F` in `L²_loc`
  obtain ⟨H, hH, F0, hF0, hfin, hL2, E0, hE0, hdet⟩ :=
    theorem_5_2_deterministic_grad hT h1 h2 hp hF hF1 hFloc hG hFrep
  -- a subsequence with `∑_m ‖∇F_m - ∇F‖²_{L²(B_R)} < ∞`, indexed from `φ(1)` so all `F_m ∈ C²_b`
  obtain ⟨φ0, hφ0, hsum0⟩ := exists_subseq_summable_L2_ball (fun m => gradient (F0 m)) G hfin hL2
  set φ : ℕ → ℕ := fun m => φ0 (m + 1) with hφdef
  have hφ : StrictMono φ := fun a b hab => hφ0 (Nat.succ_lt_succ hab)
  set Fm : ℕ → Rd d → ℝ := fun m => F0 (φ m) with hFmdef
  have hFm : ∀ m, ContDiffBounded 2 (Fm m) ∧ MemW 2 1 (Fm m) := fun m =>
    hF0 _ (le_trans (Nat.succ_le_succ (Nat.zero_le m)) (hφ0.id_le (m + 1)))
  set g : ℕ → Rd d → Rd d := fun m => gradient (Fm m) with hgdef
  choose K hK using fun m => lipschitz_gradient_of_contDiffBounded (hFm m).1
  have hg : ∀ m, Measurable (g m) := fun m => (hK m).continuous.measurable
  have hsum : ∀ R : ℕ, 1 ≤ R →
      ∑' m, ∫⁻ y in Metric.ball (0 : Rd d) R, ‖g m y - G y‖ₑ ^ 2 < ∞ := fun R hR =>
    lt_of_le_of_lt (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective
      (fun m => ∫⁻ y in Metric.ball (0 : Rd d) R, ‖gradient (F0 (φ0 m)) y - G y‖ₑ ^ 2))
      (hsum0 R hR)
  -- `H_R`, `G_R` and the polar set `E_1` (Lemma B.1)
  have hHRm : ∀ R : ℕ, Measurable ((Metric.ball (0 : Rd d) R).indicator
      (fun y => ∑' m, ‖g m y - G y‖ₑ ^ 2)) := fun R =>
    (Measurable.tsum fun m => ((hg m).sub hGm).enorm.pow_const 2).indicator measurableSet_ball
  have hGRm : ∀ R : ℕ, Measurable ((Metric.ball (0 : Rd d) R).indicator
      (fun y => ‖G y‖ₑ ^ 2)) := fun R => (hGm.enorm.pow_const 2).indicator measurableSet_ball
  obtain ⟨E1, hE1, hpot⟩ := exists_polar_E1 (T := T)
    (fun R => (Metric.ball (0 : Rd d) R).indicator (fun y => ∑' m, ‖g m y - G y‖ₑ ^ 2))
    (fun R => (Metric.ball (0 : Rd d) R).indicator (fun y => ‖G y‖ₑ ^ 2)) hHRm hGRm
    (fun R hR => by
      rw [lintegral_indicator measurableSet_ball]
      exact lintegral_HR_lt_top g G hg hGm R (hsum R hR))
    (fun R _ => by
      rw [lintegral_indicator measurableSet_ball]
      exact lintegral_GR_lt_top hFloc hG R)
  refine ⟨H, hH, Fm, fun m _ => hFm m, E0 ∪ E1, theorem_5_2.isBrownianPolar_union hE0 hE1,
    fun x₀ hx₀ => ?_⟩
  have hx0 : x₀ ∉ E0 := fun h => hx₀ (Or.inl h)
  have hx1 : x₀ ∉ E1 := fun h => hx₀ (Or.inr h)
  -- the local Itô integral `J` of `∇F(B)` and the `L²` integrals `J_m` of `∇F_m(B)`
  obtain ⟨J, hJ⟩ := exists_isLocalItoIntegral (T := T) x₀ hGm fun R hR =>
    lintegral_stopped_sq_lt_top x₀ hGm R (hpot x₀ hx1 R hR).2
  have hsumS : ∀ R : ℕ, 1 ≤ R → ∑' m, ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖stoppedIntegrand (fun u ω =>
      g m (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)) R u ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x₀ < ∞ := fun R hR =>
    tsum_lintegral_stopped_sub_lt_top x₀ g G hg hGm R (hpot x₀ hx1 R hR).1
  choose Jm hJm hJmc using fun m => exists_isL2ItoIntegral_of_lipschitz (T := T) x₀ (hK m)
  refine ⟨J, hJ, ?_⟩
  filter_upwards [ae_tendsto_sup_J x₀ g G hg hGm Jm J hJm hJmc hJ hsumS,
    ae_follmerIntegral_eq (π := π) x₀ g Jm fun m =>
      ae_tendsto_sup_itoRiemannSum_sub hT h2 x₀ (hK m) (Jm m) (hJm m) (hJmc m),
    hdet x₀ hx0, ae_hasQuadraticVariation_path hT h2 x₀] with ω hJJ hfol hd hQV
  obtain ⟨-, hp1, hp2⟩ := theorem52_subseq hφ hd.1 hd.2
  let A : ApproximatingSequence π (CanonicalWienerSpace.path ω) F H :=
    ⟨Fm, fun m _ => (hFm m).1, fun m _ => (hFm m).2, hp1, hp2⟩
  have hlim : ∀ t ∈ Icc 0 T, Tendsto (fun m => follmerIntegral π (gradient (A.seq m))
      (CanonicalWienerSpace.path ω) t) atTop (𝓝 (J t ω)) := by
    intro t ht
    refine Tendsto.congr (fun m => (hfol m t ht).symm) ?_
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJJ (fun _ => zero_le)
      fun m => ?_
    rw [edist_eq_enorm_sub]
    exact le_iSup₂ (f := fun t (_ : t ∈ Icc 0 T) => ‖Jm m t ω - J t ω‖ₑ) t ht
  have hQV' := hQV.some
  have hw := weakPathwiseIntegral_eq_limit (theorem_5_2.continuousOn_path ω) hQV'
    (theorem_5_2.vanishes_path hT h2 ω) hF1 hH A hlim
  refine ⟨A, rfl, fun t ht => ⟨hw t ht, ?_⟩⟩
  rw [theorem_5_1 (theorem_5_2.continuousOn_path ω) hQV' (theorem_5_2.vanishes_path hT h2 ω)
    hF1 hH A t ht, hw t ht]


end proposition_5_3

end WeakPathwiseIto
