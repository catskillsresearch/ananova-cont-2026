/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Sobolev.MemWLoc
public import WeakPathwiseIto.Sobolev.MemW2Plus
public import WeakPathwiseIto.Main.Remark54DimOne
public import WeakPathwiseIto.Main.Remark54Sufficient
public import WeakPathwiseIto.Main.Remark54NotImplied

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

/-- **Remark 5.4** (dimension one). For `d = 1`, `F ∈ W^{1,2}_loc(ℝ)` iff `F` is (a.e. equal to)
a locally absolutely continuous function with `F' ∈ L^2_loc(ℝ)`. -/
theorem remark_5_4_dim_one (F : Rd 1 → ℝ) :
    MemWLoc 1 2 F ↔ ∃ G : ℝ → ℝ, (∀ᵐ v, F v = G (Rd.coord 0 v)) ∧
      (∀ a b, AbsolutelyContinuousOnInterval G a b) ∧
      ∀ a b, MemLp (deriv G) 2 (volume.restrict (Icc a b)) :=
  ⟨remark_5_4.dim_one.exists_ac_of_memWLoc F, remark_5_4.dim_one.memWLoc_of_ac F⟩

/-- **Remark 5.4** (no automatic implication). `F ∈ W^{2+,p}(ℝ^d) ∩ W^{2,1}(ℝ^d)` does not
imply `F ∈ W^{1,2}_loc(ℝ^d)` for every `p > 1` and every dimension `d`. -/
theorem remark_5_4_not_implied : ∃ (d : ℕ) (p : ℝ) (F : Rd d → ℝ),
    1 < p ∧ MemW2Plus p F ∧ MemW 2 1 F ∧ ¬ MemWLoc 1 2 F :=
  ⟨10, 3 / 2, remark_5_4.not_implied.counterexample, by norm_num,
    remark_5_4.not_implied.memW2Plus_counterexample,
    remark_5_4.not_implied.memW_two_one_counterexample,
    remark_5_4.not_implied.not_memWLoc_counterexample⟩

/-- **Remark 5.4** (sufficient Sobolev embedding condition). If `F ∈ W^{2+s,p}(ℝ^d)` for some
`s ∈ (0, 1)`, `p > 1`, with `1 + s > d (1/p - 1/2)`, then `F ∈ W^{1,2}_loc(ℝ^d)`. -/
theorem remark_5_4_sufficient {d : ℕ} {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 1 < p)
    {F : Rd d → ℝ} (hF : MemW2PlusS s p F) (hcond : (d : ℝ) * (1 / p - 1 / 2) < 1 + s) :
    MemWLoc 1 2 F := by
  obtain ⟨G, hG, hG2⟩ := remark_5_4.sufficient.exists_grad_memLp_two_loc hs hp hF hcond
  exact remark_5_4.sufficient.memWLoc_of_grad
    (remark_5_4.sufficient.memLp_two_loc_of_grad hG hG2) hG hG2

/-- **Remark 5.4** (`p ≥ 2`). For `p ≥ 2`, `F ∈ W^{2+,p}(ℝ^d)` implies `F ∈ W^{1,2}_loc(ℝ^d)`. -/
theorem remark_5_4_two_le {d : ℕ} {p : ℝ} (hp : 2 ≤ p) {F : Rd d → ℝ} (hF : MemW2Plus p F) :
    MemWLoc 1 2 F := by
  obtain ⟨s, hs, hS⟩ := hF
  refine remark_5_4_sufficient hs (by linarith) hS ?_
  have h1 : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
  have h2 : (d : ℝ) * (1 / p - 1 / 2) ≤ (d : ℝ) * 0 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
  linarith [hs.1]

end WeakPathwiseIto
