/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Basic.Partition

@[expose] public section

noncomputable section

open Set

namespace WeakPathwiseIto

namespace Partition

/-- The left grid point of the proof of Proposition 5.3: for a partition
`π = {t_0 < ⋯ < t_m}` of `[0, T]`, `η(s) := t_i` for `s ∈ [t_i, t_{i+1})` (the paper's `η_n` for
`π = π_n`), and `η(s) := 0` off `[0, T)`. -/
def eta {T : ℝ} (π : Partition T) (s : ℝ) : ℝ :=
  ∑ i : Fin π.m, (Ico (π.left i) (π.right i)).indicator (fun _ => π.left i) s

/-- **Subgoal** (P53.D, helper): distinct cells `[t_i, t_{i+1})` are disjoint. -/
theorem cells_disjoint {T : ℝ} (π : Partition T) {i j : Fin π.m} (hij : i ≠ j) {s : ℝ}
    (hi : s ∈ Ico (π.left i) (π.right i)) : s ∉ Ico (π.left j) (π.right j) := by
  intro hj
  rcases lt_or_gt_of_ne hij with h | h
  · have : π.right i ≤ π.left j := π.strictMono.monotone (by
      rw [Fin.le_def]; simp [Fin.lt_def.1 h])
    linarith [hi.2, hj.1]
  · have : π.right j ≤ π.left i := π.strictMono.monotone (by
      rw [Fin.le_def]; simp [Fin.lt_def.1 h])
    linarith [hj.2, hi.1]

/-- **Subgoal** (P53.D, helper): on the `i`-th cell, `η(s) = t_i`. -/
theorem eta_of_mem_Ico {T : ℝ} (π : Partition T) {i : Fin π.m} {s : ℝ}
    (hs : s ∈ Ico (π.left i) (π.right i)) : π.eta s = π.left i := by
  unfold eta
  rw [Finset.sum_eq_single i]
  · simp [hs]
  · intro j _ hji
    exact Set.indicator_of_notMem (π.cells_disjoint hji.symm hs) _
  · simp

/-- **Subgoal** (P53.D, helper): the cells cover `[0, T)`. -/
theorem exists_mem_Ico {T : ℝ} (π : Partition T) {s : ℝ} (hs : s ∈ Ico 0 T) :
    ∃ i : Fin π.m, s ∈ Ico (π.left i) (π.right i) := by
  classical
  set S : Finset (Fin (π.m + 1)) := Finset.univ.filter fun j => π.t j ≤ s with hS
  have hne : S.Nonempty := ⟨0, by simp [hS, π.t_zero, hs.1]⟩
  set j := S.max' hne with hj
  have hjS : π.t j ≤ s := by
    have := S.max'_mem hne
    simpa [hS] using this
  have hjl : j ≠ Fin.last π.m := by
    intro h
    rw [h, π.t_last] at hjS
    exact absurd hs.2 (not_lt.2 hjS)
  obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 hjl
  refine ⟨i, ?_, ?_⟩
  · simpa [left, hi] using hjS
  · by_contra hcon
    rw [not_lt] at hcon
    have hmem : i.succ ∈ S := by simpa [hS] using (show π.t i.succ ≤ s from hcon)
    have := S.le_max' _ hmem
    rw [← hj, ← hi] at this
    exact absurd this (not_le.2 (by simp [Fin.lt_def]))

/-- **Subgoal** (P53.D, helper): `η` is measurable. -/
theorem measurable_eta {T : ℝ} (π : Partition T) : Measurable π.eta := by
  unfold eta
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_const.indicator measurableSet_Ico)

/-- **Subgoal** (P53.D, helper): for `s` in the `i`-th cell, `0 ≤ s - η(s) ≤ |π|`. -/
theorem eta_le_of_mem_Ico {T : ℝ} (π : Partition T) {i : Fin π.m} {s : ℝ}
    (hs : s ∈ Ico (π.left i) (π.right i)) : π.eta s ≤ s ∧ s - π.eta s ≤ π.mesh := by
  rw [π.eta_of_mem_Ico hs]
  exact ⟨hs.1, by linarith [hs.2, π.gap_le_mesh i]⟩

/-- **Subgoal** (P53.D, helper): `η(s) ∈ [0, T]` for every `s`. -/
theorem eta_mem_Icc {T : ℝ} (π : Partition T) (s : ℝ) : π.eta s ∈ Icc 0 T := by
  by_cases h : ∃ i : Fin π.m, s ∈ Ico (π.left i) (π.right i)
  · obtain ⟨i, hi⟩ := h
    rw [π.eta_of_mem_Ico hi]
    exact π.t_mem _
  · push Not at h
    have : π.eta s = 0 := by
      unfold eta
      exact Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (h i) _
    rw [this]
    have h0 := π.t_mem 0
    rw [π.t_zero] at h0
    exact ⟨le_rfl, h0.1.trans h0.2⟩

end Partition

end WeakPathwiseIto
