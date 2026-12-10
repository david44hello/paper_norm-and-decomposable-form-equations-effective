/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import NormForms.Partition
import Mathlib.Tactic

/-! # The ratios on every minimal vanishing block form a nondegenerate unit equation -/

@[expose] public section
namespace NormForms
open Finset
theorem vanishing_unit_ratios {ι F : Type*} [DecidableEq ι] [Field F]
    (s : Finset ι) (a u : ι → Fˣ) (zero : ∑ i ∈ s, (a i:F)*(u i:F)=0) :
    ∃ blocks : Finset (Finset ι), blocks.biUnion id=s ∧
      (∀ B∈blocks, ∀ C∈blocks, B≠C → Disjoint B C) ∧
      ∀ B∈blocks, 2 ≤ B.card ∧ ∀ j∈B,
        (∑ i ∈ B.erase j, (-((a i:F)/a j))*((u i:F)/u j))=1 ∧
        ∀ C ⊆ B.erase j, C.Nonempty → (∑ i ∈ C, (-((a i:F)/a j))*((u i:F)/u j))≠0 := by
  classical
  let v (i : ι) := (a i:F)*(u i:F)
  have nz (i) : v i ≠ 0 := mul_ne_zero (a i).ne_zero (u i).ne_zero
  obtain ⟨S,union,disj,hS⟩ := minimal_zero_partition s v (fun i _ => nz i) zero
  refine ⟨S,union,disj,fun B hB => ⟨(hS _ hB).1,fun j hj => ?_⟩⟩
  have total := (hS B hB).2.1
  have scale (C : Finset ι) : (∑ i ∈ C, (-((a i:F)/a j))*((u i:F)/u j)) =
      -(v j)⁻¹*(∑ i ∈ C, v i) := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; simp [v,div_eq_mul_inv]; ring
  constructor
  · rw [scale]
    have h := sum_erase_add B v hj
    rw [total] at h
    rw [eq_neg_of_add_eq_zero_left h,neg_mul_neg,inv_mul_cancel₀ (nz j)]
  · intro C sub pos
    rw [scale]
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (nz j)))
      ((hS _ hB).2.2 C (lt_of_le_of_lt sub (erase_ssubset hj)) pos)

end NormForms
