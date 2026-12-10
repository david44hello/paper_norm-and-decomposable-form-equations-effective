/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import NormForms.Terminal
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Tactic

/-! # A finite multiplication test for terminal norm subspaces -/

@[expose] public section
noncomputable section
namespace NormForms
open IntermediateField Module
variable {K L Ω : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

/-- Given a basis of the normalized subspace, it suffices to check its
finitely many pairwise products. This criterion uses arithmetic in L only. -/
theorem terminal_multiplication_table {V : Submodule K L} {μ : L} (hm : μ ∈ V) (hn : μ≠0)
    {ι : Type*} [Fintype ι] (B : Basis ι K (normalizedSpace V μ)) :
    factorCount Ω V = finrank K V ↔
      ∀ i j, (B i:L)*(B j:L) ∈ normalizedSpace V μ := by
  classical
  let W := normalizedSpace V μ
  have mem (x : L) : x ∈ W ↔ μ*x ∈ V := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa [LinearMap.mulLeft_apply,←mul_assoc,hn] using hy
    · intro h
      exact ⟨μ*x,h,by simp [LinearMap.mulLeft_apply,←mul_assoc,hn]⟩
  have criterion := (terminal_norm_form (Ω := Ω) V hm hn).2.2.1
  constructor
  · intro h i j
    obtain ⟨H,he⟩ := criterion.mp h
    exact (mem _).mpr ((he _).mpr (H.mul_mem ((he _).mp ((mem _).mp (B i).property))
      ((he _).mp ((mem _).mp (B j).property))))
  · intro h
    have mul (x y : L) (hx : x ∈ W) (hy : y ∈ W) : x*y ∈ W := by
      let a := B.repr ⟨x,hx⟩
      let b := B.repr ⟨y,hy⟩
      have ex : (∑ i, a i • (B i:L))=x := by simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, a] using congrArg Subtype.val (B.sum_repr (⟨x,hx⟩ : W))
      have ey : (∑ j, b j • (B j:L))=y := by simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, b] using congrArg Subtype.val (B.sum_repr (⟨y,hy⟩ : W))
      rw [←ex,←ey,Finset.sum_mul]
      apply W.sum_mem; intro i _
      rw [Finset.mul_sum]; apply W.sum_mem; intro j _
      simpa [smul_mul_assoc,mul_smul_comm] using W.smul_mem (b j) (W.smul_mem (a i) (h i j))
    let A := W.toSubalgebra ((mem 1).mpr (by simpa using hm)) mul
    let H := ratioField V μ
    have eq : H.toSubalgebra = A := by
      change (IntermediateField.adjoin K (A : Set L)).toSubalgebra = A
      rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)]
      exact Algebra.adjoin_eq A
    exact criterion.mpr ⟨H,fun x => (mem x).symm.trans (show x ∈ A ↔ x ∈ H.toSubalgebra by rw [eq])⟩

end NormForms
