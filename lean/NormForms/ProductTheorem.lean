/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import NormForms.Descent
import Mathlib.Tactic

/-! # Terminal decomposable form identity in base-field coordinates -/

@[expose] public section
noncomputable section
namespace NormForms
open Module

/-- Terminal factorization, for raw linear factors in an algebraic closure.
The degrees and multiplicities add up to the actual number of coordinates
and factors. The conclusion includes the coordinate isomorphism. -/
theorem terminal_etale_structure {K Ω J : Type*} [Field K] [CharZero K] [Field Ω]
    [Algebra K Ω] [IsAlgClosed Ω] [IsAlgClosure K Ω] [Fintype J] [DecidableEq (J → Ω)]
    (P : MvPolynomial J K) (hp : P≠0) (c : Ω) (s : Multiset (J → Ω))
    (split : MvPolynomial.map (algebraMap K Ω) P = MvPolynomial.C c * splitProduct s)
    (rank : Submodule.span Ω {v | v ∈ s}=⊤)
    (terminal : Nat.card (Quotient (lineEquiv s)) = Fintype.card J) :
    ∃ (n : ℕ) (H : Fin n → IntermediateField K Ω) (m : Fin n → ℕ) (u : Kˣ)
      (Φ : (J → K) ≃ₗ[K] (∀ i, H i)), (∀ i, 0 < m i) ∧
      (∑ i, finrank K (H i)) = Fintype.card J ∧
      (∑ i, m i * finrank K (H i)) = s.card ∧
      ∀ z, MvPolynomial.eval z P = u * ∏ i, Algebra.norm K (Φ z i)^m i := by
  classical
  obtain ⟨a,ha,Φ,_,deg,prod⟩ := decomposable_terminal_descent P hp c s split rank terminal
  let t := s.map (normalRow a)
  let I := OrbitIndex K t.toFinset
  let e := Fintype.equivFin I
  let H (j : I) := orbitField j
  let m (j : I) := t.count (rep K j).val
  let Ψ : (J → K) ≃ₗ[K] (∀ j : Fin (Fintype.card I), H (e.symm j)) :=
    Φ.trans (LinearEquiv.piCongrLeft' K (fun i : I => ↥(H i)) e)
  refine ⟨Fintype.card I,H ∘ e.symm,m ∘ e.symm,Units.mk0 _ ha,Ψ,fun j => ?_,?_,?_,fun z => ?_⟩
  · exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (rep K (e.symm j)).property)
  · change (∑ j, finrank K (H (e.symm j))) = Fintype.card J
    rw [e.symm.sum_comp (fun i => finrank K (H i)),←finrank_pi_fintype]
    exact Φ.finrank_eq.symm.trans (finrank_pi ..)
  · exact (e.symm.sum_comp (fun i => m i * finrank K (H i))).trans deg
  · rw [prod]
    congr 1
    exact (e.symm.prod_comp (fun i : I => Algebra.norm K (Φ z i)^m i)).symm

end NormForms
