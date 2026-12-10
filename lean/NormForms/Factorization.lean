/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # Recovering normalized linear factors, with multiplicity, from their product -/

@[expose] public section
noncomputable section
namespace NormForms
open MvPolynomial Finset
variable {J F : Type*} [Fintype J] [Field F]

def linearPolynomial (v : J → F) : MvPolynomial J F := ∑ i, C (v i)*X i

theorem linearPolynomial_injective : Function.Injective (linearPolynomial (J := J) (F := F)) := by
  classical
  intro a b h
  funext i
  have eq := congrArg (eval (Pi.single i (1:F))) h
  simpa [linearPolynomial,Pi.single_apply] using eq

def splitProduct (s : Multiset (J → F)) := (s.map linearPolynomial).prod

private def pencil (a : J → F) : MvPolynomial J F →+* Polynomial (MvPolynomial J F) :=
  eval₂Hom (Polynomial.C.comp C) fun j => Polynomial.C (C (a j)) * Polynomial.X - Polynomial.C (X j)

private theorem pencil_factor {a v : J → F} (h : ∑ i, v i*a i=1) :
    pencil a (linearPolynomial v) = Polynomial.X - Polynomial.C (linearPolynomial v) := by
  unfold linearPolynomial pencil
  rw [_root_.map_sum]
  simp only [_root_.map_mul,eval₂Hom_C,eval₂Hom_X',RingHom.comp_apply,mul_sub,
    Finset.sum_sub_distrib,←mul_assoc]
  simp only [←_root_.map_mul,←Finset.sum_mul,←_root_.map_sum,h,map_one,one_mul]

theorem normalized_factorization_unique {a : J → F} {s t : Multiset (J → F)}
    (hs : ∀ v ∈ s, ∑ i, v i*a i=1) (ht : ∀ v ∈ t, ∑ i, v i*a i=1)
    (e : splitProduct s=splitProduct t) : s=t := by
  classical
  have recov (m : Multiset (J → F)) (hm : ∀ v ∈ m, ∑ i, v i*a i=1) :
      (pencil a (splitProduct m)).roots = m.map linearPolynomial := by
    have prodEq : pencil a (splitProduct m) =
        ((m.map linearPolynomial).map (fun q => Polynomial.X - Polynomial.C q)).prod := by
      induction m using Multiset.induction_on with
      | empty => simp [splitProduct]
      | cons v m ih =>
        have hv := pencil_factor (hm v (by simp))
        have tail := ih (fun x hx => hm x (Multiset.mem_cons_of_mem hx))
        simpa only [splitProduct,Multiset.map_cons,Multiset.prod_cons,_root_.map_mul,hv] using
          congrArg (fun q => (Polynomial.X - Polynomial.C (linearPolynomial v))*q) tail
    rw [prodEq,Polynomial.roots_multiset_prod_X_sub_C]
  exact Multiset.map_injective linearPolynomial_injective ((recov s hs).symm.trans ((congrArg (fun P => (pencil a P).roots) e).trans (recov t ht)))

theorem map_splitProduct {E : Type*} [Field E] (f : F →+* E) (s : Multiset (J → F)) :
    MvPolynomial.map f (splitProduct s) = splitProduct (s.map (fun v => f ∘ v)) := by
  induction s using Multiset.induction_on with
  | empty => simp [splitProduct]
  | cons v s ih =>
    simp only [splitProduct,Multiset.map_cons,Multiset.prod_cons,_root_.map_mul] at ih ⊢
    rw [ih]
    simp [linearPolynomial,Function.comp_def]

end NormForms
