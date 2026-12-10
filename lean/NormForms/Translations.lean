/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic

/-! # Infinite integral solution fibers from a rank defect -/

@[expose] public section
noncomputable section
namespace NormForms
open Set
open scoped nonZeroDivisors
variable {A K E J I : Type*} [CommRing A] [IsDomain A] [Infinite A]
  [Field K] [Algebra A K] [IsFractionRing A K] [Field E] [Algebra K E] [Fintype J] [Fintype I]

/-- A rational common kernel direction yields an infinite integral line of solutions
through every integral base solution, after one common denominator is cleared. -/
theorem rank_defect_infinite (l : I → (J → K) →ₗ[K] E) (c b : E) (x : J → A)
    (solution : c*(∏ i, l i (algebraMap A K ∘ x))=b)
    (defect : ∃ w : J → K, w≠0 ∧ ∀ i, l i w=0) :
    ∃ d : J → A, d≠0 ∧ (∀ i, l i (algebraMap A K ∘ d)=0) ∧
      (∀ t : A, c*(∏ i, l i (algebraMap A K ∘ (x+t • d)))=b) ∧
      Set.Infinite {y : J → A | c*(∏ i, l i (algebraMap A K ∘ y))=b} := by
  classical
  obtain ⟨w,hw,ker⟩ := defect
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples A⁰ Finset.univ w
  choose d hd using fun i => hs i (Finset.mem_univ _)
  have scalar : algebraMap A K (s:A) ≠ 0 := by simpa using (IsFractionRing.injective A K).ne (nonZeroDivisors.ne_zero s.property)
  have e : algebraMap A K ∘ d = algebraMap A K (s:A) • w := funext fun i => by simpa [Algebra.smul_def] using hd i
  have dn : d ≠ 0 := by
    intro n
    have : algebraMap A K (s:A) • w=0 := by rw [←e,n]; ext; simp
    exact hw ((smul_eq_zero.mp this).resolve_left scalar)
  have kill (i) : l i (algebraMap A K ∘ d)=0 := by rw [e,map_smul,ker,smul_zero]
  have onLine (t : A) : c*(∏ i, l i (algebraMap A K ∘ (x+t • d)))=b := by
    have mapped : algebraMap A K ∘ (x+t • d) = (algebraMap A K ∘ x)+algebraMap A K t • (algebraMap A K ∘ d) := by
      funext i; simp [Pi.smul_apply,smul_eq_mul,Function.comp_def,Algebra.smul_def]
    simpa only [mapped,map_add,map_smul,kill,smul_zero,add_zero] using solution
  refine ⟨d,dn,kill,onLine,?_⟩
  obtain ⟨j,hj⟩ : ∃ j, d j ≠ 0 := by by_contra! n; exact dn (funext n)
  have inj : Function.Injective (fun t : A => x+t • d) := by
    intro t u h
    have hj' := congrFun (add_left_cancel h) j
    exact mul_right_cancel₀ hj hj'
  exact (Set.infinite_range_of_injective inj).mono (by rintro y ⟨t,rfl⟩; exact onLine t)

end NormForms
