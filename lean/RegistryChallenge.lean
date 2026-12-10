/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic

/-! # Standalone Palomar challenge statements for NormForms (12 unconditional targets) -/

@[expose] public section
noncomputable section

namespace NormForms
open MvPolynomial Finset
variable {J F : Type*} [Fintype J] [Field F]

def linearPolynomial (v : J → F) : MvPolynomial J F := ∑ i, C (v i)*X i
def splitProduct (s : Multiset (J → F)) := (s.map linearPolynomial).prod

end NormForms

namespace NormForms
open Module
variable {K Ω J : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] [IsAlgClosure K Ω] [Fintype J] [DecidableEq (J → Ω)]

def lineEquiv (s : Multiset (J → Ω)) : Setoid s.toFinset where
  r v w := ∃ u : Ωˣ, v.val = (u:Ω) • w.val
  iseqv := ⟨fun v => ⟨1,by simp⟩,by
    rintro v w ⟨u,e⟩; exact ⟨u⁻¹,by rw [e]; simp [smul_smul]⟩,by
    rintro v w t ⟨u,e⟩ ⟨c,f⟩; exact ⟨u*c,by rw [e,f]; simp [smul_smul]⟩⟩

end NormForms

namespace NormForms
open Module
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
  sorry

end NormForms

namespace NormForms
open IntermediateField Module
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable (Ω : Type*) [Field Ω] [Algebra K Ω]

/-- The actual projective classes of conjugate linear factors on V. -/
def proportional (V : Submodule K L) : Setoid (L →ₐ[K] Ω) where
  r σ τ := ∃ c : Ωˣ, ∀ x ∈ V, σ x = c * τ x
  iseqv := ⟨fun _ => ⟨1,by simp⟩,by
    rintro σ τ ⟨c,h⟩; exact ⟨c⁻¹,fun x hx => by rw [h x hx]; simp⟩,by
    rintro σ τ γ ⟨c,h⟩ ⟨b,hb⟩; exact ⟨c*b,fun x hx => by rw [h x hx,hb x hx]; simp [mul_assoc]⟩⟩

def factorCount (V : Submodule K L) := Nat.card (Quotient (proportional Ω V))

variable {Ω}
def normalizedSpace (V : Submodule K L) (μ : L) : Submodule K L :=
  V.map (LinearMap.mulLeft K μ⁻¹)

def ratioField (V : Submodule K L) (μ : L) : IntermediateField K L :=
  IntermediateField.adjoin K (normalizedSpace V μ : Set L)
variable [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsAlgClosed Ω]
theorem terminal_norm_form (V : Submodule K L) {μ : L} (hm : μ ∈ V) (hn : μ ≠ 0) :
    factorCount Ω V = finrank K (ratioField V μ) ∧
    finrank K V ≤ factorCount Ω V ∧
    (factorCount Ω V = finrank K V ↔ ∃ H : IntermediateField K L, ∀ x : L, μ*x ∈ V ↔ x ∈ H) ∧
    (factorCount Ω V = finrank K V → ∀ x : L, μ*x ∈ V ↔ x ∈ ratioField V μ) ∧
    ∀ x : ratioField V μ, Algebra.norm K (μ*(x:L)) =
      Algebra.norm K μ * (Algebra.norm K x)^finrank (ratioField V μ) L := by
  sorry

end NormForms

namespace NormForms
variable {A R : Type*} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
variable {ι : Type*} [Fintype ι]
def congruenceKernel (A : Type*) [CommRing A] [Algebra A R] (d : R) : Subgroup Rˣ where
  carrier := {u | Algebra.norm A (u:R)=1 ∧ d ∣ (u:R)-1}
  one_mem' := by simp
  mul_mem' := by
    rintro u v ⟨hu,t,ht⟩ ⟨hv,s,hs⟩
    refine ⟨by simp [hu,hv],s + t*(v:R),?_⟩
    simp only [Units.val_mul]
    linear_combination ht*(v:R)+hs
  inv_mem' := by
    rintro u ⟨hu,t,ht⟩
    have uv : (↑u⁻¹:R)*(u:R)=1 := by simp
    have hn := congrArg (Algebra.norm A) uv
    simp only [map_mul,hu,mul_one,map_one] at hn
    refine ⟨hn,-t*(↑u⁻¹:R),?_⟩
    linear_combination -(↑u⁻¹:R)*ht+uv

end NormForms

namespace NormForms
open Module Finset Set
variable {A R ι : Type*} [CommRing A] [IsDomain A] [Ring.HasFiniteQuotients A]
    [CommRing R] [Algebra A R] [Fintype ι]
theorem arithmetic_norm_families (B : Basis ι A R) (M : Submodule A R)
    {b d : A} (hb : b ≠ 0) (hd : d ≠ 0) (full : ∀ z : R, d • z ∈ M) :
    ∃ reps : Finset R, reps.card ≤ Nat.card (A ⧸ Ideal.span {b*d}) ^ Fintype.card ι ∧
      (∀ x ∈ reps, x ∈ M ∧ Algebra.norm A x=b) ∧
      (∀ y : R, (y ∈ M ∧ Algebra.norm A y=b) ↔
        ∃ x ∈ reps, ∃ u ∈ congruenceKernel A (algebraMap A R d), y=x*(u:R)) := by
  sorry
theorem norm_fiber_infinite_iff (B : Basis ι A R) (M : Submodule A R)
    {b d : A} (hb : b≠0) (hd : d≠0) (full : ∀ z : R, d • z ∈ M)
    (existsSol : ∃ x ∈ M, Algebra.norm A x=b) :
    Set.Infinite {x : R | x ∈ M ∧ Algebra.norm A x=b} ↔
      Infinite (congruenceKernel A (algebraMap A R d)) := by
  sorry

end NormForms

namespace NormForms
open Module Finset Set
variable {A R ι : Type*} [CommRing A] [IsDomain A] [Ring.HasFiniteQuotients A]
    [CommRing R] [Algebra A R] [Fintype ι]

/-- The weighted norm character, with each component repeated its given number of times. -/
def weightedNorm {J : Type*} [Fintype J] (A : Type*) [CommRing A]
    (R : J → Type*) [∀ j, CommRing (R j)] [∀ j, Algebra A (R j)] (m : J → ℕ) :
    (∀ j, R j) →* A where
  toFun x := ∏ j, Algebra.norm A (x j) ^ m j
  map_one' := by simp
  map_mul' x y := by simp [Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]
end NormForms

namespace NormForms
open IntermediateField Module
variable {K L Ω : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

theorem terminal_multiplication_table {V : Submodule K L} {μ : L} (hm : μ ∈ V) (hn : μ≠0)
    {ι : Type*} [Fintype ι] (B : Basis ι K (normalizedSpace V μ)) :
    factorCount Ω V = finrank K V ↔
      ∀ i j, (B i:L)*(B j:L) ∈ normalizedSpace V μ := by
  sorry
end NormForms

namespace NormForms
open Finset
theorem vanishing_unit_ratios {ι F : Type*} [DecidableEq ι] [Field F]
    (s : Finset ι) (a u : ι → Fˣ) (zero : ∑ i ∈ s, (a i:F)*(u i:F)=0) :
    ∃ blocks : Finset (Finset ι), blocks.biUnion id=s ∧
      (∀ B∈blocks, ∀ C∈blocks, B≠C → Disjoint B C) ∧
      ∀ B∈blocks, 2 ≤ B.card ∧ ∀ j∈B,
        (∑ i ∈ B.erase j, (-((a i:F)/a j))*((u i:F)/u j))=1 ∧
        ∀ C ⊆ B.erase j, C.Nonempty → (∑ i ∈ C, (-((a i:F)/a j))*((u i:F)/u j))≠0 := by
  sorry
end NormForms

namespace NormForms
open Set
open scoped nonZeroDivisors
variable {A K E J I : Type*} [CommRing A] [IsDomain A] [Infinite A]
  [Field K] [Algebra A K] [IsFractionRing A K] [Field E] [Algebra K E] [Fintype J] [Fintype I]

theorem rank_defect_infinite (l : I → (J → K) →ₗ[K] E) (c b : E) (x : J → A)
    (solution : c*(∏ i, l i (algebraMap A K ∘ x))=b)
    (defect : ∃ w : J → K, w≠0 ∧ ∀ i, l i w=0) :
    ∃ d : J → A, d≠0 ∧ (∀ i, l i (algebraMap A K ∘ d)=0) ∧
      (∀ t : A, c*(∏ i, l i (algebraMap A K ∘ (x+t • d)))=b) ∧
      Set.Infinite {y : J → A | c*(∏ i, l i (algebraMap A K ∘ y))=b} := by
  sorry
end NormForms

namespace NormForms
open Module Finset
variable {R ι : Type*} [CommRing R] [Fintype ι]

theorem integral_norm_families (B : Basis ι ℤ R) (M : Submodule ℤ R)
    {b d : ℤ} (hb : b ≠ 0) (hd : d ≠ 0) (sandwich : ∀ z : R, d • z ∈ M) :
    ∃ reps : Finset R, reps.card ≤ (b*d).natAbs ^ Fintype.card ι ∧
      (∀ x ∈ reps, x ∈ M ∧ Algebra.norm ℤ x=b) ∧
      (∀ y : R, (y ∈ M ∧ Algebra.norm ℤ y=b) ↔
        ∃ x ∈ reps, ∃ u ∈ congruenceKernel ℤ (d:R), y=x*(u:R)) := by
  sorry
end NormForms

namespace NormForms
open Set
variable {A B : Type*} [CommRing A] [IsDomain A] [Ring.HasFiniteQuotients A]
  [CommRing B] [Algebra A B] (S : Submonoid A) [IsLocalization S B]

include S
theorem localization_residue_surjective (I : Ideal B) (nz : I ≠ ⊥) :
    Function.Surjective ((Ideal.Quotient.mk I).comp (algebraMap A B)) := by
  sorry
end NormForms

namespace NormForms
open Set
variable {A B : Type*} [CommRing A] [IsDomain A] [Ring.HasFiniteQuotients A]
  [CommRing B] [Algebra A B] (S : Submonoid A) [IsLocalization S B]

include S
theorem localization_hasFiniteQuotients : Ring.HasFiniteQuotients B := by
  sorry
end NormForms

namespace NormForms
open Module Finset Set
variable {A R ι : Type*} [CommRing A] [IsDomain A] [Ring.HasFiniteQuotients A]
    [CommRing R] [Algebra A R] [Fintype ι]

variable {J : Type*} [Fintype J] {E : J → Type*} [∀ j, CommRing (E j)]
  [∀ j, Algebra A (E j)] {κ : J → Type*} [∀ j, Fintype (κ j)]

theorem weighted_norm_families (B : ∀ j, Basis (κ j) A (E j)) (m : J → ℕ)
    (pos : ∀ j, 0 < m j) (M : Submodule A (∀ j, E j)) {b d : A} (hb : b ≠ 0) (hd : d ≠ 0)
    (full : ∀ z : (∀ j, E j), d • z ∈ M) :
    ∃ reps : Finset (∀ j, E j), reps.card ≤ Nat.card (A ⧸ Ideal.span {b*d}) ^ Fintype.card (Σ j, κ j) ∧
      (∀ x ∈ reps, x ∈ M ∧ weightedNorm A E m x=b) ∧
      (∀ y : (∀ j, E j), (y ∈ M ∧ weightedNorm A E m y=b) ↔
        ∃ x ∈ reps, ∃ u : (∀ j, E j)ˣ, weightedNorm A E m (u : ∀ j, E j)=1 ∧
          algebraMap A (∀ j, E j) d ∣ (u : ∀ j, E j)-1 ∧ y=x*(u : ∀ j, E j)) := by
  sorry
end NormForms

namespace NormForms
open NumberField
theorem integral_norm_infinite_iff_signature (K : Type*) [Field K] [NumberField K]
    (M : Submodule ℤ (𝓞 K)) {b d : ℤ} (hb : b ≠ 0) (hd : d ≠ 0)
    (full : ∀ z : 𝓞 K, d • z ∈ M) (sol : ∃ x ∈ M, Algebra.norm ℤ x = b) :
    Set.Infinite {x : 𝓞 K | x ∈ M ∧ Algebra.norm ℤ x = b} ↔
      1 < Fintype.card (InfinitePlace K) := by
  sorry
end NormForms
