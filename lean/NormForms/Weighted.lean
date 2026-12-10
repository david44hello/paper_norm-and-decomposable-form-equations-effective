/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import NormForms.Congruence
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic

/-! # Weighted products of determinant norms on a full lattice -/

@[expose] public section
noncomputable section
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

/-- In a finite free algebra a multiplicative character gives congruence orbits
whenever every solution divides its scalar character value and acts regularly. -/
private theorem character_families (B : Basis ι A R) (M : Submodule A R)
    (W : R →* A) {b d : A} (hb : b ≠ 0) (hd : d ≠ 0) (full : ∀ z : R, d • z ∈ M)
    (clear : ∀ x : R, W x = b → x ∣ algebraMap A R b)
    (regular : ∀ x : R, W x = b → Function.Injective (fun y : R => x*y)) :
    ∃ reps : Finset R, reps.card ≤ Nat.card (A ⧸ Ideal.span {b*d}) ^ Fintype.card ι ∧
      (∀ x ∈ reps, x ∈ M ∧ W x=b) ∧
      (∀ y : R, (y ∈ M ∧ W y=b) ↔
        ∃ x ∈ reps, ∃ u : Rˣ, W (u:R)=1 ∧ algebraMap A R d ∣ (u:R)-1 ∧ y=x*(u:R)) := by
  classical
  let I := Ideal.span ({b*d}:Set A)
  have nz : I ≠ ⊥ := by simpa [I] using mul_ne_zero hb hd
  letI : Finite (A ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient nz
  letI : Fintype (A ⧸ I) := Fintype.ofFinite _
  let code (x : R) (i : ι) := Ideal.Quotient.mk I (B.repr x i)
  let Sol := {x : R // x ∈ M ∧ W x=b}
  let used : Finset (ι → A ⧸ I) := univ.filter fun c => ∃ x : Sol, code x.val=c
  have ex (c : used) : ∃ x : Sol, code x.val=c.val := (mem_filter.mp c.property).2
  let pick (c : used) := (ex c).choose
  let reps := used.attach.image (fun c => (pick c).val)
  have count : reps.card ≤ Nat.card (A ⧸ I)^Fintype.card ι := calc
    _ ≤ used.attach.card := card_image_le
    _ = used.card := card_attach
    _ ≤ Fintype.card (ι → A ⧸ I) := card_le_univ _
    _ = _ := by simp [Nat.card_eq_fintype_card]
  have valid (x : R) (hx : x ∈ reps) : x ∈ M ∧ W x=b := by
    obtain ⟨c,_,rfl⟩ := mem_image.mp hx
    exact (pick c).property
  refine ⟨reps,count,valid,fun y => ⟨?_,?_⟩⟩
  · intro hy
    let c : used := ⟨code y,mem_filter.mpr ⟨mem_univ _,⟨⟨y,hy⟩,rfl⟩⟩⟩
    let x := (pick c).val
    have same : code x=code y := (ex c).choose_spec
    have divs (i : ι) : b*d ∣ B.repr (y-x) i := by
      rw [map_sub,Finsupp.sub_apply]
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrFun same.symm i))
    choose k hk using divs
    let z := B.equivFun.symm k
    have he : y-x=(b*d) • z := by
      apply B.equivFun.injective
      rw [map_smul,B.equivFun.apply_symm_apply]
      exact funext hk
    obtain ⟨s,hs⟩ := clear x (pick c).property.2
    obtain ⟨t,ht⟩ := clear y hy.2
    let D := algebraMap A R d
    have hz : y-x=algebraMap A R b*D*z := by simpa [D,Algebra.smul_def] using he
    let u := 1+D*(s*z)
    let v := 1-D*(t*z)
    have yu : y=x*u := by dsimp [u]; linear_combination hz+D*z*hs
    have xv : x=y*v := by dsimp [v]; linear_combination -hz-D*z*ht
    have uv : u*v=1 := regular x (pick c).property.2 (by
      change x*(u*v)=x*1; rw [←mul_assoc,←yu,←xv,mul_one])
    let U : Rˣ := ⟨u,v,uv,mul_comm u v ▸ uv⟩
    have n := congrArg W yu
    rw [map_mul,hy.2,show W x=b from (pick c).property.2] at n
    have nu : W u=1 := mul_left_cancel₀ hb (by simpa using n.symm)
    refine ⟨x,mem_image.mpr ⟨c,mem_attach ..,rfl⟩,U,nu,⟨s*z,?_⟩,yu⟩
    change 1+D*(s*z)-1=_
    ring
  · rintro ⟨x,hx,u,hn,⟨s,hs⟩,rfl⟩
    have e : x*(u:R)=x+d • (x*s) := by rw [Algebra.smul_def]; linear_combination x*hs
    exact ⟨e ▸ M.add_mem (valid x hx).1 (full _),by rw [map_mul,(valid x hx).2,hn,mul_one]⟩


section Product
variable {J : Type*} [Fintype J] {E : J → Type*} [∀ j, CommRing (E j)]
  [∀ j, Algebra A (E j)] {κ : J → Type*} [∀ j, Fintype (κ j)]

/-- For a product of arbitrary finite free arithmetic algebras with positive
weights, the exact norm fiber on a full lattice is a finite union of orbits
under the weighted norm-one units congruent to one. -/
theorem weighted_norm_families (B : ∀ j, Basis (κ j) A (E j)) (m : J → ℕ)
    (pos : ∀ j, 0 < m j) (M : Submodule A (∀ j, E j)) {b d : A} (hb : b ≠ 0) (hd : d ≠ 0)
    (full : ∀ z : (∀ j, E j), d • z ∈ M) :
    ∃ reps : Finset (∀ j, E j), reps.card ≤ Nat.card (A ⧸ Ideal.span {b*d}) ^ Fintype.card (Σ j, κ j) ∧
      (∀ x ∈ reps, x ∈ M ∧ weightedNorm A E m x=b) ∧
      (∀ y : (∀ j, E j), (y ∈ M ∧ weightedNorm A E m y=b) ↔
        ∃ x ∈ reps, ∃ u : (∀ j, E j)ˣ, weightedNorm A E m (u : ∀ j, E j)=1 ∧
          algebraMap A (∀ j, E j) d ∣ (u : ∀ j, E j)-1 ∧ y=x*(u : ∀ j, E j)) := by
  classical
  have divides (x : ∀ j, E j) (j : J) : Algebra.norm A (x j) ∣ weightedNorm A E m x :=
    dvd_trans (dvd_pow_self _ (pos j).ne') (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  apply character_families (Pi.basis B) M _ hb hd full
  · intro x hx
    have each (j : J) : x j ∣ algebraMap A (E j) b :=
      (divides_norm (B j) (x j)).trans (map_dvd (algebraMap A (E j)) (hx ▸ divides x j))
    choose q hq using each
    exact ⟨q,funext hq⟩
  · intro x hx y z e
    funext j
    have hn : Algebra.norm A (x j) ≠ 0 := by
      intro zero
      have h := divides x j
      rw [zero,hx,zero_dvd_iff] at h
      exact hb h
    exact regular_of_norm_ne_zero (B j) hn (congrFun e j)

end Product
end NormForms
