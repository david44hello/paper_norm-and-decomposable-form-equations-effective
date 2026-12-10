/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import NormForms.Congruence
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic

/-! # Finite unit families over arithmetic base rings -/

@[expose] public section
noncomputable section
namespace NormForms
open Module Finset Set
variable {A R ι : Type*} [CommRing A] [IsDomain A] [Ring.HasFiniteQuotients A]
    [CommRing R] [Algebra A R] [Fintype ι]

/-- A finite parametrization of the actual nonzero determinant norm fiber on
a full lattice of a finite free algebra, with an explicit residue-class bound.
Applies to orders over the integers and to a free algebra over number integers. -/
theorem arithmetic_norm_families (B : Basis ι A R) (M : Submodule A R)
    {b d : A} (hb : b ≠ 0) (hd : d ≠ 0) (full : ∀ z : R, d • z ∈ M) :
    ∃ reps : Finset R, reps.card ≤ Nat.card (A ⧸ Ideal.span {b*d}) ^ Fintype.card ι ∧
      (∀ x ∈ reps, x ∈ M ∧ Algebra.norm A x=b) ∧
      (∀ y : R, (y ∈ M ∧ Algebra.norm A y=b) ↔
        ∃ x ∈ reps, ∃ u ∈ congruenceKernel A (algebraMap A R d), y=x*(u:R)) := by
  classical
  let I := Ideal.span ({b*d}:Set A)
  have nz : I ≠ ⊥ := by simpa [I] using mul_ne_zero hb hd
  letI : Finite (A ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient nz
  letI : Fintype (A ⧸ I) := Fintype.ofFinite _
  let code (x : R) (i : ι) := Ideal.Quotient.mk I (B.repr x i)
  let Sol := {x : R // x ∈ M ∧ Algebra.norm A x=b}
  let used : Finset (ι → A ⧸ I) := univ.filter fun c => ∃ x : Sol, code x.val=c
  have ex (c : used) : ∃ x : Sol, code x.val=c.val := (mem_filter.mp c.property).2
  let pick (c : used) := (ex c).choose
  let reps := used.attach.image (fun c => (pick c).val)
  have count : reps.card ≤ Nat.card (A ⧸ I)^Fintype.card ι := calc
    _ ≤ used.attach.card := card_image_le
    _ = used.card := card_attach
    _ ≤ Fintype.card (ι → A ⧸ I) := card_le_univ _
    _ = _ := by simp [Nat.card_eq_fintype_card]
  have valid (x : R) (hx : x ∈ reps) : x ∈ M ∧ Algebra.norm A x=b := by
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
    obtain ⟨u,hu,e⟩ := associates_of_norm_congruence B hb (pick c).property.2 hy.2
      (show algebraMap A R b * algebraMap A R d ∣ y-x from ⟨z,by simpa [Algebra.smul_def] using he⟩)
    exact ⟨x,mem_image.mpr ⟨c,mem_attach ..,rfl⟩,u,hu,e⟩
  · rintro ⟨x,hx,u,⟨hn,s,hs⟩,rfl⟩
    have e : x*(u:R)=x+d • (x*s) := by rw [Algebra.smul_def]; linear_combination x*hs
    exact ⟨e ▸ M.add_mem (valid x hx).1 (full _),by rw [map_mul,(valid x hx).2,hn,mul_one]⟩

/-- With one solution in hand, infinitude is equivalent to infinitude of the
single specified principal norm-one unit group. -/
theorem norm_fiber_infinite_iff (B : Basis ι A R) (M : Submodule A R)
    {b d : A} (hb : b≠0) (hd : d≠0) (full : ∀ z : R, d • z ∈ M)
    (existsSol : ∃ x ∈ M, Algebra.norm A x=b) :
    Set.Infinite {x : R | x ∈ M ∧ Algebra.norm A x=b} ↔
      Infinite (congruenceKernel A (algebraMap A R d)) := by
  classical
  let H := congruenceKernel A (algebraMap A R d)
  obtain ⟨S,_,valid,iff⟩ := arithmetic_norm_families B M hb hd full
  constructor
  · intro inf
    by_contra! h
    haveI : Finite H := h
    let f (p : S × H) : R := p.1.val*(p.2.val:R)
    apply inf
    apply (Set.finite_range f).subset
    intro x hx
    obtain ⟨s,hs,u,hu,e⟩ := (iff x).mp hx
    exact ⟨(⟨s,hs⟩,⟨u,hu⟩),e.symm⟩
  · intro h
    letI : Infinite H := h
    obtain ⟨x,hx,hn⟩ := existsSol
    obtain ⟨s,hs,_,_,_⟩ := (iff x).mp ⟨hx,hn⟩
    let f (u : H) := s*(u.val:R)
    have inj : Function.Injective f := fun _ _ e => Subtype.ext (Units.ext
      (regular_of_norm_ne_zero B ((valid s hs).2 ▸ hb) e))
    exact (Set.infinite_range_of_injective inj).mono (by
      rintro _ ⟨u,rfl⟩
      exact (iff _).mpr ⟨s,hs,u.val,u.property,rfl⟩)

end NormForms
