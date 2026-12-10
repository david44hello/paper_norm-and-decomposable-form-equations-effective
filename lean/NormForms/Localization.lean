/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import NormForms.Residues
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-! # Finite residue rings survive arbitrary localization of a domain -/

@[expose] public section
noncomputable section
namespace NormForms
open Set
variable {A B : Type*} [CommRing A] [IsDomain A] [Ring.HasFiniteQuotients A]
  [CommRing B] [Algebra A B] (S : Submonoid A) [IsLocalization S B]

include S
/-- Every residue modulo a nonzero ideal of the localization has a representative
in the original domain. Inverting a denominator already represented by a unit
of the target does not enlarge the finite image ring. -/
theorem localization_residue_surjective (I : Ideal B) (nz : I ≠ ⊥) :
    Function.Surjective ((Ideal.Quotient.mk I).comp (algebraMap A B)) := by
  classical
  let f := (Ideal.Quotient.mk I).comp (algebraMap A B)
  have nonzero : RingHom.ker f ≠ ⊥ := by
    obtain ⟨z,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    obtain ⟨a,s,e⟩ := IsLocalization.exists_mk'_eq S z
    have mul := IsLocalization.mk'_spec B a s
    rw [e] at mul
    have unit := IsLocalization.map_units B s
    have ha : a ≠ 0 := by
      intro h; rw [h,map_zero] at mul
      exact hn (unit.mul_left_inj.mp (by simpa using mul))
    intro he
    have mem : a ∈ RingHom.ker f := Ideal.Quotient.eq_zero_iff_mem.mpr (mul ▸ I.mul_mem_right _ hz)
    rw [he] at mem
    exact ha mem
  letI : Finite (A ⧸ RingHom.ker f) := Ring.HasFiniteQuotients.finiteQuotient nonzero
  letI : Finite f.range := Finite.of_equiv _ f.quotientKerEquivRange.toEquiv
  intro w
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨a,s,e⟩ := IsLocalization.exists_mk'_eq S z
  have mul := congrArg (Ideal.Quotient.mk I) (IsLocalization.mk'_spec B a s)
  rw [e,map_mul] at mul
  have unit : IsUnit (f s.val) := (IsLocalization.map_units B s).map (Ideal.Quotient.mk I)
  let b : f.range := ⟨f s.val,⟨s.val,rfl⟩⟩
  have inj : Function.Injective (fun x : f.range => x*b) := fun x y h =>
    Subtype.ext (unit.mul_left_inj.mp (congrArg Subtype.val h))
  obtain ⟨v,hv⟩ := (Finite.surjective_of_injective inj) (⟨f a,⟨a,rfl⟩⟩ : f.range)
  obtain ⟨u,hu⟩ := v.property
  refine ⟨u,?_⟩
  apply unit.mul_left_inj.mp
  change f u * f s.val = _ * f s.val
  rw [hu]
  exact (congrArg Subtype.val hv).trans mul.symm

theorem localization_hasFiniteQuotients : Ring.HasFiniteQuotients B := by
  constructor
  intro I nz
  let J := I.comap (algebraMap A B)
  let f : A ⧸ J →+* B ⧸ I := Ideal.quotientMap I (algebraMap A B) le_rfl
  have ne : J ≠ ⊥ := by
    obtain ⟨z,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    obtain ⟨a,s,e⟩ := IsLocalization.exists_mk'_eq S z
    have mul := IsLocalization.mk'_spec B a s
    rw [e] at mul
    intro h
    have mem : a ∈ J := by
      change algebraMap A B a ∈ I
      rw [← mul]
      exact I.mul_mem_right _ hz
    rw [h] at mem
    have eq : a=0 := mem
    rw [eq,map_zero] at mul
    exact hn ((IsLocalization.map_units B s).mul_left_inj.mp (by simpa using mul))
  letI : Finite (A ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient ne
  apply Finite.of_surjective f
  intro t
  obtain ⟨a,ha⟩ := localization_residue_surjective S I nz t
  exact ⟨Ideal.Quotient.mk J a,ha⟩

end NormForms
