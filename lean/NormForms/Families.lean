/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import NormForms.Congruence
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Finite residue parametrization of integral terminal norm fibers -/

@[expose] public section
noncomputable section
namespace NormForms
open Module Finset
variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- The denominator clearing lattice M may be any additive submodule
containing dR. Norms and congruences here are actual integer arithmetic. -/
theorem integral_norm_families (B : Basis ι ℤ R) (M : Submodule ℤ R)
    {b d : ℤ} (hb : b ≠ 0) (hd : d ≠ 0) (sandwich : ∀ z : R, d • z ∈ M) :
    ∃ reps : Finset R, reps.card ≤ (b*d).natAbs ^ Fintype.card ι ∧
      (∀ x ∈ reps, x ∈ M ∧ Algebra.norm ℤ x=b) ∧
      (∀ y : R, (y ∈ M ∧ Algebra.norm ℤ y=b) ↔
        ∃ x ∈ reps, ∃ u ∈ congruenceKernel ℤ (d:R), y=x*(u:R)) := by
  classical
  let q := (b*d).natAbs
  have qp : q ≠ 0 := Int.natAbs_ne_zero.mpr (mul_ne_zero hb hd)
  letI : NeZero q := ⟨qp⟩
  let code (x : R) : ι → ZMod q := fun i => (B.repr x i : ℤ)
  let Sol := {x : R // x ∈ M ∧ Algebra.norm ℤ x=b}
  let used : Finset (ι → ZMod q) := univ.filter fun c => ∃ x : Sol, code x.val=c
  have ex (c : used) : ∃ x : Sol, code x.val=c.val := (mem_filter.mp c.property).2
  let pick (c : used) := (ex c).choose
  let reps := used.attach.image (fun c => (pick c).val)
  have count : reps.card ≤ q^Fintype.card ι := calc
    _ ≤ used.attach.card := card_image_le
    _ = used.card := card_attach
    _ ≤ Fintype.card (ι → ZMod q) := card_le_univ _
    _ = _ := by simp [ZMod.card]
  have valid (x : R) (hx : x ∈ reps) : x ∈ M ∧ Algebra.norm ℤ x=b := by
    obtain ⟨c,_,rfl⟩ := mem_image.mp hx
    exact (pick c).property
  refine ⟨reps,count,valid,fun y => ⟨?_,?_⟩⟩
  · intro hy
    let c : used := ⟨code y,mem_filter.mpr ⟨mem_univ _,⟨⟨y,hy⟩,rfl⟩⟩⟩
    let x := (pick c).val
    have same : code x=code y := (ex c).choose_spec
    have divides (i : ι) : b*d ∣ B.repr (y-x) i := by
      have h := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp (congrFun same i)
      rw [map_sub,Finsupp.sub_apply]
      exact dvd_trans (by dsimp [q]; exact Int.dvd_natAbs.mpr dvd_rfl) h
    choose k hk using divides
    let z := B.equivFun.symm k
    have he : y-x=(b*d) • z := by
      apply B.equivFun.injective
      rw [map_smul,B.equivFun.apply_symm_apply]
      exact funext hk
    obtain ⟨u,hu,eq⟩ := associates_of_norm_congruence B hb (pick c).property.2 hy.2
      (show algebraMap ℤ R b*(d:R) ∣ y-x from ⟨z,by simpa [Algebra.smul_def] using he⟩)
    exact ⟨x,mem_image.mpr ⟨c,mem_attach ..,rfl⟩,u,hu,eq⟩
  · rintro ⟨x,hx,u,⟨hn,s,hs⟩,rfl⟩
    have e : x*(u:R)=x+d • (x*s) := by rw [Algebra.smul_def]; push_cast; linear_combination x*hs
    exact ⟨e ▸ M.add_mem (valid x hx).1 (sandwich _),by rw [map_mul,(valid x hx).2,hn,mul_one]⟩

end NormForms
