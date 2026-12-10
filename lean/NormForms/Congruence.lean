/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Tactic

/-! # Congruence orbits of fixed nonzero norm in a finite free algebra -/

@[expose] public section
noncomputable section
namespace NormForms
open Matrix Module
variable {A R : Type*} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
variable {ι : Type*} [Fintype ι]

/-- Clearing the inverse by the determinant, valid for finite free orders
including products, where nonzero elements need not be regular. -/
theorem divides_norm (B : Basis ι A R) (x : R) :
    x ∣ algebraMap A R (Algebra.norm A x) := by
  classical
  let M := Algebra.leftMulMatrix B x
  let y := B.equivFun.symm (M.cramer (B.equivFun 1))
  refine ⟨y,B.equivFun.injective ?_⟩
  have h := M.mulVec_cramer (B.equivFun 1)
  have e : B.equivFun y = M.cramer (B.equivFun 1) := B.equivFun.apply_symm_apply _
  rw [←e] at h
  change M *ᵥ B.repr y = M.det • B.equivFun 1 at h
  rw [Algebra.leftMulMatrix_mulVec_repr] at h
  rw [Algebra.norm_eq_matrix_det B,Algebra.algebraMap_eq_smul_one,map_smul]
  exact h.symm

theorem regular_of_norm_ne_zero (B : Basis ι A R) {x : R} (h : Algebra.norm A x ≠ 0) :
    Function.Injective (fun a : R => x*a) := by
  classical
  have det : (Algebra.leftMulMatrix B x).det ≠ 0 := (Algebra.norm_eq_matrix_det B x) ▸ h
  intro y z e
  change x*y=x*z at e
  apply B.equivFun.injective
  apply Matrix.mulVec_injective_of_det_ne_zero det
  change Algebra.leftMulMatrix B x *ᵥ B.repr y = Algebra.leftMulMatrix B x *ᵥ B.repr z
  rw [Algebra.leftMulMatrix_mulVec_repr,Algebra.leftMulMatrix_mulVec_repr,e]

/-- The principal congruence subgroup within the exact norm-one units. -/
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

/-- Solutions of a common nonzero norm which agree modulo b d differ by
a norm-one unit congruent to 1 modulo d. -/
theorem associates_of_norm_congruence (B : Basis ι A R) {x y d : R} {b : A}
    (hb : b≠0) (hx : Algebra.norm A x=b) (hy : Algebra.norm A y=b)
    (hxy : algebraMap A R b*d ∣ y-x) :
    ∃ u ∈ congruenceKernel A d, y=x*(u:R) := by
  obtain ⟨s,hs⟩ := (show x ∣ algebraMap A R b from hx ▸ divides_norm B x)
  obtain ⟨t,ht⟩ := (show y ∣ algebraMap A R b from hy ▸ divides_norm B y)
  obtain ⟨z,hz⟩ := hxy
  let u := 1+d*(s*z)
  let v := 1-d*(t*z)
  have yu : y=x*u := by dsimp [u]; linear_combination hz+d*z*hs
  have xv : x=y*v := by dsimp [v]; linear_combination -hz-d*z*ht
  have uv : u*v=1 := regular_of_norm_ne_zero B (hx ▸ hb) (by
    change x*(u*v)=x*1; rw [←mul_assoc,←yu,←xv,mul_one])
  let U : Rˣ := ⟨u,v,uv,mul_comm u v ▸ uv⟩
  have n := congrArg (Algebra.norm A) yu
  rw [map_mul,hx,hy] at n
  have nu : Algebra.norm A u=1 := mul_left_cancel₀ hb (by simpa using n.symm)
  refine ⟨U,⟨nu,s*z,?_⟩,yu⟩
  change 1+d*(s*z)-1 = _
  ring

end NormForms
