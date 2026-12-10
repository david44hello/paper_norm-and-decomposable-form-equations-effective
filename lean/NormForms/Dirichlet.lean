/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import NormForms.Residues
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-! # Infinitude of an integral norm fiber from the signature of the number field -/

@[expose] public section
noncomputable section
namespace NormForms
open NumberField

private theorem units_finite_iff_rank_zero (K : Type*) [Field K] [NumberField K] :
    Finite (𝓞 K)ˣ ↔ NumberField.Units.rank K = 0 := by
  classical
  let D := NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → ℤ)
  let f : D → (𝓞 K)ˣ := fun p => p.1.val * ∏ i, NumberField.Units.fundSystem K i ^ (p.2 i)
  have bij : Function.Bijective f := by
    constructor
    · intro p q hpq
      exact (NumberField.Units.exist_unique_eq_mul_prod K (f p)).unique rfl hpq
    · intro x
      obtain ⟨p,hp,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K x
      exact ⟨p,hp.symm⟩
  constructor
  · intro h
    letI : Finite (𝓞 K)ˣ := h
    letI : Finite D := Finite.of_injective f bij.1
    by_contra hn
    let i : Fin (NumberField.Units.rank K) := ⟨0, Nat.pos_of_ne_zero hn⟩
    let g : ℤ → D := fun z => (1,fun _ => z)
    letI : Finite ℤ := Finite.of_injective g (fun _ _ h => congrFun (congrArg Prod.snd h) i)
    exact not_finite ℤ
  · intro h
    letI : IsEmpty (Fin (NumberField.Units.rank K)) := by rw [h]; infer_instance
    letI : Finite D := inferInstanceAs (Finite (_ × _))
    exact Finite.of_surjective f bij.2

/-- On any full integral lattice in the ring of integers, a nonempty fiber of
nonzero absolute norm is infinite exactly when there are at least two infinite
places. This applies to every nonzero conductor clearing the lattice. -/
theorem integral_norm_infinite_iff_signature (K : Type*) [Field K] [NumberField K]
    (M : Submodule ℤ (𝓞 K)) {b d : ℤ} (hb : b ≠ 0) (hd : d ≠ 0)
    (full : ∀ z : 𝓞 K, d • z ∈ M) (sol : ∃ x ∈ M, Algebra.norm ℤ x = b) :
    Set.Infinite {x : 𝓞 K | x ∈ M ∧ Algebra.norm ℤ x = b} ↔
      1 < Fintype.card (InfinitePlace K) := by
  classical
  rw [norm_fiber_infinite_iff (RingOfIntegers.basis K) M hb hd full sol]
  let I : Ideal (𝓞 K) := Ideal.span {(d : 𝓞 K)}
  have nz : I ≠ ⊥ := by simpa [I] using (Int.cast_ne_zero.mpr hd : (d : 𝓞 K) ≠ 0)
  letI : Finite ((𝓞 K) ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient nz
  let f : (𝓞 K)ˣ →* ℤˣ × ((𝓞 K) ⧸ I)ˣ :=
    (_root_.Units.map (Algebra.norm ℤ : (𝓞 K) →* ℤ)).prod
      (_root_.Units.map (Ideal.Quotient.mk I).toMonoidHom)
  have eq : f.ker = congruenceKernel ℤ (d : 𝓞 K) := by
    ext u
    change f u = 1 ↔ Algebra.norm ℤ (u : 𝓞 K) = 1 ∧ (d : 𝓞 K) ∣ (u : 𝓞 K) - 1
    rw [Prod.ext_iff]
    change _root_.Units.map (Algebra.norm ℤ) u = 1 ∧
      _root_.Units.map (Ideal.Quotient.mk I).toMonoidHom u = 1 ↔ _
    simp only [_root_.Units.ext_iff, _root_.Units.coe_map, _root_.Units.val_one]
    change _ ∧ Ideal.Quotient.mk I (u : 𝓞 K) = 1 ↔ _
    rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have finite : Finite (𝓞 K)ˣ ↔ Finite f.ker :=
    f.finite_iff_finite_ker_range.trans ⟨And.left, fun h => ⟨h,inferInstance⟩⟩
  change Infinite (congruenceKernel ℤ (d : 𝓞 K)) ↔ _
  rw [← eq, ← not_finite_iff_infinite, ← finite, units_finite_iff_rank_zero, NumberField.Units.rank]
  omega

end NormForms
