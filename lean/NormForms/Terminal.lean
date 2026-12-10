/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-! # Terminal spaces of norm forms and their canonical ratio fields -/

@[expose] public section
noncomputable section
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

private theorem mem_normalized {V : Submodule K L} {μ x : L} (hn : μ ≠ 0) :
    x ∈ normalizedSpace V μ ↔ μ*x ∈ V := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa [LinearMap.mulLeft_apply,←mul_assoc,hn] using hy
  · intro hx
    refine ⟨μ*x,hx,?_⟩
    simp [LinearMap.mulLeft_apply,←mul_assoc,hn]

private theorem normalized_dimension (V : Submodule K L) {μ : L} (hμ : μ ≠ 0) :
    finrank K (normalizedSpace V μ) = finrank K V := by
  apply LinearEquiv.finrank_eq (V.equivMapOfInjective (LinearMap.mulLeft K μ⁻¹)
    (fun _ _ h => mul_left_cancel₀ (inv_ne_zero hμ) h)) |>.symm

theorem proportional_iff_restriction {V : Submodule K L} {μ : L} (hm : μ ∈ V) (hn : μ ≠ 0)
    (σ τ : L →ₐ[K] Ω) :
    (proportional Ω V).r σ τ ↔ σ.domRestrict (ratioField V μ) = τ.domRestrict (ratioField V μ) := by
  have nz (f : L →ₐ[K] Ω) : f μ ≠ 0 := (map_ne_zero f).mpr hn
  constructor
  · rintro ⟨c,h⟩
    apply IntermediateField.adjoin_algHom_ext
    rintro _ ⟨x,hx,rfl⟩
    change σ (μ⁻¹*x)=τ (μ⁻¹*x)
    rw [map_mul,map_mul,map_inv₀,map_inv₀,h μ hm,h x hx]
    field_simp [nz τ,c.ne_zero]
  · intro h
    refine ⟨Units.mk0 (σ μ/τ μ) (div_ne_zero (nz σ) (nz τ)),fun x hx => ?_⟩
    have mem : μ⁻¹*x ∈ ratioField V μ := IntermediateField.subset_adjoin _ _
      (show μ⁻¹*x ∈ normalizedSpace V μ from ⟨x,hx,rfl⟩)
    have he := DFunLike.congr_fun h (⟨_,mem⟩ : ratioField V μ)
    change σ (μ⁻¹*x) = τ (μ⁻¹*x) at he
    simp only [map_mul,map_inv₀] at he
    change σ x = (σ μ/τ μ)*τ x
    field_simp [nz σ,nz τ] at he ⊢
    linear_combination he

variable [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsAlgClosed Ω]

theorem factor_count_eq_field_degree (V : Submodule K L) {μ : L} (hm : μ ∈ V) (hn : μ ≠ 0) :
    factorCount Ω V = finrank K (ratioField V μ) := by
  let H := ratioField V μ
  let f : Quotient (proportional Ω V) → (H →ₐ[K] Ω) :=
    Quotient.lift (fun σ => σ.domRestrict H) (fun σ τ h => (proportional_iff_restriction hm hn σ τ).mp h)
  have inj : Function.Injective f := by
    rintro ⟨σ⟩ ⟨τ⟩ h
    exact Quotient.sound ((proportional_iff_restriction hm hn σ τ).mpr h)
  have surj : Function.Surjective f := by
    intro φ
    obtain ⟨σ,hσ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := L) φ
    exact ⟨Quotient.mk _ σ,hσ⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).trans
    ((Field.finSepDegree_eq_of_isAlgClosed K H Ω).symm.trans (Field.finSepDegree_eq_finrank_of_isSeparable K H))

private theorem eq_normalized_field_iff (V : Submodule K L) {μ : L} (hn : μ ≠ 0) :
    normalizedSpace V μ = (ratioField V μ).toSubalgebra.toSubmodule ↔
      finrank K (ratioField V μ) = finrank K V := by
  have sub : normalizedSpace V μ ≤ (ratioField V μ).toSubalgebra.toSubmodule :=
    fun _ h => IntermediateField.subset_adjoin _ _ h
  constructor
  · intro e
    exact (congrArg (fun W : Submodule K L => finrank K W) e).symm.trans (normalized_dimension V hn)
  · intro dim
    exact Submodule.eq_of_le_of_finrank_eq sub ((normalized_dimension V hn).trans dim.symm)

/-- The full-module criterion and the norm equation on each terminal space,
over any finite separable extension. The base point may be chosen arbitrarily. -/
theorem terminal_norm_form (V : Submodule K L) {μ : L} (hm : μ ∈ V) (hn : μ ≠ 0) :
    factorCount Ω V = finrank K (ratioField V μ) ∧
    finrank K V ≤ factorCount Ω V ∧
    (factorCount Ω V = finrank K V ↔ ∃ H : IntermediateField K L, ∀ x : L, μ*x ∈ V ↔ x ∈ H) ∧
    (factorCount Ω V = finrank K V → ∀ x : L, μ*x ∈ V ↔ x ∈ ratioField V μ) ∧
    ∀ x : ratioField V μ, Algebra.norm K (μ*(x:L)) =
      Algebra.norm K μ * (Algebra.norm K x)^finrank (ratioField V μ) L := by
  have count := factor_count_eq_field_degree (Ω := Ω) V hm hn
  have iff := eq_normalized_field_iff V hn
  have sub : normalizedSpace V μ ≤ (ratioField V μ).toSubalgebra.toSubmodule :=
    fun _ h => IntermediateField.subset_adjoin _ _ h
  have full (d : factorCount Ω V = finrank K V) (x : L) : μ*x∈V ↔ x∈ratioField V μ := by
    rw [← mem_normalized hn,iff.mpr (count.symm.trans d)]
    rfl
  refine ⟨count,?_,⟨fun h => ⟨_,full h⟩,?_⟩,full,?_⟩
  · rw [count,←normalized_dimension V hn]
    exact Submodule.finrank_mono sub
  · rintro ⟨H,h⟩
    have e : normalizedSpace V μ = H.toSubalgebra.toSubmodule :=
      Submodule.ext fun x => (mem_normalized hn).trans (h x)
    have f : ratioField V μ=H := by
      apply le_antisymm
      · apply IntermediateField.adjoin_le_iff.mpr
        exact fun x hx => (show x ∈ H.toSubalgebra.toSubmodule from e ▸ hx)
      · intro x hx
        exact IntermediateField.subset_adjoin _ _ (show x ∈ normalizedSpace V μ from e ▸ hx)
    exact count.trans (iff.mp (f ▸ e))
  · intro x
    rw [map_mul]
    congr 1
    change Algebra.norm K (algebraMap (ratioField V μ) L x) = _
    rw [← Algebra.norm_norm (S := ratioField V μ),Algebra.norm_algebraMap,map_pow]

end NormForms
