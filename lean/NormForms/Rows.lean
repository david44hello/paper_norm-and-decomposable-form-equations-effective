/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import NormForms.Factorization
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic

/-! # Coefficient fields and Galois orbits of normalized factors -/

@[expose] public section
noncomputable section
namespace NormForms
open Set IntermediateField Module
variable (K : Type*) {Ω J : Type*} [Field K] [Field Ω] [Algebra K Ω] [Fintype J]

def coeffField (v : J → Ω) := IntermediateField.adjoin K (Set.range v)

def coeffIn (v : J → Ω) (j : J) : coeffField K v :=
  ⟨v j,IntermediateField.subset_adjoin _ _ (mem_range_self j)⟩

def rowEmbedding (v : J → Ω) (τ : coeffField K v →ₐ[K] Ω) : J → Ω := fun j => τ (coeffIn K v j)

theorem rowEmbedding_injective (v : J → Ω) : Function.Injective (rowEmbedding K v) := by
  intro σ τ h
  apply IntermediateField.adjoin_algHom_ext
  rintro _ ⟨j,rfl⟩
  exact congrFun h j

variable [IsAlgClosed Ω] [IsAlgClosure K Ω]

theorem rowEmbedding_range (v : J → Ω) (w : J → Ω) :
    w ∈ range (rowEmbedding K v) ↔ ∃ σ : Ω ≃ₐ[K] Ω, σ ∘ v = w := by
  constructor
  · rintro ⟨τ,rfl⟩
    obtain ⟨σ,hs⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := Ω) τ
    let e := AlgEquiv.ofBijective σ (σ.normal_bijective K Ω Ω)
    exact ⟨e,funext fun i => DFunLike.congr_fun hs (coeffIn K v i)⟩
  · rintro ⟨σ,rfl⟩
    exact ⟨σ.toAlgHom.domRestrict (coeffField K v),rfl⟩

def rowOrbits (T : Finset (J → Ω)) : Setoid T where
  r a b := ∃ σ : Ω ≃ₐ[K] Ω, σ ∘ a.val = b.val
  iseqv := ⟨fun _ => ⟨AlgEquiv.refl,rfl⟩,by
    rintro a b ⟨σ,h⟩
    exact ⟨σ.symm,funext fun j => σ.symm_apply_eq.mpr (congrFun h j).symm⟩,by
    rintro a b c ⟨σ,hs⟩ ⟨τ,ht⟩
    exact ⟨σ.trans τ,by funext j; exact (congrArg τ (congrFun hs j)).trans (congrFun ht j)⟩⟩

def OrbitIndex (T : Finset (J → Ω)) := Quotient (rowOrbits K T)

instance (T : Finset (J → Ω)) : Finite (OrbitIndex K T) := Quotient.finite _

def rep {T : Finset (J → Ω)} (i : OrbitIndex K T) : T := Quotient.out i

def Stable (T : Finset (J → Ω)) := ∀ v ∈ T, ∀ σ : Ω ≃ₐ[K] Ω, (σ ∘ v) ∈ T

variable {K} {T : Finset (J → Ω)}

def orbitMap (h : Stable K T) :
    (i : OrbitIndex K T) × (coeffField K (rep K i).val →ₐ[K] Ω) → T :=
  fun ⟨i,τ⟩ => ⟨rowEmbedding K (rep K i).val τ,by
    obtain ⟨σ,e⟩ := (rowEmbedding_range K _ _).mp (mem_range_self τ)
    exact e ▸ h _ (rep K i).property σ⟩

theorem orbitMap_class (h : Stable K T) (i : OrbitIndex K T) (τ : coeffField K (rep K i).val →ₐ[K] Ω) :
    Quotient.mk (rowOrbits K T) (orbitMap h ⟨i,τ⟩) = i := by
  apply Eq.trans _ (Quotient.out_eq i)
  apply Quotient.sound
  apply (rowOrbits K T).symm
  exact (rowEmbedding_range K _ _).mp (mem_range_self τ)

theorem orbit_bijection (h : Stable K T) : Function.Bijective (orbitMap h) := by
  constructor
  · rintro ⟨i,σ⟩ ⟨j,τ⟩ e
    obtain rfl : i=j := (orbitMap_class h i σ).symm.trans
      ((congrArg (Quotient.mk (rowOrbits K T)) e).trans (orbitMap_class h j τ))
    exact congrArg (Sigma.mk i) (rowEmbedding_injective K _ (congrArg Subtype.val e))
  · intro x
    let i : OrbitIndex K T := Quotient.mk _ x
    have eq : Quotient.mk (rowOrbits K T) (rep K i)=Quotient.mk _ x := Quotient.out_eq i
    obtain ⟨τ,he⟩ := (rowEmbedding_range K _ _).mpr (Quotient.exact eq)
    exact ⟨⟨i,τ⟩,Subtype.ext he⟩

end NormForms
