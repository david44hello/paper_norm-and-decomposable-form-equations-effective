/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import NormForms.Rows
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! # Descent of terminal decomposable forms to a product of field norms -/

@[expose] public section
noncomputable section
namespace NormForms
open IntermediateField Module
variable {K Ω J : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [IsAlgClosure K Ω] [Fintype J]

theorem normalized_galois_invariance {P : MvPolynomial J K} {s : Multiset (J → Ω)} {a : J → K}
    (normed : ∀ v ∈ s, ∑ j, v j*algebraMap K Ω (a j)=1)
    (split : MvPolynomial.map (algebraMap K Ω) P = splitProduct s) (σ : Ω ≃ₐ[K] Ω) :
    s.map (fun v => σ ∘ v)=s := by
  refine normalized_factorization_unique (a := algebraMap K Ω ∘ a) ?_ normed ?_
  · rintro _ hv
    obtain ⟨v,hs,rfl⟩ := Multiset.mem_map.mp hv
    have h := congrArg σ (normed v hs)
    simpa [Function.comp_def,σ.commutes] using h
  · change splitProduct (s.map (fun v => σ.toRingEquiv.toRingHom ∘ v))=_
    rw [← map_splitProduct σ.toRingEquiv.toRingHom,← split,MvPolynomial.map_map]
    have maps : σ.toRingEquiv.toRingHom.comp (algebraMap K Ω) = algebraMap K Ω := RingHom.ext (σ.commutes)
    rw [maps]

instance (K : Type*) [Field K] {E I : Type*} [Field E] [Algebra K E] [Fintype I]
    [Algebra.IsAlgebraic K E] (v : I → E) : FiniteDimensional K (coeffField K v) :=
  inferInstanceAs (FiniteDimensional K (IntermediateField.adjoin K (Set.range v)))

noncomputable instance (T : Finset (J → Ω)) : Fintype (OrbitIndex K T) := Fintype.ofFinite _

abbrev orbitField {T : Finset (J → Ω)} (i : OrbitIndex K T) := coeffField K (rep K i).val

def rowCoordinate {T : Finset (J → Ω)} (i : OrbitIndex K T) (z : J → K) : orbitField i :=
  ∑ j, z j • coeffIn K (rep K i).val j

def etaleMap (T : Finset (J → Ω)) : (J → K) →ₗ[K] (∀ i : OrbitIndex K T, orbitField i) where
  toFun z i := rowCoordinate i z
  map_add' x y := by funext i; change rowCoordinate i (x+y)=rowCoordinate i x+rowCoordinate i y; simp [rowCoordinate,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by funext i; change rowCoordinate i (c • x)=c • rowCoordinate i x; simp [rowCoordinate,smul_smul,Finset.smul_sum]

private theorem apply_coordinate {T : Finset (J → Ω)} (i : OrbitIndex K T)
    (τ : orbitField i →ₐ[K] Ω) (z : J → K) :
    τ (rowCoordinate i z) = ∑ j, rowEmbedding K (rep K i).val τ j * algebraMap K Ω (z j) := by
  unfold rowCoordinate rowEmbedding
  rw [map_sum]
  apply Finset.sum_congr rfl; intro j _
  simp [Algebra.smul_def,mul_comm]

/-- The Galois-orbit map is bijective in the terminal case; it becomes the
list of normalized linear factors after extending scalars. -/
theorem etale_bijective (T : Finset (J → Ω)) (stable : Stable K T)
    (linearly : LinearIndependent Ω (fun v : T => v.val)) (size : T.card = Fintype.card J) :
    Function.Bijective (etaleMap (K := K) T) := by
  classical
  have card (i : OrbitIndex K T) : Fintype.card (orbitField i →ₐ[K] Ω)=finrank K (orbitField i) := by
    rw [←Nat.card_eq_fintype_card,←Field.finSepDegree_eq_of_isAlgClosed,Field.finSepDegree_eq_finrank_of_isSeparable]
  have dim : finrank K (J → K) = finrank K (∀ i : OrbitIndex K T, orbitField i) := by
    rw [finrank_pi,finrank_pi_fintype]
    have h := Fintype.card_congr (Equiv.ofBijective _ (orbit_bijection stable))
    simpa only [Fintype.card_sigma,card,Fintype.card_coe,size] using h.symm
  have inj : Function.Injective (etaleMap (K := K) T) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have zeros (v : T) : ∑ j, v.val j*algebraMap K Ω (z j)=0 := by
      obtain ⟨⟨i,τ⟩,rfl⟩ := (orbit_bijection stable).2 v
      change (∑ j, rowEmbedding K (rep K i).val τ j * algebraMap K Ω (z j))=0
      rw [← apply_coordinate]
      change τ (etaleMap T z i)=0
      simp [hz]
    have top := linearly.span_eq_top_of_card_eq_finrank' (by simpa using size)
    let val : (J → Ω) →ₗ[Ω] Ω := ∑ j, (algebraMap K Ω (z j)) • LinearMap.proj j
    have sub : Submodule.span Ω (Set.range (fun v : T => v.val)) ≤ LinearMap.ker val := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v,rfl⟩
      simpa [val,LinearMap.mem_ker,smul_eq_mul,Algebra.smul_def,mul_comm] using zeros v
    rw [top] at sub
    funext j
    have h := sub (show (Pi.single j 1 : J → Ω) ∈ (⊤ : Submodule Ω (J → Ω)) from trivial)
    simpa [LinearMap.mem_ker,val,Pi.single_apply] using h
  exact (LinearEquiv.ofInjectiveOfFinrankEq (etaleMap (K := K) T) inj dim).bijective

/-- A base-field polynomial given by normalized independent factor lines
has a field-norm factorization with its exact multiplicities. -/
theorem terminal_norm_product [DecidableEq (J → Ω)] (P : MvPolynomial J K)
    (s : Multiset (J → Ω)) (a : J → K)
    (normed : ∀ v ∈ s, ∑ j, v j*algebraMap K Ω (a j)=1)
    (split : MvPolynomial.map (algebraMap K Ω) P = splitProduct s)
    (linearly : LinearIndependent Ω (fun v : s.toFinset => v.val))
    (size : s.toFinset.card = Fintype.card J) :
    ∃ Φ : (J → K) ≃ₗ[K] (∀ i : OrbitIndex K s.toFinset, orbitField i),
      (∀ z i, Φ z i = rowCoordinate i z) ∧ ∀ z, MvPolynomial.eval z P =
        ∏ i, Algebra.norm K (Φ z i) ^ s.count (rep K i).val := by
  classical
  let T := s.toFinset
  have perm := normalized_galois_invariance normed split
  have stable : Stable K T := by
    intro v hv σ
    apply Multiset.mem_toFinset.mpr
    rw [← perm σ]
    exact Multiset.mem_map.mpr ⟨v,Multiset.mem_toFinset.mp hv,rfl⟩
  let Φ := LinearEquiv.ofBijective (etaleMap (K := K) T) (etale_bijective T stable linearly size)
  refine ⟨Φ,fun _ _ => rfl,fun z => ?_⟩
  let val (v : J → Ω) := ∑ j, v j * algebraMap K Ω (z j)
  have ev : algebraMap K Ω (MvPolynomial.eval z P) = (s.map val).prod := by
    have eq := congrArg (MvPolynomial.eval (algebraMap K Ω ∘ z)) split
    have rhs (l : Multiset (J → Ω)) :
        MvPolynomial.eval (algebraMap K Ω ∘ z) (splitProduct l) = (l.map val).prod := by
      induction l using Multiset.induction_on with
      | empty => simp [splitProduct]
      | cons w l ih =>
        simpa [splitProduct,linearPolynomial,val,Function.comp_def] using
          congrArg (fun x => val w*x) ih
    rw [rhs] at eq
    rw [MvPolynomial.map_eval]; exact eq
  have cnt (i : OrbitIndex K T) (τ : orbitField i →ₐ[K] Ω) :
      s.count (rowEmbedding K (rep K i).val τ)=s.count (rep K i).val := by
    obtain ⟨σ,he⟩ := (rowEmbedding_range K _ _).mp (Set.mem_range_self τ)
    rw [←he]
    have h := Multiset.count_map_eq_count' (fun v : J → Ω => σ ∘ v) s
      (fun _ _ e => funext fun j => σ.injective (congrFun e j)) (rep K i).val
    rwa [perm σ] at h
  apply (algebraMap K Ω).injective
  rw [ev,Finset.prod_multiset_map_count,←Finset.prod_attach]
  let f (v : T) := val v.val ^ s.count v.val
  change (∏ v : T, f v) = _
  rw [← (Equiv.ofBijective _ (orbit_bijection stable)).prod_comp f,Fintype.prod_sigma]
  simp only [_root_.map_prod,_root_.map_pow]
  apply Finset.prod_congr rfl; intro i _
  rw [Algebra.norm_eq_prod_embeddings K Ω (Φ z i),←Finset.prod_pow]
  apply Finset.prod_congr rfl; intro τ _
  change val (rowEmbedding K (rep K i).val τ) ^ s.count (rowEmbedding K (rep K i).val τ) =
    (τ (rowCoordinate i z))^s.count (rep K i).val
  rw [cnt,apply_coordinate]

end NormForms
