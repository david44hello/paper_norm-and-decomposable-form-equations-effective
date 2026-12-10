/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import NormForms.Etale
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic

/-! # Terminal factorization of a base-field polynomial from its raw splitting -/

@[expose] public section
noncomputable section
namespace NormForms
open Set Module
variable {K Ω J : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] [IsAlgClosure K Ω] [Fintype J] [DecidableEq (J → Ω)]

def lineEquiv (s : Multiset (J → Ω)) : Setoid s.toFinset where
  r v w := ∃ u : Ωˣ, v.val = (u:Ω) • w.val
  iseqv := ⟨fun v => ⟨1,by simp⟩,by
    rintro v w ⟨u,e⟩; exact ⟨u⁻¹,by rw [e]; simp [smul_smul]⟩,by
    rintro v w t ⟨u,e⟩ ⟨c,f⟩; exact ⟨u*c,by rw [e,f]; simp [smul_smul]⟩⟩

def atPoint (a : J → K) (v : J → Ω) : Ω := ∑ j, v j*algebraMap K Ω (a j)
def normalRow (a : J → K) (v : J → Ω) : J → Ω := (atPoint a v)⁻¹ • v

private theorem eval_split (a : J → K) (s : Multiset (J → Ω)) :
    MvPolynomial.eval (algebraMap K Ω ∘ a) (splitProduct s) = (s.map (atPoint a)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [splitProduct]
  | cons v s ih =>
    simpa [splitProduct,linearPolynomial,atPoint,Function.comp_def] using congrArg (fun x => atPoint a v*x) ih

private theorem normalized_split (a : J → K) (s : Multiset (J → Ω)) :
    splitProduct (s.map (normalRow a)) =
      MvPolynomial.C ((s.map (atPoint a)).prod)⁻¹ * splitProduct s := by
  induction s using Multiset.induction_on with
  | empty => simp [splitProduct]
  | cons v s ih =>
    have one (w : J → Ω) : linearPolynomial (normalRow a w) =
        MvPolynomial.C (atPoint a w)⁻¹ * linearPolynomial w := by
      simp [linearPolynomial,normalRow,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_assoc]
    simp only [splitProduct,Multiset.map_cons,Multiset.prod_cons] at ih ⊢
    rw [one,ih,mul_inv_rev,map_mul]; ring

private theorem classes_eq (a : J → K) (s : Multiset (J → Ω)) (good : ∀ v∈s, atPoint a v≠0) :
    Nat.card (Quotient (lineEquiv s)) = (s.map (normalRow a)).toFinset.card := by
  classical
  let T := (s.map (normalRow a)).toFinset
  let f (x : s.toFinset) : T := ⟨normalRow a x.val,Multiset.mem_toFinset.mpr
    (Multiset.mem_map.mpr ⟨_,Multiset.mem_toFinset.mp x.property,rfl⟩)⟩
  have iff (x y : s.toFinset) : (lineEquiv s).r x y ↔ f x=f y := by
    have hx := good x.val (Multiset.mem_toFinset.mp x.property)
    have hy := good y.val (Multiset.mem_toFinset.mp y.property)
    constructor
    · rintro ⟨u,e⟩
      apply Subtype.ext
      change normalRow a x.val=normalRow a y.val
      rw [e]
      have linear : atPoint a ((u:Ω) • y.val) = u * atPoint a y.val := by
        simp [atPoint,Finset.mul_sum,mul_assoc]
      rw [normalRow,linear,smul_smul,mul_inv_rev]
      simp [normalRow,mul_assoc]
    · intro he
      have h := congrArg Subtype.val he
      refine ⟨Units.mk0 (atPoint a x.val / atPoint a y.val) (div_ne_zero hx hy),?_⟩
      funext j
      have z := congrFun h j
      change (atPoint a x.val)⁻¹*x.val j = (atPoint a y.val)⁻¹*y.val j at z
      change x.val j = (atPoint a x.val/atPoint a y.val)*y.val j
      field_simp [hx,hy] at z ⊢
      linear_combination z
  let g := Quotient.lift f (fun x y h => (iff x y).mp h)
  have inj : Function.Injective g := by rintro ⟨x⟩ ⟨y⟩ e; exact Quotient.sound ((iff x y).mpr e)
  have surj : Function.Surjective g := by
    rintro ⟨w,hw⟩
    obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hw)
    exact ⟨Quotient.mk _ ⟨v,Multiset.mem_toFinset.mpr hv⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective g ⟨inj,surj⟩)).trans (by rw [Nat.card_eq_fintype_card,Fintype.card_coe])

private theorem multiplicity_degree (s : Multiset (J → Ω))
    (perm : ∀ σ : Ω ≃ₐ[K] Ω, s.map (fun v => σ ∘ v)=s) :
    (∑ i : OrbitIndex K s.toFinset, s.count (rep K i).val * finrank K (orbitField i)) = s.card := by
  classical
  let T := s.toFinset
  have stable : Stable K T := by
    intro v hv σ
    apply Multiset.mem_toFinset.mpr; rw [←perm σ]
    exact Multiset.mem_map.mpr ⟨v,Multiset.mem_toFinset.mp hv,rfl⟩
  let e := Equiv.ofBijective _ (orbit_bijection stable)
  have cnt (i : OrbitIndex K T) (τ : orbitField i →ₐ[K] Ω) :
      s.count (e ⟨i,τ⟩).val = s.count (rep K i).val := by
    change s.count (rowEmbedding K (rep K i).val τ) = _
    obtain ⟨σ,he⟩ := (rowEmbedding_range K _ _).mp (Set.mem_range_self τ)
    rw [←he,←Multiset.count_map_eq_count' (fun v : J → Ω => σ ∘ v) s
      (fun _ _ h => funext fun j => σ.injective (congrFun h j)) (rep K i).val,perm σ]
  have dim (i : OrbitIndex K T) : Fintype.card (orbitField i →ₐ[K] Ω)=finrank K (orbitField i) := by
    rw [←Nat.card_eq_fintype_card,←Field.finSepDegree_eq_of_isAlgClosed,Field.finSepDegree_eq_finrank_of_isSeparable]
  have total : (∑ v : T, s.count v.val) = s.card := by
    exact (Finset.sum_attach s.toFinset s.count).trans (Multiset.toFinset_sum_count_eq s)
  rw [←total]
  rw [←e.sum_comp (fun v : T => s.count v.val),Fintype.sum_sigma]
  simp only [cnt,Finset.sum_const,Finset.card_univ,dim,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] <;> congr 2 <;> first | rfl | subsingleton

/-- Unconditional algebraic part of the terminal étale lemma. Only the
original splitting, full rank, and number of projective lines are inputs.
The common normalizing point, coefficient fields and coordinate isomorphism
are obtained in the proof. -/
theorem decomposable_terminal_descent (P : MvPolynomial J K) (hp : P≠0)
    (c : Ω) (s : Multiset (J → Ω))
    (split : MvPolynomial.map (algebraMap K Ω) P = MvPolynomial.C c * splitProduct s)
    (rank : Submodule.span Ω {v | v ∈ s}=⊤)
    (terminal : Nat.card (Quotient (lineEquiv s)) = Fintype.card J) :
    ∃ a : J → K, MvPolynomial.eval a P ≠ 0 ∧
      let m := s.map (normalRow a)
      ∃ Φ : (J → K) ≃ₗ[K] (∀ i : OrbitIndex K m.toFinset, orbitField i),
        (∀ z i, Φ z i = rowCoordinate i z) ∧
        (∑ i : OrbitIndex K m.toFinset, m.count (rep K i).val * finrank K (orbitField i)) = s.card ∧
        ∀ z : J → K, MvPolynomial.eval z P = MvPolynomial.eval a P *
          ∏ i, Algebra.norm K (Φ z i) ^ m.count (rep K i).val := by
  classical
  obtain ⟨a,ha⟩ : ∃ a : J → K, MvPolynomial.eval a P ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun z => by simp [h])
  let b := MvPolynomial.eval a P
  have val := congrArg (MvPolynomial.eval (algebraMap K Ω ∘ a)) split
  have vb : algebraMap K Ω b = c*(s.map (atPoint a)).prod := by
    rw [MvPolynomial.map_eval]; simpa only [map_mul,MvPolynomial.eval_C,eval_split] using val
  have nz := (map_ne_zero (algebraMap K Ω)).mpr ha
  have nprod : (s.map (atPoint a)).prod ≠ 0 := right_ne_zero_of_mul (vb ▸ nz)
  have good (v) (hv : v∈s) : atPoint a v ≠ 0 := by
    intro e; apply nprod
    exact Multiset.prod_eq_zero (e ▸ Multiset.mem_map.mpr ⟨v,hv,rfl⟩)
  let m := s.map (normalRow a)
  have size : m.toFinset.card=Fintype.card J := (classes_eq a s good).symm.trans terminal
  have normed (v) (hv : v∈m) : ∑ j, v j*algebraMap K Ω (a j)=1 := by
    obtain ⟨v,hs,rfl⟩ := Multiset.mem_map.mp hv
    change (∑ j, ((atPoint a v)⁻¹*v j)*_)=1
    simp_rw [mul_assoc]; rw [←Finset.mul_sum]
    exact inv_mul_cancel₀ (good v hs)
  have sp : MvPolynomial.map (algebraMap K Ω) (MvPolynomial.C b⁻¹*P) = splitProduct m := by
    rw [map_mul,MvPolynomial.map_C,split,←mul_assoc,←map_mul,map_inv₀,vb]
    have hc := left_ne_zero_of_mul (vb ▸ nz)
    simp [m,normalized_split,mul_inv_rev,mul_assoc,hc]
  have top : Submodule.span Ω (Set.range (fun v : m.toFinset => v.val))=⊤ := by
    apply top_unique; rw [←rank]; apply Submodule.span_le.mpr
    intro v hv
    have mem : normalRow a v ∈ Set.range (fun w : m.toFinset => w.val) :=
      ⟨⟨_,Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨v,hv,rfl⟩)⟩,rfl⟩
    simpa [normalRow,smul_smul,good v hv] using
      (Submodule.span Ω _).smul_mem (atPoint a v) (Submodule.subset_span mem)
  have li : LinearIndependent Ω (fun v : m.toFinset => v.val) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank top.ge (by rw [Fintype.card_coe,Module.finrank_pi]; exact size)
  obtain ⟨Φ,coord,prod⟩ := terminal_norm_product _ m a normed sp li size
  refine ⟨a,ha,Φ,coord,?_,fun z => ?_⟩
  · exact (multiplicity_degree m (normalized_galois_invariance normed sp)).trans (by simp [m])
  have h := prod z
  rw [map_mul,MvPolynomial.eval_C] at h
  rw [← h,←mul_assoc,mul_inv_cancel₀ ha,one_mul]

end NormForms
