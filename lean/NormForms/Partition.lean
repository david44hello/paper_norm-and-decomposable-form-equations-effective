/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

@[expose] public section
namespace NormForms
open Finset
theorem minimal_zero_partition {ι K : Type*} [DecidableEq ι] [Field K]
    (s : Finset ι) (f : ι → K) (nz : ∀ i ∈ s, f i ≠ 0) (vanish : ∑ i ∈ s, f i = 0) :
    ∃ blocks : Finset (Finset ι), blocks.biUnion id = s ∧
      (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
      ∀ A ∈ blocks, 2 ≤ A.card ∧ (∑ i ∈ A, f i) = 0 ∧
        ∀ B ⊂ A, B.Nonempty → (∑ i ∈ B, f i) ≠ 0 := by
  suffices ∀ n (s : Finset ι), s.card = n → (∀ i ∈ s, f i ≠ 0) → ∑ i ∈ s, f i = 0 →
      ∃ blocks : Finset (Finset ι), blocks.biUnion id = s ∧
        (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        ∀ A ∈ blocks, 2 ≤ A.card ∧ (∑ i ∈ A, f i) = 0 ∧
          ∀ B ⊂ A, B.Nonempty → (∑ i ∈ B, f i) ≠ 0 by
    exact this s.card s rfl nz vanish
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih s hcard nz vanish
  by_cases hs : s = ∅
  · exact ⟨∅, by simp [hs], by simp, by simp⟩
  by_cases hsplit : ∃ t ⊂ s, t.Nonempty ∧ ∑ i ∈ t, f i = 0
  · obtain ⟨t, hts, ht_ne, ht_sum⟩ := hsplit
    have hts_sub : t ⊆ s := (Finset.ssubset_iff_subset_ne.mp hts).1
    let u : Finset ι := s \ t
    have hdisj_tu : Disjoint t u := by
      rw [Finset.disjoint_left]
      intro x hxt hxu
      exact (mem_sdiff.mp hxu).2 hxt
    have hunion_tu : t ∪ u = s := by
      ext x
      simp only [u, mem_union, mem_sdiff]
      exact ⟨fun h => h.elim (fun hx => hts_sub hx) (fun hx => hx.1),
        fun hx => by by_cases hxt : x ∈ t <;> [exact Or.inl hxt; exact Or.inr ⟨hx, hxt⟩]⟩
    have hu_sum : ∑ i ∈ u, f i = 0 := by
      have h := vanish
      rw [← hunion_tu, sum_union hdisj_tu, ht_sum, zero_add] at h
      exact h
    have ht_card : t.card < n := by
      rw [← hcard]
      exact Finset.card_lt_card hts
    have hcard_add : t.card + u.card = s.card := by
      rw [← Finset.card_union_of_disjoint hdisj_tu, hunion_tu]
    have ht_pos : 0 < t.card := ht_ne.card_pos
    have hu_card : u.card < n := by omega
    obtain ⟨bt, hbt_union, hbt_disj, hbt_min⟩ :=
      ih t.card ht_card t rfl (fun i hi => nz i (hts_sub hi)) ht_sum
    obtain ⟨bu, hbu_union, hbu_disj, hbu_min⟩ :=
      ih u.card hu_card u rfl (fun i hi => nz i (mem_sdiff.mp hi).1) hu_sum
    have hsub_t : ∀ A ∈ bt, A ⊆ t := by
      intro A hA x hx
      rw [← hbt_union]
      exact mem_biUnion.mpr ⟨A, hA, hx⟩
    have hsub_u : ∀ B ∈ bu, B ⊆ u := by
      intro B hB x hx
      rw [← hbu_union]
      exact mem_biUnion.mpr ⟨B, hB, hx⟩
    refine ⟨bt ∪ bu, ?_, ?_, ?_⟩
    · rw [← hunion_tu, ← hbt_union, ← hbu_union]
      ext x
      simp only [mem_biUnion, mem_union, id_eq]
      constructor
      · rintro ⟨A, hA | hA, hx⟩
        · exact Or.inl ⟨A, hA, hx⟩
        · exact Or.inr ⟨A, hA, hx⟩
      · rintro (⟨A, hA, hx⟩ | ⟨A, hA, hx⟩)
        · exact ⟨A, Or.inl hA, hx⟩
        · exact ⟨A, Or.inr hA, hx⟩
    · intro A hA B hB hAB
      rcases mem_union.mp hA with hA | hA <;> rcases mem_union.mp hB with hB | hB
      · exact hbt_disj A hA B hB hAB
      · rw [Finset.disjoint_left]
        intro x hxA hxB
        exact Finset.disjoint_left.mp hdisj_tu (hsub_t A hA hxA) (hsub_u B hB hxB)
      · rw [Finset.disjoint_left]
        intro x hxA hxB
        exact Finset.disjoint_left.mp hdisj_tu (hsub_t B hB hxB) (hsub_u A hA hxA)
      · exact hbu_disj A hA B hB hAB
    · intro A hA
      rcases mem_union.mp hA with hA | hA
      · exact hbt_min A hA
      · exact hbu_min A hA
  · refine ⟨{s}, by simp, by simp, ?_⟩
    intro A hA
    rw [mem_singleton.mp hA]
    refine ⟨?_, vanish, ?_⟩
    · by_contra hlt
      have hne0 : s.card ≠ 0 := by
        simpa [Finset.card_eq_zero] using hs
      have h1 : s.card = 1 := by omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      have hfa : f a ≠ 0 := nz a (mem_singleton_self a)
      rw [sum_singleton] at vanish
      exact hfa vanish
    · intro B hB hBne hBsum
      exact hsplit ⟨B, hB, hBne, hBsum⟩

end NormForms
