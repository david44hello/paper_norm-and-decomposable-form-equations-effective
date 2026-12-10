/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # UNREFEREED companion: the announced effective Subspace Theorem

An independent mathematical restatement of Paper A v1.99, §2 and Appendix C.
No assertion of the announced proposition is introduced here. -/

@[expose] public section
noncomputable section
namespace NormFormsCompanion
open NumberField Module

variable {K : Type} [Field K] [NumberField K] {r : ℕ}

def localSize (w : K → ℝ) (z : Fin r → K) := ⨆ i, w (z i)

def projectiveLog (z : Fin r → K) : ℝ :=
  Real.log ((∏ w : InfinitePlace K, localSize w z ^ w.mult) *
    ∏ᶠ w : FinitePlace K, localSize w z) / finrank ℚ K

def threshold (r count degree precision : ℕ) : ℕ :=
  let scale := (degree+1)*(precision+1)
  let outer := (16*(r+count+1))^(3*r+70)
  2^(outer*(degree+1)^7*(precision+1)^6*(1+Nat.log 2 scale)^7)

structure LocalFrames (K : Type) [Field K] [NumberField K] (r count : ℕ) where
  row : Fin count → Fin r → K
  bad : Finset (FinitePlace K)
  arch : InfinitePlace K → Fin r → Fin count
  finite : FinitePlace K → Fin r → Fin count
  archIndependent : ∀ v, LinearIndependent K (fun i => row (arch v i))
  finiteIndependent : ∀ v ∈ bad, LinearIndependent K (fun i => row (finite v i))

variable {count : ℕ}

def LocalFrames.rowBound (D : LocalFrames K r count) :=
  ⨆ j, projectiveLog (Fin.cons 1 (D.row j))

def LocalFrames.primeCost (D : LocalFrames K r count) : ℝ :=
  ∑ w ∈ D.bad, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

def LocalFrames.defect (D : LocalFrames K r count) (z : Fin r → K) : ℝ :=
  let eval (j : Fin count) := ∑ k, D.row j k * z k
  (∏ w : InfinitePlace K, ∏ i, (w (eval (D.arch w i))/localSize w z)^w.mult) *
    ∏ w ∈ D.bad, ∏ i, w (eval (D.finite w i))/localSize w z

/-- UNREFEREED. Supply this proposition explicitly for conditional reasoning. -/
def AnnouncedEffectiveSubspace : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r count t : ℕ), 2 ≤ r →
    ∀ (D : LocalFrames K r count) (z : Fin r → K), z ≠ 0 →
      D.defect z ≤ Real.exp (-(r + 1/((t:ℝ)+1)) * finrank ℚ K * projectiveLog z) →
      (threshold r count (finrank ℚ K) t : ℝ) *
        (1+D.rowBound+Real.log |(NumberField.discr K : ℝ)|+D.primeCost) < projectiveLog z →
      ∃ y : Fin r → K, y ≠ 0 ∧ (∑ i, y i*z i)=0 ∧
        projectiveLog y ≤ (4:ℝ)^r*((r:ℝ)+1)^2*(1+D.rowBound)

/-- If the announced input is supplied, a point avoiding all the bounded
hyperplanes must obey the advertised height threshold. -/
theorem height_of_avoids_bounded_relations (input : AnnouncedEffectiveSubspace)
    (D : LocalFrames K r count) (t : ℕ) (hr : 2 ≤ r) {z : Fin r → K} (hz : z ≠ 0)
    (small : D.defect z ≤ Real.exp (-(r + 1/((t:ℝ)+1)) * finrank ℚ K * projectiveLog z))
    (avoid : ∀ y : Fin r → K, y ≠ 0 → projectiveLog y ≤ (4:ℝ)^r*((r:ℝ)+1)^2*(1+D.rowBound) →
      (∑ i, y i*z i) ≠ 0) :
    projectiveLog z ≤ (threshold r count (finrank ℚ K) t : ℝ) *
      (1+D.rowBound+Real.log |(NumberField.discr K : ℝ)|+D.primeCost) := by
  by_contra! big
  obtain ⟨y,hy,rel,bound⟩ := input K r count t hr D z hz small big
  exact avoid y hy bound rel

end NormFormsCompanion
