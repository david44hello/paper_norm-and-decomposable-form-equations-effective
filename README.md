# Unconditional Algebraic & Arithmetic Core of Norm Form and Decomposable Form Equations — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.99 (December 10, 2026)  
**Paper:** *Norm Form and Decomposable Form Equations Are Effectively Solvable* (28 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.25027347 (v1.99: https://doi.org/10.5281/zenodo.25027348)  
**Hexagon:** https://hexagonmath.org/2612.01090

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of the unconditional algebraic
and arithmetic core of Paper A (`v1.99`), built across `16` unconditional modules under
`lean/NormForms/` plus root `lean/NormForms.lean` and `lean/RegistrySolution.lean`, together with
an isolated `UNREFEREED` companion (`lean/Companion.lean` + `lean/Companion/EffectiveInput.lean`,
`20` zero-sorry proof modules total across `22` `.lean` files):

- **Twelve standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 249
  lines, pure Mathlib, zero external hypotheses, `"definition_names": []`, 12 deliberate
  statement-side `sorry` placeholders):**
  1. **`NormForms.terminal_etale_structure`** (**Lemma 5.1(1) algebraic core**): turns a terminal
     splitting decomposable form over a characteristic-zero field into a base-field scalar times a
     weighted product of field norms via a `K`-linear isomorphism onto a product of intermediate
     fields, matching both dimension and factor-count sums.
  2. **`NormForms.terminal_norm_form`** (**Lemma 6.1 complete + tower norm**): identifies the
     projective embedding-class count on a nonzero subspace `V ⊆ L` with `[ratioField V μ : K]`,
     characterizes terminality as `V = μ H`, and proves the tower norm formula.
  3. **`NormForms.arithmetic_norm_families`** &
  4. **`NormForms.norm_fiber_infinite_iff`** (**Lemma 5.3(1)–(3) congruence-orbit core**): proves
     finite congruence-unit orbit decomposition with explicit residue-cardinality bound
     `|A / (b * d)| ^ rank` and characterizes infinitude by the norm-one congruence-unit subgroup.
  5. **`NormForms.terminal_multiplication_table`** (**Lemma 6.1 basis test**): characterizes
     terminality by pairwise multiplication closure of a basis of `normalizedSpace V μ`.
  6. **`NormForms.vanishing_unit_ratios`** (**Corollary 3.5 algebraic partition**): partitions a
     vanishing sum of nonzero unit terms disjointly into minimal vanishing blocks yielding
     nondegenerate unit equations of sum `1`.
  7. **`NormForms.rank_defect_infinite`** (**Lemma 7.2 integral kernel translation**): produces a
     nonzero integral direction from a fraction-field kernel vector, yielding an infinite integral
     line of solutions through any solution.
  8. **`NormForms.integral_norm_families`** (**Lemma 5.3 over `ℤ`**): explicit `|b * d| ^ rank`
     orbit representative bound over the integers.
  9. **`NormForms.localization_residue_surjective`** &
  10. **`NormForms.localization_hasFiniteQuotients`** (**`S`-integer localization bridge**):
      proves surjectivity of `A → S⁻¹ A / I` and preservation of finite quotients under
      localization.
  11. **`NormForms.weighted_norm_families`** (**Lemma 5.3 weighted product of algebras**):
      finite congruence-unit orbit decomposition for weighted norms on products of finite free
      algebras.
  12. **`NormForms.integral_norm_infinite_iff_signature`** (**Definition 5.2 & Lemma 5.3 over
      `ℤ`**): characterizes infinitude of integral norm fibers in `𝓞 K` by `1 < |InfinitePlace K|`
      via Dirichlet's unit theorem.

- **Isolated `UNREFEREED` companion (`lean/Companion.lean` + `lean/Companion/EffectiveInput.lean`;
  NEVER imported by `NormForms.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`):**
  - Restates the **UNREFEREED** statements-only announced effective Subspace Theorem (Paper A §2
    and Appendix C; December 7, 2026 release) as an explicit named `Prop` hypothesis
    `NormFormsCompanion.AnnouncedEffectiveSubspace` (zero Lean axioms) and proves
    `NormFormsCompanion.height_of_avoids_bounded_relations` conditionally.

All `20` proof modules (`NormForms.lean`, `16` `NormForms/*`, `RegistrySolution.lean`,
`Companion.lean`, `Companion/EffectiveInput.lean`) build with **zero `sorry`, zero custom Lean
axioms, and zero `native_decide`**, depending strictly on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). `lean/RegistryChallenge.lean` is statement-side Comparator
scaffolding containing twelve deliberate `sorry` placeholders.

**Not formalized in Lean:** Global effective height bounds, descent-tree height recursion,
explicit fundamental-domain / unit-generator / Smith-normal-form bounds, splitting-field bounds,
and the global decision algorithm (**Theorems 1.1, 1.2, 3.2, 5.4**, **Proposition 2.2**,
**Lemma 2.3**, **Lemmas 4.2–4.4**, height/conductor parts of **Lemmas 5.1 & 5.3**, **Lemma 7.1 /
Appendix B**, Dedekind-domain HNF pseudo-basis of **Lemma 7.2**, and **Lemmas A.1–A.3**) are NOT
formalized in Lean.

## What is in this repository

- `lean/` — Lean 4.35.0 library (`NormForms/`), isolated conditional companion (`Companion/`),
  standalone Palomar challenge and solution (`RegistryChallenge.lean`, `RegistrySolution.lean`),
  `comparator.json`, `formalization.yaml`, `PrintAxioms.lean`, claim maps (`CLAIM_MAP.tsv`,
  `PROOF_STEPS.tsv`), audit files (`AUDIT.md`, `AUDIT_NOTES.md`), proof guide (`WHAT_TO_READ.md`),
  and verification scripts (`scripts/`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
