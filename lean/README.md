# Lean 4 Formalization (`NormForms` & Isolated `Companion`)

Lean 4.35.0 (`Mathlib v4.35.0`) formalization for *"Norm Form and Decomposable Form Equations Are
Effectively Solvable"* (Dave Goel, v1.99, 28 pp.; Zenodo Concept DOI `10.5281/zenodo.25027347`,
v1.99 DOI `10.5281/zenodo.25027348`, Hexagon `2612.01090`).

## Scope

- **Twelve standalone unconditional Palomar Comparator targets** (`RegistryChallenge.lean` /
  `RegistrySolution.lean` / `comparator.json`, 249-line pure Mathlib challenge, zero external
  hypotheses, `"definition_names": []`):
  1. `NormForms.terminal_etale_structure` — **Lemma 5.1(1)** algebraic étale-algebra
     product-of-norms isomorphism on terminal decomposable forms.
  2. `NormForms.terminal_norm_form` — **Lemma 6.1** full-module terminality characterization and
     tower norm formula.
  3. `NormForms.arithmetic_norm_families` — **Lemma 5.3(1)–(2)** finite congruence-unit orbit
     decomposition with explicit residue-ring cardinality bound.
  4. `NormForms.norm_fiber_infinite_iff` — **Lemma 5.3(1)–(3)** infinitude equivalence with the
     norm-one congruence-unit subgroup.
  5. `NormForms.terminal_multiplication_table` — effective basis multiplication-closure test for
     **Lemma 6.1**.
  6. `NormForms.vanishing_unit_ratios` — **Corollary 3.5** disjoint minimal-subsum partition into
     nondegenerate unit equations of sum `1`.
  7. `NormForms.rank_defect_infinite` — **Lemma 7.2** integral kernel direction yielding an
     infinite line of integral solutions.
  8. `NormForms.integral_norm_families` — **Lemma 5.3(1)–(2)** over `ℤ` with explicit
     `|b * d| ^ rank` bound.
  9. `NormForms.localization_residue_surjective` &
  10. `NormForms.localization_hasFiniteQuotients` — finite-quotient preservation under
      localization (bridging `𝒪_K` to `𝒪_{K,S}`).
  11. `NormForms.weighted_norm_families` — **Lemma 5.3(1)–(3)** weighted product of finite free
      algebras.
  12. `NormForms.integral_norm_infinite_iff_signature` — **Definition 5.2 & Lemma 5.3(1)**
      Dirichlet unit-theorem signature criterion `1 < |InfinitePlace K|` over `ℤ`.
- **Isolated `UNREFEREED` companion** (`Companion.lean` + `Companion/EffectiveInput.lean`, NEVER
  imported by `NormForms.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`): restates
  the announced effective Subspace Theorem as an explicit named `Prop` hypothesis
  `NormFormsCompanion.AnnouncedEffectiveSubspace` (zero Lean axioms) and proves
  `NormFormsCompanion.height_of_avoids_bounded_relations` conditionally.
- **Not formalized in Lean:** Global effective height bounds and algorithms (**Theorems 1.1, 1.2,
  3.2, 5.4**, **Proposition 2.2**, **Lemma 2.3**, **Lemmas 4.2–4.4**, height/conductor/SNF bounds
  of **Lemmas 5.1 & 5.3**, **Lemma 7.1 / Appendix B**, Dedekind-domain HNF pseudo-basis of
  **Lemma 7.2**, and **Lemmas A.1–A.3**).

## How to Verify

From `lean/`:

```bash
bash scripts/check.sh          # builds library, solution & companion; runs hygiene & CLAIM_MAP audit
lake env lean PrintAxioms.lean # prints types & standard-only axiom reports for all 12 targets
bash scripts/kernel_replay.sh  # replays all olean modules & 6 export checkers
```

See [WHAT_TO_READ.md](WHAT_TO_READ.md), [CLAIM_MAP.tsv](CLAIM_MAP.tsv), [PROOF_STEPS.tsv](PROOF_STEPS.tsv), [AUDIT.md](AUDIT.md), and [AUDIT_NOTES.md](AUDIT_NOTES.md) for full details.
