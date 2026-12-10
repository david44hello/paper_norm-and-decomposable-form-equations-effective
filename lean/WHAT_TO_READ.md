# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements relate to the frozen `v1.99`
manuscript (*Norm Form and Decomposable Form Equations Are Effectively Solvable*, Dave Goel,
December 10, 2026, 28 pp.), and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

All `12` declarations in `comparator.json` are **100% unconditional**, checked with exact
definition matching (`"definition_names": []`), and depend strictly on Mathlib and Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`NormForms.terminal_etale_structure`** (**Lemma 5.1(1) algebraic core**, `lem:etale`, lines
   `608–628`, proved in `NormForms/ProductTheorem.lean` via `Factorization`, `Rows`, `Etale`,
   `Descent`):
   - A nonzero multivariate polynomial `P` over a field `K` of characteristic zero splitting up to
     scalar into a multiset `s` of linear factors over an algebraic closure `Ω`, with spanning
     rows and terminal projective-class count `|Quotient (lineEquiv s)| = |J|`, admits a
     `K`-linear isomorphism `Φ : (J → K) ≃ₗ[K] (∀ i, H i)` onto a finite product of intermediate
     fields `H i ⊆ Ω`, positive powers `m i`, and `u : Kˣ` with `∑ [H i : K] = |J|`,
     `∑ m i * [H i : K] = s.card`, and `eval z P = u * ∏ i, Algebra.norm K (Φ z i) ^ m i`.
2. **`NormForms.terminal_norm_form`** (**Lemma 6.1 complete + tower norm identity**,
   `lem:fullmodule`, lines `842–844`, proved in `NormForms/Terminal.lean`):
   - For a nonzero `K`-subspace `V ⊆ L` of a finite separable extension `L / K` and `μ ∈ V \ {0}`,
     proves `factorCount Ω V = finrank K (ratioField V μ) ≥ finrank K V`, characterizes equality
     as `V = μ H` for an intermediate field `H` (uniquely `H = ratioField V μ`), and proves the
     tower norm formula on `ratioField V μ`.
3. **`NormForms.arithmetic_norm_families`** (**Lemma 5.3(1)–(2) algebraic orbit core**,
   `lem:units`, lines `664–679`, proved in `NormForms/Residues.lean` via `Congruence`):
   - Over a domain `A` with finite quotients, for a full `A`-lattice `M` in a finite free
     `A`-algebra `R` containing `d • R` (`b ≠ 0`, `d ≠ 0`), the exact norm-`b` fiber in `M` is a
     finite union of at most `|A / (b * d)| ^ rank` orbits under `congruenceKernel A (algebraMap A R d)`.
4. **`NormForms.norm_fiber_infinite_iff`** (**Lemma 5.3(1)–(3) infinitude criterion**,
   `lem:units`, proved in `NormForms/Residues.lean`):
   - Given a solution in `M`, the norm-`b` fiber on `M` is infinite if and only if
     `congruenceKernel A (algebraMap A R d)` is infinite.
5. **`NormForms.terminal_multiplication_table`** (**Effective basis test for Lemma 6.1**,
   proved in `NormForms/MultiplicationTest.lean`):
   - Terminality `factorCount Ω V = finrank K V` holds if and only if every pairwise product of
     a `K`-basis of `normalizedSpace V μ` lies in `normalizedSpace V μ`.
6. **`NormForms.vanishing_unit_ratios`** (**Corollary 3.5 algebraic minimal-subsum partition**,
   `cor:partition`, lines `414–419`, proved in `NormForms/UnitBlocks.lean` via `Partition`):
   - Any vanishing sum `∑ a_i u_i = 0` of nonzero unit terms over a field partitions disjointly
     into blocks `B` of size `≥ 2` in which dividing by any chosen term gives a unit equation of
     sum `1` with no nonempty vanishing subsum.
7. **`NormForms.rank_defect_infinite`** (**Lemma 7.2 integral kernel-translation core**,
   `lem:rank`, lines `945–947`, proved in `NormForms/Translations.lean`):
   - Over an infinite domain `A` with fraction field `K`, a nonzero common kernel vector over `K`
     yields a nonzero integral direction `d : J → A` along which every integral solution generates
     an infinite integral line of solutions.
8. **`NormForms.integral_norm_families`** (**Lemma 5.3(1)–(2) over `ℤ`**, proved in
   `NormForms/Families.lean`):
   - Over `ℤ`, specializes the orbit representative bound explicitly to `(b * d).natAbs ^ rank`.
9. **`NormForms.localization_residue_surjective`** &
10. **`NormForms.localization_hasFiniteQuotients`** (**Localization finite-quotient bridge for
    `S`-integers**, proved in `NormForms/Localization.lean`):
    - For any localization `B = S⁻¹ A` of a domain `A` with finite quotients, `A → B / I` is
      surjective for every nonzero ideal `I ⊆ B`, hence `B` satisfies `Ring.HasFiniteQuotients`.
11. **`NormForms.weighted_norm_families`** (**Lemma 5.3(1)–(3) weighted product of algebras**,
    proved in `NormForms/Weighted.lean`):
    - Extends finite congruence-unit orbit decomposition and residue-cardinality bounds to any
      finite product `∀ j, E j` of finite free `A`-algebras with positive weights `m j`.
12. **`NormForms.integral_norm_infinite_iff_signature`** (**Definition 5.2 & Lemma 5.3(1)
    signature criterion over `ℤ`**, `def:rho`, `lem:units`, proved in `NormForms/Dirichlet.lean`):
    - For a full integral lattice `M ⊆ 𝓞 K` in the ring of integers of a number field `K` and
      an existing solution of `Algebra.norm ℤ x = b ≠ 0`, the fiber is infinite if and only if
      `1 < Fintype.card (InfinitePlace K)` (via Dirichlet's unit theorem).

## 2. Isolated `UNREFEREED` Companion (`Companion/EffectiveInput.lean`)

`Companion.lean` and `Companion/EffectiveInput.lean` are **NEVER imported** by `NormForms.lean`,
`NormForms/*`, `RegistryChallenge.lean`, or `RegistrySolution.lean`. They introduce zero Lean
axioms; instead `NormFormsCompanion.AnnouncedEffectiveSubspace : Prop` restates the **UNREFEREED**
statements-only announced effective Subspace Theorem (Paper A §2 and Appendix C; December 7, 2026
release) in original notation, and `NormFormsCompanion.height_of_avoids_bounded_relations` takes an
explicit proof term `(input : AnnouncedEffectiveSubspace)` as an argument.

## 3. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv`:
- **Theorems 1.1, 1.2, 3.2, 5.4** (global effective height bounds, effective `S`-unit bound
  `B_unit`, global decomposable-form structure bound `B_DF`, and global decision algorithm);
- **Proposition 2.2**, **Lemma 2.3**, **Lemmas 4.2–4.4** (height calculus, flag elimination,
  `S`-unit place set `T'`, trace-descent step, and effective descent tree recursion `Y_max`);
- Explicit height bounds `H_Phi`, `h(1, Phi⁻¹)`, `h(c'_V)`, lattice conductor `D_V`, fundamental
  domain height bound `B_fund`, and Smith normal form decidability in **Lemmas 5.1 & 5.3**;
- **Lemma 7.1 / Appendix B** (effective splitting-field shear/discriminant bounds), the
  Dedekind-domain HNF pseudo-basis of **Lemma 7.2**, and **Lemmas A.1–A.3**.

## 4. Verification

Independently audited against the frozen `v1.99` manuscript and cold-verified on Lean `v4.35.0`
(`Mathlib v4.35.0`):

- **Cold build & axiom audit (`bash scripts/check.sh`):** PASS (`3,821` jobs, `0` errors across all
  `20` zero-sorry proof modules / `22` `.lean` files total; `Audited 13 distinct declarations across
  6 mapped rows (8 unmapped)`; `AUDIT.md` exact match).
- **Axiom reports (`PrintAxioms.lean` `12/12` + full public-theorem probe `30/30`):** Every
  compared target and public theorem across `NormForms`, `RegistrySolution`, and isolated
  `Companion` depends strictly on `[propext, Classical.choice, Quot.sound]`, with `0` custom
  axioms.
- **Whole-library kernel replay (`7/7` independent kernels):** `leanchecker` olean replay PASS (`17`
  modules + `2` declaration-free parents = `19` inventoried, `256 s`); `leanexport` PASS (`121/121`
  safe names, `missing=0`, `63,801` records, `476,474,181` bytes, SHA-256
  `c9037a6170f1c755234dc11952e54dcc6df9288c094355f784cb8027070d134b`, `0` skipped unsafe/partial,
  axioms strictly `propext, Quot.sound, Classical.choice`), accepted by all `6/6` export checkers
  (`leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` `63,798`
  decls, bundled `nanoda` `66,026` decls, `con-leche --verified` `63,801` decls, `con-ron
  --verified` `63,801` decls) plus 7th kernel standalone `nanoda 0.4.32` (`66,026` decls, `0`
  errors).
- **Sandboxed `bwrap` `lake comparator` (`4/4` PASS across all `12` targets, `"definition_names": []`):**
  standard (`Your solution is okay!`), external `nanoda 0.4.32` (`Your solution is okay!`),
  `--paranoid` (all `6/6` kernels accepted on `61,846`/`61,843` decls -> `Your solution is okay!`),
  and negative control (mutated `1 < Fintype.card (InfinitePlace K)` to `2 < ...` in
  `RegistryChallenge.lean`) rejected (`exit 1`).
