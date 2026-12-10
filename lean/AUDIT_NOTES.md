# Audit Notes (Paper A v1.99)

## Frozen Manuscript Reference

All theorem numbers, labels, and line ranges in `CLAIM_MAP.tsv` refer to the frozen `v1.99`
LaTeX source of *Norm Form and Decomposable Form Equations Are Effectively Solvable* (Dave Goel,
December 10, 2026, 28 pp.; Zenodo Concept DOI `10.5281/zenodo.25027347`, v1.99 DOI
`10.5281/zenodo.25027348`, Hexagon `2612.01090`):

| File | MD5 |
| --- | --- |
| `norm_and_decomposable_form_equations_v1.99.tex` | `1ee059ed4af553332db208a692efb66f` |
| `norm_and_decomposable_form_equations_v1.99.pdf` | `6fd81decc9ccffcdaff91d545cca94d8` |

## External Inputs & Scope Caveats

1. **100% Unconditional Palomar Comparator Slate (12 targets, ZERO custom Lean axioms, ZERO external hypotheses in Comparator):**
   All `12` standalone Palomar Comparator targets in `lean/RegistryChallenge.lean` (`249` lines,
   pure Mathlib, `"definition_names": []`) and all `16` modules under `lean/NormForms/` plus root
   `lean/NormForms.lean` and `lean/RegistrySolution.lean` (`18` unconditional zero-sorry proof
   modules) are **100% unconditional**, depending strictly on Mathlib and Lean's three standard
   axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. **Isolated `UNREFEREED` Companion (`Companion.lean` + `Companion/EffectiveInput.lean`):**
   - **NEVER imported** by `NormForms.lean`, `NormForms/*`, `RegistryChallenge.lean`, or
     `RegistrySolution.lean` (verified disconnected from the Comparator import graph).
   - Declares ZERO Lean axioms; instead defines an explicit named `Prop` hypothesis
     `NormFormsCompanion.AnnouncedEffectiveSubspace : Prop` restating the **UNREFEREED**
     statements-only announced effective Subspace Theorem (Paper A §2 and Appendix C; December 7,
     2026 release) and proves `NormFormsCompanion.height_of_avoids_bounded_relations` taking an
     explicit proof term `(input : AnnouncedEffectiveSubspace)` as an argument.
3. **Honest Partial Scope Boundary:**
   The global effective height bounds, explicit descent-tree recursion, effective unit-generator
   and fundamental-domain height bounds, Smith normal form decidability, splitting-field shear
   estimates, and global decision algorithm (**Theorems 1.1, 1.2, 3.2, 5.4**, **Proposition 2.2**,
   **Lemma 2.3**, **Lemmas 4.2–4.4**, height/conductor parts of **Lemmas 5.1 & 5.3**, **Lemma 7.1
   / Appendix B**, Dedekind-domain HNF pseudo-basis of **Lemma 7.2**, and **Lemmas A.1–A.3**) are
   NOT formalized in Lean and are recorded honestly in `CLAIM_MAP.tsv`.
4. **Kernel & Comparator Hygiene:**
   - All `22` `.lean` files use Lean 4.35 `module` mode (`module` + `public import` + `@[expose] public section`).
   - Zero `sorry`, `admit`, `native_decide`, custom Lean postulates, or bare `import Mathlib` in
     `NormForms/`, `Companion/`, or `RegistrySolution.lean`.
   - `RegistryChallenge.lean` contains strictly the `12` deliberate statement-side `sorry`
     placeholders (`249` lines, lines `58, 90, 125, 131, 158, 170, 185, 198, 209, 219, 238, 248`).
   - `AUDIT.md` is generated directly by `python3 scripts/audit.py --markdown > AUDIT.md`.
