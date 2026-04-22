# Code Review Checklist: `Mathlib/Probability/LargeDeviations/`

Reviewed: 2026-04-24 (initial). Updated: 2026-04-25.

This is a checklist version of the original code review. Items are grouped by area and ranked
roughly by priority. Each item is one of:

- `[x]` — done.
- `[ ]` — open suggestion (might be applied later).
- `[~]` — inspected and deemed already fine ("looks right" / "no action needed").

The companion section *"Inspected items deemed fine"* near the end lists all positive findings.

---

## A. Namespacing and top-level definitions

- [x] **A1.** Wrap `Defs.lean` in `namespace ProbabilityTheory … end ProbabilityTheory`.
- [x] **A2.** Wrap `Cramers/Basic.lean` in `namespace ProbabilityTheory`.
- [x] **A3.** Wrap `Cramers/UpperBound.lean` in `namespace ProbabilityTheory`.
- [x] **A4.** Wrap `Cramers/LowerBound.lean` in `namespace ProbabilityTheory`.
- [x] **A5.** Wrap `Cramers/TiltedCLT.lean` in `namespace ProbabilityTheory`.
- [x] **A6.** Wrap `Cramers/Theorem.lean` in `namespace ProbabilityTheory`.
- [ ] **A7.** Rename `I` (`Basic.lean:49`) — too short for a top-level (or even namespaced) definition.
  Suggested: `cramerRateFunction` or `I` left as a private/local abbreviation.
- [ ] **A8.** Rename `Z` (`TiltedCLT.lean:60`) — clashes with conventional integer notation.
  Suggested: `standardizedPartialSum`.
- [ ] **A9.** Update file-level docstring in `Basic.lean` to use the chosen name (currently lists
  "`I` (rate function)").
- [~] **A10.** `partialSum`, `empiricalMean`, `upperTailRateFunction`, `ℚₙₜ`, `μₜ`, `νₜ`,
  `LargeDeviationPrinciple` — names are descriptive enough; placement under
  `namespace ProbabilityTheory` (item A1–A6) suffices.

## B. Hypothesis packaging

- [x] **B1.** Add a clear section header `/-! ### Lemmas requiring `IsProbabilityMeasure` -/` in
  `Basic.lean` where the `[IsProbabilityMeasure ℙ]` variable is introduced mid-file.
- [x] **B2.** Same section header in `LowerBound.lean` (already had it).
- [x] **B3.** Same section header in `TiltedCLT.lean` (already had it: "Lemmas requiring `ℙ` to be a probability measure").
- [x] **B4.** Same section header in `Theorem.lean` (added).
- [~] **B5.** `UpperBound.lean` puts `[IsProbabilityMeasure ℙ]` in the initial `variable` block —
  acceptable as no lemmas precede it.
- [ ] **B6.** Unify the variable blocks across files (same order, same names) so they're easy to
  diff. The four files re-declare 7–8 variables each; minor drift is currently a maintenance hazard.
- [ ] **B7.** Bundle the Cramér hypotheses into a `structure CramerHypotheses` (or class). Would
  shorten call sites significantly. (Skipped for now.)
- [ ] **B8.** Drop `h_int` and derive it from `h_mgf` inside proofs that need it.
- [ ] **B9.** Either drop `h_bdd` (prove from `h_mgf`) or add a top-of-file note flagging it as a
  temporary simplifying assumption.
- [ ] **B10.** Same for `h_non_deg` and `h_exposed` — note clearly that these are simplifying
  assumptions (the proof needs them, but they're stronger than the classical Cramér hypotheses).
- [ ] **B11.** Type-class approach for hypotheses (rejected as overkill, kept for completeness).

## C. Unused / extraneous code

- [ ] **C1.** Delete or relocate the "Extras: Chebyshev-based concentration" section in
  `LowerBound.lean` (lines 437–615 of the original; ~180 lines).
- [ ] **C2.** Specifically: `tilted_empirical_moments` and `tilted_Sn_moments` look like genuinely
  reusable facts about moments of tilted measures — consider promoting to
  `Mathlib/Probability/Moments/Tilted.lean`.

## D. Helper lemmas to upstream

- [ ] **D1.** `ereal_sInf_coe_eq_coe_sInf` (`UpperBound.lean:42`) → `Mathlib/Data/EReal/*`.
- [ ] **D2.** `ereal_sInf_neg_eq_neg_sSup` (`UpperBound.lean:54`) → `Mathlib/Data/EReal/*`.
- [ ] **D3.** `ereal_inv_nat_mul_const_tendsto_zero` (`LowerBound.lean:57`) →
  `Mathlib/Topology/Instances/EReal.lean`.
- [ ] **D4.** `ereal_one_div_nat_nonneg` (`LowerBound.lean:53`) — inline (one-liner).
- [ ] **D5.** `EReal.le_of_forall_pos_sub_le` (`LowerBound.lean:98`) → `Mathlib/Data/EReal/*`,
  alongside the existing `le_of_forall_sub_le` in `Algebra/Order/Field/Basic.lean:608`.
- [ ] **D6.** `tendsto_const_add_vanishing` (`LowerBound.lean:92`) → general topology.
- [ ] **D7.** Naming: `ereal_…` (snake_case) helpers should be renamed to `EReal.…` style when
  upstreamed.
- [ ] **D8.** `cgf_ge_mul_expect` (`Basic.lean:118`): use existing mathlib infrastructure or
  upstream it. Also: flip to `≤` form for mathlib convention (`t * 𝔼[Y] ≤ cgf Y ℙ t`).
- [ ] **D9.** Replace `cgf_sum_eq_n_prod_cgf` with the existing `cgf_sum_of_identDistrib` from
  `Moments/Basic.lean:432` — or document why a custom version is needed.
- [ ] **D10.** Same for `mgf_sum_eq_exp_n_prod_cgf` vs `mgf_sum_of_identDistrib`.

## E. `Defs.lean` specifics

- [x] **E1.** Reword imprecise "for all sufficiently large `n`" wording in file docstring and
  structure docstring — replaced with "limsup (resp. liminf) … is at most (resp. at least) `-I(a)`".
- [x] **E2.** Fix typo "measureable" → "measurable".
- [ ] **E3.** Consider renaming the structure to `UpperTailLDP` (or similar) — the current
  structure only encodes the upper-tail LDP, not the full classical LDP.

## F. `Cramers/Basic.lean` specifics

- [x] **F1.** Convert mid-file `-- The following lemmas …` line comment into a section header.
- [ ] **F2.** Remove the triple blank line (originally at 86–88; user has already cleaned up part
  of this — verify).
- [ ] **F3.** Fix off-by-one in `partialSum` docstring: "X₁ + ... + Xₙ" → "X₀ + ... + Xₙ₋₁".
- [ ] **F4.** Update the file-level docstring's enumeration list to match actual definition names
  ("`I` (rate function)" — done; double check after any rename in A7).
- [ ] **F5.** Convert `/- The random variables Xᵢ have finite moment generating functions. -/`
  (line 92 of original) to a `/-- … -/` docstring, or delete.
- [ ] **F6.** "All `t ∈ ℝ` lie in the interior of the domain of `t` for which …" — drop "of `t`"
  (the `t` in "domain of `t`" is a bound variable already).
- [~] **F7.** `partialSum` is `def` (not `noncomputable def`) while `empiricalMean` is
  `noncomputable def` — this is correct (`Finset.sum` doesn't trigger `noncomputable`, but `/`
  does).
- [~] **F8.** `rate_function_neg_param_le_zero`, `rateFunction_eq_sup_nonneg` — math is right.

## G. `Cramers/UpperBound.lean` specifics

- [ ] **G1.** `prob_mean_ge_le_exp` could take `(n : ℕ+)` or just guard `n = 0` instead of taking
  `hn_pos : 0 < n` redundantly.
- [ ] **G2.** Simplification candidate in `cramer_upper_bound`: avoid going through
  `ENNReal.log_ofReal_of_pos` when `Real.log_exp` would do.
- [~] **G3.** `cramer_upper_bound` proof structure (Chernoff + scaling identity + take infimum)
  is correct.

## H. `Cramers/LowerBound.lean` specifics

- [ ] **H1.** Remove double-blank lines (originally at 115 and 465).
- [x] **H2.** `by_contra` + `push Not` → `by_contra!` (lines 297, 604 of the originally-reviewed
  version). The user has already converted these.
- [ ] **H3.** Test removing `include X` on lines 292/313 (likely redundant since `X` auto-includes
  when used in the statement).
- [ ] **H4.** `cramer_lower_bound` docstring says `ℙ(Sₙ ≥ a)` but the statement is about
  `Sₙ/n ≥ a`. Fix docstring.
- [ ] **H5.** Replace `@change_of_measure_lower_bound _ _ X h_indep …` with named-argument or
  unqualified call (line 255 original; user may have already cleaned this — verify).
- [ ] **H6.** Combine the two `omit … in` blocks at lines 306/312.
- [ ] **H7.** Tighten `cramer_lower_bound_at_mean` (uses ~60 lines for what's essentially a squeeze
  theorem).
- [~] **H8.** `change_of_measure_lower_bound` math is correct (it's the core change-of-measure
  inequality).
- [~] **H9.** `rateFunction_eq_of_deriv_eq` math is correct (uses tangent-line characterization
  of strict convexity).
- [~] **H10.** Case-split on `t = 0` vs `t > 0` in `cramer_lower_bound` is correct.

## I. `Cramers/TiltedCLT.lean` specifics

- [x] **I1.** Split `exp_kernel_props` into three separate lemmas:
  `measurable_ennreal_ofReal_exp_t_mul_X`, `iIndepFun_ennreal_ofReal_exp_t_mul_X`,
  `lintegral_ennreal_ofReal_exp_t_mul_X`.
- [x] **I2.** Inline `noAtoms_gaussianReal_zero_one` — replaced with
  `noAtoms_gaussianReal one_ne_zero` at the three call sites.
- [x] **I3.** Fix unmatched-brace and loose wording in `eventually_ℚₙₜ_empiricalMean_mem_Icc_ge`
  docstring (user has already done this).
- [ ] **I4.** Rename `map_X_ℚₙₜ`, `iIndepFun_range_ℚₙₜ`, `identDistrib_X_X0_ℚₙₜ` to ASCII forms
  (e.g. `map_X_tilted_partialSum`).
- [ ] **I5.** Split the file: factor the `iIndepFun_range_ℚₙₜ` (~240-line) machinery into a
  separate file `TiltedFactorization.lean` (or similar).
- [ ] **I6.** Inline single-use `h_fr` and `h_lt` in `liminf_ℚₙₜ_Z_Icc_ge` (lines 688–694 of
  original).
- [~] **I7.** Definition of `Z` correctly handles `n = 0` via `Real.sqrt 0 = 0` (and the iff lemma
  excludes `n = 0`).
- [~] **I8.** Use of `tendsto_charFun_inv_sqrt_mul_pow` (mathlib's CLT kernel) is appropriate.
- [~] **I9.** Use of Lévy's convergence theorem (`tendsto_iff_tendsto_charFun`) is appropriate.
- [~] **I10.** `gaussianReal_Iic_zero_eq_half`'s symmetry argument is correct.

## J. `Cramers/Theorem.lean` specifics

- [x] **J1.** Rename `less_exp_imp_limit_prob_less_mean_one` →
  `tendsto_prob_empiricalMean_ge_of_lt_mean_one` and update the call site.
- [ ] **J2.** Tighten the SLLN-based proof of `tendsto_prob_empiricalMean_ge_of_lt_mean_one`
  (~70 lines; should be ~10 with higher-level Filter API).
- [ ] **J3.** Replace `↑n` (coercion arrow) at line 134 with explicit `(n : ℝ) : EReal`-style
  casts to match the rest of the file.
- [ ] **J4.** Tighten the `a < 𝔼[X 0]` upper-tail branch (lines 131–151 of original;
  ~20 lines for `limsup ≤ 0`).
- [ ] **J5.** Tighten the `a < 𝔼[X 0]` lower-tail branch (lines 164–183 of original).
- [ ] **J6.** Diagnose the `convert h_lim_eq using 2` (line 180 original) — likely a unification
  issue worth understanding.
- [~] **J7.** The four-way case-split (upper/lower × `≥ 𝔼` / `< 𝔼`) is exhaustive.
- [~] **J8.** Use of `cramer_upper_bound` and `cramer_lower_bound` for the main branches is
  correct.
- [~] **J9.** Use of `strong_law_ae_real` for the `a < 𝔼[X 0]` branch is correct.

## K. Style / convention

- [x] **K1.** `open scoped BigOperators` — removed (user has already done this; no longer needed
  in Lean 4 / mathlib).
- [x] **K2.** `by_contra` + `push Not` → `by_contra!` (user already converted).
- [~] **K3.** `@[expose] public section` matches recent probability files (`IdentDistrib`,
  `HasLaw`, `Density`, etc.).
- [~] **K4.** `module` keyword on line 6 matches current mathlib convention.
- [~] **K5.** Line length: no lines exceed 100 *characters* (byte counts mislead due to Unicode).
- [~] **K6.** No trailing whitespace.
- [~] **K7.** No `sorry`, no `TODO`, no `FIXME`, no `XXX`.
- [~] **K8.** `push Not` (capital `N`) is the mathlib standard, not snake-case `push_neg`
  (verified: 152 mathlib files use `push Not`, only 4 use `push_neg`).
- [~] **K9.** `omit` directives match mathlib pattern (`StrongLaw.lean`,
  `CovarianceBilinDual.lean`, etc.).
- [~] **K10.** `h_…` hypothesis naming convention matches mathlib (`h_indep`, `h_meas`, …).
- [ ] **K11.** Consider pairing `@[expose] public section` with `noncomputable section`
  (mathlib's Tilted.lean does this) and dropping the per-definition `noncomputable` markers.
- [ ] **K12.** `open Real` in TiltedCLT.lean would shorten frequent `Real.exp`, `Real.log`,
  `Real.sqrt` uses.
- [~] **K13.** Docstrings on private lemmas are unusual for mathlib but help readability — keep.
- [ ] **K14.** Comments-as-pseudocode inside proofs are helpful — keep them.

## L. Mathematical review

- [~] **L1.** `LargeDeviationPrinciple` correctly encodes the upper-tail LDP. (Naming could be
  more specific — see E3.)
- [~] **L2.** `upperTailRateFunction` piecewise definition (`I X a` for `a ≥ 𝔼[X 0]`, `0`
  otherwise) is mathematically correct.
- [~] **L3.** `h_bdd`, `h_non_deg`, `h_exposed` are honest simplifying assumptions; documented in
  comments. (Could be more clearly flagged in file docstring — see B9, B10.)
- [~] **L4.** `cramer_upper_bound` statement and proof are correct (Chernoff + scaling identity).
- [~] **L5.** `cramer_lower_bound` statement and proof are correct (delta-limit on tilted measures
  + edge case at the mean).
- [~] **L6.** `cramers_theorem` four-way case split is exhaustive.
- [~] **L7.** `tendsto_charFun_Z_ℚₙₜ` (CLT under tilted measures) is correct, uses
  characteristic-function factorization + mathlib CLT kernel.
- [~] **L8.** `eventually_ℚₙₜ_empiricalMean_mem_Icc_ge` (the `1/2 - ε` window concentration) is
  correct — provides what `LowerBound.tilted_window_lower_bound_from_concentration` needs.
- [~] **L9.** `iIndepFun_range_ℚₙₜ` (independence preservation under joint tilting) — proof is
  long but follows the right approach (factor `exp(t Sₙ) = ∏ exp(t Xᵢ)`, push through
  `lintegral_prod_eq_prod_lintegral_of_indepFun`).
- [~] **L10.** No bugs in statements or spot-checked proofs.

## M. Things the review did *not* cover

- [~] **M1.** All proofs compile (verified by `lake env lean` after each round of edits).
- [ ] **M2.** Did not exhaustively trace the 240-line `iIndepFun_range_ℚₙₜ` proof.
- [ ] **M3.** Did not check for typeclass instance conflicts introduced by opening
  `ProbabilityTheory` in `Defs.lean` from downstream files.
- [ ] **M4.** Did not run `lean --stats` to check elaboration time of `TiltedCLT.lean` (~800
  lines, heavy measure theory).
- [ ] **M5.** Did not audit imports for minimality (`Basic.lean` imports
  `Mathlib.Analysis.Calculus.Deriv.Basic`, `Mathlib.Analysis.Convex.Integral`, etc.).

---

## Inspected items deemed fine (positive findings)

For convenience, here is everything the review explicitly considered and decided was acceptable
as-is. Cross-references to the checklist above:

| Topic | Verdict | Cross-ref |
|-------|---------|-----------|
| `partialSum`, `empiricalMean`, `upperTailRateFunction`, `ℚₙₜ`, `μₜ`, `νₜ` naming | OK after namespace wrap | A10 |
| `[IsProbabilityMeasure]` placement in `UpperBound.lean` (initial variable block) | Acceptable | B5 |
| `partialSum` is `def`, `empiricalMean` is `noncomputable def` | Correct | F7 |
| `rate_function_neg_param_le_zero`, `rateFunction_eq_sup_nonneg` math | Correct | F8 |
| `cramer_upper_bound` proof structure | Correct | G3 |
| `change_of_measure_lower_bound` | Correct | H8 |
| `rateFunction_eq_of_deriv_eq` (tangent-line characterization) | Correct | H9 |
| `cramer_lower_bound` `t = 0` / `t > 0` case split | Correct | H10 |
| `Z` definition handling of `n = 0` | Correct | I7 |
| Use of `tendsto_charFun_inv_sqrt_mul_pow` | Appropriate | I8 |
| Use of Lévy's convergence theorem | Appropriate | I9 |
| `gaussianReal_Iic_zero_eq_half` symmetry argument | Correct | I10 |
| Four-way case split in `cramers_theorem` | Exhaustive | J7 |
| Use of `cramer_upper_bound` / `cramer_lower_bound` in main branches | Correct | J8 |
| Use of `strong_law_ae_real` for `a < 𝔼[X 0]` branch | Correct | J9 |
| `@[expose] public section` | Matches recent mathlib | K3 |
| `module` keyword | Matches mathlib | K4 |
| Line length | All lines ≤ 100 characters | K5 |
| Trailing whitespace | None | K6 |
| `sorry` / `TODO` / `FIXME` / `XXX` | None | K7 |
| `push Not` (vs `push_neg`) | Mathlib standard | K8 |
| `omit` directives | Match mathlib pattern | K9 |
| `h_…` hypothesis naming | Matches mathlib convention | K10 |
| Docstrings on private lemmas | Acceptable; helpful | K13 |
| `LargeDeviationPrinciple` definition | Correctly encodes upper-tail LDP | L1 |
| `upperTailRateFunction` piecewise | Mathematically correct | L2 |
| `h_bdd`, `h_non_deg`, `h_exposed` as simplifying assumptions | Honest, documented | L3 |
| `cramer_upper_bound` math | Correct | L4 |
| `cramer_lower_bound` math | Correct | L5 |
| `cramers_theorem` math | Correct | L6 |
| `tendsto_charFun_Z_ℚₙₜ` | Correct | L7 |
| `eventually_ℚₙₜ_empiricalMean_mem_Icc_ge` | Correct | L8 |
| `iIndepFun_range_ℚₙₜ` approach | Correct (long but right) | L9 |
| Spot-checked proofs | No bugs found | L10 |
| Build status | Compiles cleanly after current edits | M1 |
