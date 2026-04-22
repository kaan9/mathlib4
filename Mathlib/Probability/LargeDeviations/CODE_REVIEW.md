# Code Review: `Mathlib/Probability/LargeDeviations/`

Reviewed: 2026-04-24
Files reviewed (2003 lines total):

| File | Lines |
|------|-------|
| `Defs.lean` | 59 |
| `Cramers/Basic.lean` | 221 |
| `Cramers/UpperBound.lean` | 132 |
| `Cramers/LowerBound.lean` | 615 |
| `Cramers/TiltedCLT.lean` | 794 |
| `Cramers/Theorem.lean` | 182 |

---

## Executive summary

The development is substantial, mathematically careful, and lands a non-trivial result (the upper-tail LDP for i.i.d. sums). The proof architecture — splitting Basic / UpperBound / LowerBound / TiltedCLT / Theorem — is sensible, and the TiltedCLT file in particular does real work (factoring the tilted measure, establishing a CLT under the tilted family) that should be of independent interest.

That said, the code in its current shape is **not yet in idiomatic mathlib form.** The main concerns, in rough priority order, are:

1. **No `namespace ProbabilityTheory`** in any file. Top-level names like `I`, `Z`, `ℚₙₜ`, `partialSum`, `empiricalMean`, `LargeDeviationPrinciple`, `μₜ`, `νₜ` are introduced in the root namespace. This is a correctness-adjacent issue (name collisions) and a hard blocker for mathlib review.
2. **The hypothesis bundle is large, repeated across four files, and stronger than strictly necessary.** Eight separate `variable` declarations for the Cramér hypotheses are re-asserted in `Basic`, `UpperBound`, `LowerBound`, `Theorem`, and partially in `TiltedCLT`. This is fragile (any change needs four-point edits) and invites drift.
3. **`LowerBound.lean` contains ~180 lines of "Extras" (lines 437–615) explicitly labelled as unused.** Mathlib does not normally ship unused code; either wire these into a result or remove/relocate.
4. **Several private helpers are obviously general and don't belong in this file**: `ereal_sInf_coe_eq_coe_sInf`, `ereal_sInf_neg_eq_neg_sSup`, `ereal_inv_nat_mul_const_tendsto_zero`, `ereal_one_div_nat_nonneg`, `EReal.le_of_forall_pos_sub_le`, `tendsto_const_add_vanishing`. These should be upstreamed to `Mathlib/Data/EReal/*` or proved with existing API.
5. **Several statements/docstrings are subtly inconsistent with the code** (indexing off-by-one, name drift, etc.) — listed below. None are wrong in a way that affects correctness, but they'd be flagged in review.
6. **The `module` / `public import` pattern here is unusual for mathlib** — verify this is the intended modular system and matches sibling probability files (it does for a few like `Moments/Basic.lean`, so likely fine, but worth confirming).

The mathematical content looks correct. I did not find any bugs in statements or spot-checked proofs, just simplifications and missing hypotheses in a few places.

---

## 1. Namespaces and top-level definitions

**Severity: high.** All six files lack a `namespace ProbabilityTheory … end ProbabilityTheory` wrapping. By contrast:

- `Mathlib/Probability/Moments/Basic.lean:50` — `namespace ProbabilityTheory`
- `Mathlib/Probability/Moments/Tilted.lean:38` — same
- `Mathlib/Probability/CentralLimitTheorem.lean:39` — same
- `Mathlib/Probability/StrongLaw.lean:71` — same
- `Mathlib/Probability/IdentDistrib.lean:66` — same

The practical consequences:

| Symbol | Where defined | Clash risk |
|---|---|---|
| `I` (`Basic.lean:49`) | top level | **High.** Collides with `Complex.I` (root imports `Data/Complex/Basic.lean:238`), `UpperHalfPlane.I` (`Analysis/Complex/UpperHalfPlane/Basic.lean:41`), `TopCat.I` (`Topology/Category/TopCat/Monoidal.lean:119`). Those are namespaced, so no conflict *today*, but any downstream `open I` would break. More importantly, `I` is a terrible top-level name — it says nothing about what it is. |
| `Z` (`TiltedCLT.lean:60`) | top level | **High.** `Z` is conventional for the integers; any `open` would shadow it. |
| `partialSum` | top level | Collides conceptually with `FormalMultilinearSeries.partialSum` (`Analysis/Analytic/ConvergenceRadius.lean:70`) and `LiouvilleNumber.partialSum` (`NumberTheory/...`). Both of those are namespaced. |
| `empiricalMean`, `upperTailRateFunction`, `ℚₙₜ`, `μₜ`, `νₜ` | top level | Not currently clashing, but all belong in `ProbabilityTheory`. |
| `LargeDeviationPrinciple` | top level | Same. |

**Action:** wrap each file in `namespace ProbabilityTheory … end ProbabilityTheory`. Consider renaming `I → cramerRateFunction` (or similar) — `I` is too short to sit next to `mgf`, `cgf`, `variance` even inside `ProbabilityTheory`. (Mathlib style is that a top-level definition's name should be self-explanatory; `I` is not.)

## 2. Hypothesis packaging and `variable`/`include` duplication

**Severity: medium-high.** The Cramér hypotheses are declared four times:

- `Basic.lean:63–84` (8 `variable` blocks, plus `h_int`, `h_bdd`, `h_non_deg`, `h_exposed`)
- `UpperBound.lean:31–36` (7 blocks)
- `LowerBound.lean:31–38` (8 blocks)
- `TiltedCLT.lean:67–71` (5 blocks, subset)
- `Theorem.lean:34–41` (8 blocks)

Every user theorem then passes `X h_indep h_ident h_meas h_mgf … ` explicitly. This is **verbose** (long argument lists like `cramer_lower_bound X h_indep h_ident h_meas h_mgf h_bdd h_non_deg h_exposed a h_mean` appear repeatedly), **fragile** (rename a hypothesis, edit five files), and **inconsistent** (`UpperBound` inlines `[IsProbabilityMeasure ℙ]` into the initial `variable` block at line 29, while `Basic` and `LowerBound` add it mid-file at line 114 / line 118).

Options, in increasing order of refactoring cost:

1. **Leave as-is but unify the variable blocks.** Copy the exact same `variable` block into each file verbatim, in the same order, and move the `[IsProbabilityMeasure ℙ]` instance to the same location (top of the `variable` section) in all files. The Basic.lean style of introducing it later to have unrestricted lemmas first is nice; but then do it consistently or add a clear section header marking the split.
2. **Bundle hypotheses into a `structure`** — e.g.
    ```lean
    structure CramerHypotheses (X : ℕ → Ω → ℝ) : Prop where
      indepFun : iIndepFun X ℙ
      identDistrib : ∀ n, IdentDistrib (X n) (X 0) ℙ ℙ
      measurable : ∀ n, Measurable (X n)
      integrable : Integrable (X 0) ℙ
      integrableExp : ∀ t, Integrable (fun ω => Real.exp (t * X 0 ω)) ℙ
      bddAbove : ∀ a, BddAbove (Set.range (fun t => t * a - cgf (X 0) ℙ t))
      iteratedDeriv_two_pos : ∀ t, 0 < iteratedDeriv 2 (cgf (X 0) ℙ) t
      exposed : ∀ a, 𝔼[X 0] ≤ a → ∃ t, deriv (cgf (X 0) ℙ) t = a
    ```
    and take `h : CramerHypotheses X` once. Downsides: loses the ability to state partial lemmas (upper bound doesn't need `non_deg`/`exposed`) without projections. But with `ident.meas` / `h.integrableExp` accessors, call sites become much shorter. **I'd recommend this.**
3. **Use a type class** if you want lemmas to pick hypotheses up automatically. Probably overkill here.

**Action on the "derived" hypotheses:** the docstring in `Basic.lean` explicitly notes `h_int` is implied by `h_mgf`, and `h_bdd` is implied by `h_mgf`. These notes are correct mathematically. Consider:
- Dropping `h_int` and deriving it inside proofs (trivial: `(h_mgf 0).congr (by simp)` or similar).
- Either dropping `h_bdd` and proving it from `h_mgf` (harder, but correct), or leaving a top-of-file TODO/Note that clearly flags it as a temporary limitation.

## 3. Unused "Extras" in `LowerBound.lean`

**Severity: medium.** Lines 437–615 (178 lines!) are a section labelled:

> "The following results are not used by the current lower-bound proof. They establish additional elementary results on the concentration by Chebyshev's inequality, instead of the CLT on tilted measures approach used by the actual result."

Contents: `variance_term_tendsto_zero`, `ae_eq_const_of_integral_eq_const_of_le`, `cgf_partialSum_eq_smul_cgf`, `deriv_cgf_sum`, `iteratedDeriv_two_cgf_sum`, `tilted_Sn_moments`, `tilted_empirical_moments`, `tilted_empirical_mean_eq_of_deriv`, `tilted_deviation_bound`, `tilted_measure_concentrates`, `tilted_prob_ge_mean_pos`.

Mathlib does not normally ship unused code. Either:
- Delete the section, or
- Move it to a separate `ConcentrationByChebyshev.lean` file and plumb the result through (e.g., give an alternative proof of the lower bound under the weaker hypotheses that Chebyshev needs), or
- Integrate some of these into the main proof (e.g., `tilted_empirical_moments` is a clean "moments of tilted empirical mean" fact that's genuinely useful — consider exposing it as a public API lemma regardless of whether it's used here).

Note that several of these *look* like they belong in `Mathlib/Probability/Moments/Tilted.lean` rather than here (e.g., `tilted_empirical_moments`, `tilted_Sn_moments`) — they are statements about moments of tilted measures, not specifically about Cramér's theorem.

## 4. Helper lemmas that belong upstream

**Severity: medium.** These helpers are proved as private lemmas but are more general:

| Helper | Location | Should live in |
|---|---|---|
| `ereal_sInf_coe_eq_coe_sInf` | `UpperBound.lean:42` | `Mathlib/Data/EReal/*` |
| `ereal_sInf_neg_eq_neg_sSup` | `UpperBound.lean:54` | `Mathlib/Data/EReal/*` (cf. existing `Real.sInf_neg`) |
| `ereal_inv_nat_mul_const_tendsto_zero` | `LowerBound.lean:57` | `Mathlib/Topology/Instances/EReal.lean` or `Mathlib/Topology/Algebra/Order/Liminf.lean` |
| `ereal_one_div_nat_nonneg` | `LowerBound.lean:53` | likely one line, inline or stdlib |
| `EReal.le_of_forall_pos_sub_le` | `LowerBound.lean:98` | `Mathlib/Data/EReal/*` (mirror of `Algebra/Order/Field/Basic.lean:608`'s `le_of_forall_sub_le`). **Also:** declaring `private lemma EReal.le_of_forall_pos_sub_le` *inside `namespace ProbabilityTheory`* would open a sub-namespace and be confusing — currently the file has no namespace, but that masks a real concern. |
| `tendsto_const_add_vanishing` | `LowerBound.lean:92` | `Mathlib/Topology/Algebra/Order/` (or similar). |

Three of these have `ereal_` prefixed snake_case names; mathlib style for EReal lemmas is `EReal.foo` in `namespace EReal`. That's an additional inconsistency, but moot if they move upstream anyway.

**Action:** submit separate small PRs with these lemmas into their natural homes, then delete them here.

## 5. File-by-file specifics

### `Defs.lean`

Well-scoped, clean. Two issues.

- **Missing `namespace ProbabilityTheory`** (see §1).
- **Docstring claim "bounded above and below by `-I(a)` for all `a` for all sufficiently large `n`"** (line 20, also 45) is imprecise: the bound is on the `limsup`/`liminf`, not "for all sufficiently large `n`". Consider rewording to match the formal statement: "…the limsup (resp. liminf) of `n⁻¹ log ℙ(Yₙ ≥ a)` is at most (resp. at least) `-I(a)`."
- **Minor:** the note "This statement is given for sequences of real-valued random variables. However, this could be further generalized to be in terms of Borel-measureable sets in Polish spaces." — "measureable" → "measurable". Also this is mathlib; if it's a known restriction, consider phrasing as a TODO.

### `Cramers/Basic.lean`

- **Triple blank line at 86–88** — remove (mathlib uses a single blank line between sections).
- **Line 43 docstring:** `"The partial sum X₁ + ... + Xₙ"` is off-by-one. `Finset.range n = {0, 1, …, n-1}`, so this is `X 0 + X 1 + … + X (n-1)`. Either reindex the definition or update the docstring. I'd keep the definition (matches `strong_law_ae_real`) and update the docstring.
- **Line 49:** `I` is a bad public name (see §1). And the file-level docstring at line 26 lists "`rateFunction`" as a defined symbol — that symbol doesn't exist; the definition is named `I`. Pick one name and use it consistently.
- **Line 61:** `/- Assumptions for Cramér's theorem -/` is a non-doc comment (`/- … -/`). Fine.
- **Line 92:** `/- The random variables Xᵢ have finite moment generating functions. -/` is a non-doc comment attached to a lemma. It should be a docstring (`/-- … -/`) or be deleted.
- **Line 69, 75, 78:** comments "Note: This is implied by h_mgf…" — good. See §2 for potential action.
- **Line 109:** "All `t ∈ ℝ` lie in the interior of the domain of `t` for which `exp(tX₀)` is integrable." — "domain of `t`" should be "domain"; `t` is a bound variable already.
- **`cgf_ge_mul_expect` (line 118):** could probably be replaced by an existing lemma; grep for `cgf_mul_le_of_integral_le` or similar. If not, it's worth upstreaming to `Moments/Basic.lean`. Also the result `ge` pointing the other way from mathlib convention (`le` forms are preferred); consider flipping to `t * 𝔼[Y] ≤ cgf Y ℙ t`.
- **`mgf_sum_eq_exp_n_prod_cgf` (line 205), `cgf_sum_eq_n_prod_cgf` (line 219):** Mathlib already has `iIndepFun.cgf_sum` and `cgf_sum_of_identDistrib`. In fact, `cgf_sum_of_identDistrib` gives `cgf (∑ i ∈ s, X i) μ t = #s * cgf (X j) μ t`, which specialized to `s = Finset.range n`, `j = 0` is exactly `cgf_sum_eq_n_prod_cgf`. Either replace the custom lemma with a specialization of the library one, or argue in a comment why the custom one is needed.

### `Cramers/UpperBound.lean`

- **Missing `namespace ProbabilityTheory`.**
- **`prob_mean_ge_le_exp` (line 73):** statement is fine. The spec has `hn_pos : 0 < n` but the function uses `n` (the nat, converted via `(n : ℝ)`); could take `(n : ℕ+)` or drop the redundant `hn : 0 < n` and guard via a `match` on `n = 0`. Not important.
- **Helpers `ereal_sInf_coe_eq_coe_sInf`, `ereal_sInf_neg_eq_neg_sSup`:** see §4.
- **`cramer_upper_bound` proof (line 89–132):** readable. The `calc` block is long but linear. Candidate simplification: compute `Real.log (Real.exp _) = _` using `Real.log_exp` rather than going through `ENNReal.log_ofReal_of_pos`. The current code does this correctly but has an intermediate rewrite that may be unneeded.

### `Cramers/LowerBound.lean`

- **Missing namespace.**
- **Double blank at 115 and 465** (section headers).
- **Line 297 `by_contra ht_neg; push Not at ht_neg`** can be `by_contra! ht_neg`. Same at line 604. The mathlib convention (see `Mathlib/Tactic/ByContra.lean`) is `by_contra!` for the `push Not` variant.
- **Line 292 / 313 `include X h_mgf …`:** explicitly including `X` is unusual and typically unnecessary (it auto-includes when used in the statement). Try removing it and see if the proof still elaborates.
- **Line 406 docstring:** says `liminfₙ n⁻¹ log ℙ(Sₙ ≥ a)` but the statement is about `empiricalMean X n ω ≥ a`, i.e. `Sₙ/n ≥ a`. Fix the docstring.
- **Lines 255:** anonymous `@change_of_measure_lower_bound _ _ X h_indep h_ident …` — this is an ugly leakage of the `@` application because the elaborator couldn't infer something. If possible, replace with named args or adjust the statement.
- **Lines 306–312 / 312–316:** two `omit … include …` stanzas back-to-back. Consider a single `omit … in` section block.
- **`cramer_lower_bound_at_mean` (line 347):** the proof does a manual squeeze theorem; `Tendsto.squeeze` or `tendsto_of_tendsto_of_tendsto_of_le_of_le'` (already used) should make this tighter. The current proof is ~60 lines and could likely be halved.
- **"Extras" section (line 437+):** see §3.

### `Cramers/TiltedCLT.lean`

This file is the bulk of the genuine mathematical work and is reasonably readable. Issues:

- **Missing namespace.**
- **`def μₜ`, `def νₜ`, `def Z`** all top-level. `Z` is especially problematic (see §1). Consider `standardizedPartialSum` or similar.
- **`Z` definition (line 60):** uses `Real.sqrt (n * Λ''(t))`. For `n = 0`, this gives `Real.sqrt 0 = 0`, and `Z X t 0 ω = 0 / 0 = 0` in Lean. The `empiricalMean_mem_Icc_iff_Z_mem_Icc` lemma correctly excludes `n = 0`. OK.
- **`map_X_ℚₙₜ`, `iIndepFun_range_ℚₙₜ`, `identDistrib_X_X0_ℚₙₜ`:** the unicode-subscript naming is unusual. Mathlib convention prefers ASCII names for lemmas; unicode is fine in definitions but rare in lemma names. Consider `map_X_tilted_partialSum` or similar.
- **`iIndepFun_range_ℚₙₜ` (line 342):** this is a 240-line proof. It's a substantial result (preservation of independence under joint exponential tilting) and arguably deserves to be its own file, or at least to have the main measure-theory steps factored out as private lemmas.
- **`exp_kernel_props` (line 236):** triple-return triple shouldn't be named after the function; just bundle the three facts as a local `have` or split into three lemmas.
- **Line 221 `private lemma noAtoms_gaussianReal_zero_one`:** this one-liner exposes `noAtoms_gaussianReal one_ne_zero`. Inline at call sites.
- **Line 645 `tendsto_charFun_inv_sqrt_mul_pow`:** this uses a mathlib CLT lemma — good reuse.
- **Line 685 `simpa … using` on `push_cast; ring_nf`:** common mathlib pattern, fine.
- **Lines 688–694:** `h_fr` and `h_lt` are only used once each; they could inline.
- **`eventually_ℚₙₜ_empiricalMean_mem_Icc_ge` (line 748):** lemma docstring says `{Sₙ/n ∈ [a, a+δ]} → 1/2}` with an unmatched `}`. Also `→ 1/2}` is loose — the lemma is `1/2 - ε ≤ …`, not convergence to `1/2`.

### `Cramers/Theorem.lean`

- **Missing namespace.**
- **`less_exp_imp_limit_prob_less_mean_one` (line 47):** the name is awkward ("less_exp" → less than expectation?). Consider `tendsto_prob_empiricalMean_ge_of_lt_mean_one` or `tendsto_prob_ge_of_lt_mean` (à la mathlib).
- **Lines 78–117:** the SLLN-based argument is quite verbose. A cleaner route: since the strong law gives a.s. convergence, `prob_limsup_ge` / `eventually_of_forall` plus `Filter.Tendsto.comp` can probably do this in ~10 lines. The intermediate `S k := {ω | ∀ n ≥ k, …}` construction essentially re-derives `tendsto_measure_iUnion_atTop` with the `eventually` filter, which you then use anyway. Try:

    ```lean
    have : ∀ᵐ ω ∂ℙ, ∀ᶠ n in atTop, a ≤ empiricalMean X n ω := …
    -- push through `Filter.Tendsto`-of-`measure_of_eventually_mem`
    ```

- **Line 134:** `1 / ↑n * … ≤ 0`. Using `↑n` (coercion arrow) in tactic-visible positions is a bit jarring. Consider writing `((n : ℝ) : EReal)` or `(1 / (n : ℝ) : EReal)` like elsewhere in the file.
- **Line 131–151 (branch for `a < 𝔼[X 0]`, upper bound):** takes 20 lines to show `limsup (nonneg/n * log prob ≤ 1) ≤ 0`. The shape
    ```
    apply Filter.limsup_le_of_le
    · exact isCoboundedUnder_le_of_le atTop (fun _ => bot_le)
    · filter_upwards … with …
    ```
    should collapse once `n⁻¹ ≥ 0` and `log (≤1) ≤ 0` are both in scope.
- **Line 164–183:** analogous verbosity for the lower branch. Could be tightened similarly.
- **Line 180 `convert h_lim_eq using 2`** — the fact that this works but direct rewriting doesn't hints at a unification issue worth diagnosing.

---

## 6. Style / convention checklist (minor)

- **`@[expose] public section`** is consistent with recent probability files (`IdentDistrib`, `HasLaw`, `Density`, etc.). Good.
- **`module` keyword on line 6:** consistent with current mathlib convention. Good.
- **`noncomputable section`:** mathlib's `IdentDistrib.lean` pairs `@[expose] public section` with a following `noncomputable section`. You use `noncomputable def` per-definition instead. Either is acceptable; the section form is mildly tidier when most definitions are noncomputable.
- **`open scoped BigOperators`:** not needed in Lean 4 / mathlib — `∑` notation is available without it. Remove from all files. (Also `ENNReal` is opened from `open scoped ENNReal`, which *is* needed for `ℝ≥0∞`.)
- **Docstrings on private lemmas:** you have these consistently. Good for maintenance, unusual for mathlib (private lemmas often skip docstrings). Keep them — it helps readers.
- **Line length:** I checked; no lines exceed 100 *characters* (byte-length lies because of unicode). Good.
- **Trailing whitespace:** none. Good.
- **`by_contra ht_neg; push Not at ht_neg`:** use `by_contra!` (see `LowerBound.lean:297, 604`).
- **`change` usage (e.g., `Basic.lean:209, 221`, `LowerBound.lean:160`, `TiltedCLT.lean` multiple):** a few of these hide uses of `rfl` where a direct `simp only [...]` or statement adjustment would be cleaner. Not blockers.
- **`push_neg` appears zero times in mathlib; `push Not` is the standard.** Your code uses `push Not` — correct.
- **Unused `open` imports:** `Topology` is opened in all files; double-check it's actually used in each (it is needed for `atTop`, `𝓝`, so fine).
- **Comments-as-pseudocode** inside proofs (e.g., `LowerBound.lean:235`, `Theorem.lean:52, 71`): these are helpful and should stay.

## 7. Mathematical review

Spot-checked the key statements.

- **`LargeDeviationPrinciple` (Defs.lean:50):** only encodes the **upper-tail** LDP (`ℙ(Yₙ ≥ a)`). The name is a bit strong for what's defined; the file docstring honestly acknowledges this, but the *name* doesn't. Consider `UpperTailLDP` or rename the structure to clarify. A "full" LDP typically uses open/closed sets on both sides.
- **`upperTailRateFunction` (Basic.lean:54):** piecewise-defined with `0` below the mean is correct. For `a < 𝔼[X 0]`, `I X a` would typically be `0` anyway (the sup is achieved at `t = 0`), but taking `I X a` directly *could* be unbounded above — the custom definition avoids that. Worth a sentence in the docstring explaining this. Also: not a huge deal, but consider `upperTail_rateFunction` vs `upperTailRateFunction` naming (mathlib usually puts the adjective as a prefix: `hasLawMul` → no, actually `upperTailRateFunction` is fine).
- **`h_bdd`, `h_non_deg`, `h_exposed`:** all three are honest simplifying assumptions and the file says so. `h_non_deg` (strict convexity of Λ everywhere) is notably stronger than the classical Cramér assumption (only needs `Var[X] > 0`); the proof uses strict monotonicity of Λ′, so the full strength is needed *for this proof*. A cleaner assumption might be `StrictConvexOn ℝ Set.univ (cgf (X 0) ℙ)`, which is what `h_non_deg` is secretly saying via `strictConvexOn_of_deriv2_pos'`.
- **`h_exposed`:** this is the steepness / essential-smoothness assumption. Correct as stated, but the implication "finite MGF everywhere ⇒ CGF is essentially smooth ⇒ `h_exposed`" is a fairly deep fact that's well beyond the current file's scope. Documenting this as a simplifying assumption (as you do) is appropriate.
- **`cramer_upper_bound`:** statement is correct. Proof uses Chernoff bound + scaling. Looks right.
- **`cramer_lower_bound`:** statement correct. The case-split on `t = 0` (line 421) is correct; the delta-limit argument for `t > 0` is correct.
- **`tendsto_charFun_Z_ℚₙₜ`:** this is a proper CLT under a sequence of measures, nice. The proof relies on `charFun_map_Z_ℚₙₜ` (tilted-independence factorization) + `tendsto_charFun_inv_sqrt_mul_pow` (mathlib CLT kernel).
- **`eventually_ℚₙₜ_empiricalMean_mem_Icc_ge`:** the `1/2 - ε` bound is what's needed in `LowerBound.tilted_window_lower_bound_from_concentration`, which only uses the weaker `1/4 ≤ …`. Correct.
- **`cramers_theorem`:** the four-way case-split (upper/lower × `a ≥ 𝔼` / `a < 𝔼`) is exhaustive.

I did not trace the full 240-line `iIndepFun_range_ℚₙₜ` proof. The structure is: (i) factor `exp(t Sₙ) = ∏ exp(t Xᵢ)`; (ii) use `h_indep`-derived independence of `exp(t Xᵢ)`; (iii) push through `lintegral_prod_eq_prod_lintegral_of_indepFun` on a product of `indicator`s. This is the right approach, but the proof is hard to follow as written — consider breaking out the core "tilting preserves product-factorization" fact as its own lemma.

---

## 8. Recommendations, ranked

### Must-fix before mathlib PR

1. **Add `namespace ProbabilityTheory … end ProbabilityTheory`** to all six files.
2. **Rename `I` → `cramerRateFunction`** (or whatever — but not `I`). Update the file docstring in `Basic.lean:26` to match.
3. **Rename `Z` → `standardizedPartialSum`** (or similar).
4. **Delete or relocate the "Extras" section** (`LowerBound.lean:437–615`).
5. **Upstream the `EReal` helpers** to `Mathlib/Data/EReal/` as separate PRs, then delete them here.
6. **Replace `cgf_sum_eq_n_prod_cgf` with a call to the existing `cgf_sum_of_identDistrib`** (or clearly document why not).
7. **Fix docstring inconsistencies**: `partialSum`'s `X₁ + ... + Xₙ` → `X₀ + ... + Xₙ₋₁`; `cramer_lower_bound`'s `ℙ(Sₙ ≥ a)` → `ℙ(Sₙ/n ≥ a)`; `LargeDeviationPrinciple` line 20 wording; `eventually_ℚₙₜ_empiricalMean_mem_Icc_ge` unmatched-brace.

### Should-fix

8. **Consolidate the hypothesis bundle** (structure or at least a single canonical variable block, consistent across files).
9. **Drop `h_int`** (derive from `h_mgf`).
10. **Unify the `[IsProbabilityMeasure ℙ]` placement** across files.
11. **Unicode-in-lemma-names cleanup**: `map_X_ℚₙₜ`, `iIndepFun_range_ℚₙₜ`, `identDistrib_X_X0_ℚₙₜ` → ASCII forms.
12. **Use `by_contra!`** instead of `by_contra; push Not`.
13. **Remove `include X`** on `LowerBound.lean:292, 313` if unneeded (test after removal).
14. **Remove triple blank lines** (`Basic.lean:86–88`), double blanks (`LowerBound.lean:115, 465`).
15. **Upgrade `/- foo -/` (line 92 of `Basic.lean`) to `/-- foo -/`** or delete.

### Nice-to-have

16. **Split `TiltedCLT.lean`** into ≥2 files (e.g., `TiltedFactorization.lean` for the `iIndepFun_range_ℚₙₜ` machinery, `TiltedCLT.lean` for the CLT statement and concentration corollary).
17. **Tighten `less_exp_imp_limit_prob_less_mean_one`** using higher-level Filter API; shorten `cramer_lower_bound_at_mean`.
18. **Simplify the `norm_cast`/`convert … using 2` dances** in `Theorem.lean` (lines 129, 179–180).
19. **Document in `Basic.lean` preamble** which of `h_bdd`, `h_non_deg`, `h_exposed` are "simplifying" (redundant under stronger classical hypotheses) vs "genuinely needed as-stated".
20. **Consider `open Real` in files that use `Real.exp` / `Real.log` / `Real.sqrt` heavily** (TiltedCLT especially) to shorten names.

---

## 9. Things the review did *not* cover

- I did not verify that every proof compiles (relying on the user's assertion).
- I did not exhaustively trace the 240-line `iIndepFun_range_ℚₙₜ` proof.
- I did not check for subtle typeclass instance conflicts introduced by opening `ProbabilityTheory` in `Defs.lean`.
- I did not run `lean --stats` to check build time. The TiltedCLT file is ~800 lines with heavy measure-theory — it may be worth checking the elaboration time and splitting if slow.
- I did not check that the imports in each file are minimal (e.g., `Basic.lean` imports `Mathlib.Analysis.Calculus.Deriv.Basic`, `Mathlib.Analysis.Convex.Integral`, etc. — plausible but not audited).
