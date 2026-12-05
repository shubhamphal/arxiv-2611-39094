# arxiv-2611-39094: Base-Cobase Log-Concavity, Sub-2^r Rigidity, and Whirl Uniqueness

Lean 4 formalization resolving Conjecture 6.6, Question 6.4, and Question 6.5
of Jorge L. Ramirez Alfonsin and Dumitru I. Stamate, *Matroid minors: M(K_4),
U_{d,2d}, F_7 and F_7^** ([arXiv:2611.39094](https://arxiv.org/abs/2611.39094),
Section 6.1, p. 16).

## Main Results

All definitions and theorems are proved from first principles in
`Arxiv261139094.lean` (namespace `Arxiv261139094`), importing only
`Mathlib.Analysis.Matrix.Spectrum` and using only the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Lorentzian base-cobase minor log-concavity**
  (`bcCount_sq_ge_four_mul_minor`, `bcCount_ge_two_pow`): for every finite
  matroid `M` of rank `r >= 2` on `2*r` elements and distinct `x, y`,
  `4 * d_M(x, y) * d_M(y, x) <= Delta(M)^2`; consequently `Delta(M) > 0`
  implies `Delta(M) >= 2^(r - 1)` for all `r >= 1`.
- **Sub-`2^r` rigidity of simple and cosimple matroids** (`wheel_bcCount`,
  `whirl_bcCount`, `simple_cosimple_sub_two_pow_rigidity`,
  `simple_or_cosimple_bcCount_ge`): for `r >= 3`, every simple and cosimple
  rank-`r` matroid on `2*r` elements with `Delta(M) > 0` satisfies
  `Delta(M) >= 2^r - 2`, with `Delta(M) = 2^r - 2` iff `M` is isomorphic to the
  wheel `W_r` and `Delta(M) = 2^r - 1` iff `M` is isomorphic to the whirl
  `Wh_r`; if `M` is simple or cosimple (`r >= 2`), `Delta(M) >= 3 * 2^(r - 2)`.
- **Conjecture 6.6 and `Wh_r`-minor detection** (`whirl_uniqueness_conjecture`,
  `has_whirl_minor_iff`): for all `r >= 3`, a rank-`r` matroid `M` on `2*r`
  elements admits bases `B_1, B_2` with `|B_1 \ B_2| = r` and
  `Delta^M_{B_1, B_2} = 2^r - 1` if and only if `M` is isomorphic to `Wh_r`,
  yielding a necessary and sufficient criterion for `Wh_r`-minors.
- **Exact sub-`2^r` dyadic spectrum and `2^r - 2` classification**
  (`dyadic_sub_two_pow_quantization`, `dyadic_sub_two_pow_attained`,
  `bcCount_eq_two_pow_sub_two_iff`): the positive values of `Delta(M) < 2^r` in
  rank `r >= 1` are precisely `{2^r - 2^k : 0 <= k < r}`, with a complete
  characterization of `Delta(M) = 2^r - 2` for all `r >= 3`.
- **Basis-pair `Delta`-spectra of wheels and whirls (Questions 6.4 and 6.5)**
  (`wheel_delta_spectrum`, `whirl_delta_spectrum`, `wheel_question_6_4_refuted`,
  `whirl_question_6_5_refuted`): proves `{2^(d - 1), 2^d - 2}` for `W_r`
  (`2 < d < r`) and `{2^(d - 1), 2^d - 1}` for `Wh_r` (`1 < d < r`), showing
  that the printed formulas in Question 6.4 (for all `r >= 4`) and Question 6.5
  (for all `r >= 3`) fail by an off-by-one shift in `d`.

## Repository Layout

- `Arxiv261139094.lean` -- complete Lean 4 formalization (36 structures and
  definitions, 27 exported theorems, zero `sorry`).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement/solution
  pair and configuration for independent kernel and `comparator` verification.
- `paper/arxiv_2611_39094.tex`, `paper/arxiv_2611_39094.pdf` -- companion AMS
  paper with line-anchored declaration tables.
- `formalization.yaml` -- Palomar v0.4 metadata record (formatted for
  <https://submit.palomar-registry.org/>).

## Building and Verification

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
```

## License

Licensed under Apache-2.0 (`LICENSE`).
