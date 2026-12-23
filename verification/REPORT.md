# Verification report

## Verdict

Local mathematical and mechanical preparation passed for the four designated
lower-bound statements. The pinned Solution was checked by Lean, Comparator,
con-ron and NanoDa. This is a local trusted-source export run. The full
Palomar sandboxed workflow has yet to run on a public commit.

The exact unrestricted result is

$$
        \rho(A,p)^2\le65536 L
$$

for every covering first-match conjunction decision list over the given
affine dictionary, computing nonzero parity $p$. All raw rules count.
The proof uses only the three standard Lean axioms and Mathlib.

## Proof structure

| Obligation | Checked declarations |
| --- | --- |
| Exact actual-label metric and orthogonality | DistanceAtLeast, char_add, sum_char_mul_eq_zero, correlation_zero_of_degree, xorDistance_spec, xorDistance_min |
| Basis chosen from original literals and arbitrary correlation | test_basis, independent_toggles, mean_failed_cost |
| Weighted program construction | proper_block_costs, pos_series, neg_parallel, list_program |
| Real reflection and telescoping argument | positive_witness_bound, negative_witness_bound, averageOrbit_displacement |
| Error and degree estimates | approx_positive_error, approx_negative_error, approx_degree |
| Global proof | distance_bound_of_program, quadratic_lower_bound, covering_quadratic_lower_bound |
| Spanning and offsets | exists_word_of_mem_span, spanning_quadratic_lower_bound, absorbOffset_eval, affine_quadratic_lower_bound |

The definitions and all theorem statements use the actual dictionary labels.
The program for a raw list normalizes a test only using its own literals.
The length bound has no rule-width or inter-rule independence hypothesis.
There is no reliance on a conjecture about strong systems, an empirical
lower bound or a game-value calculation.

## Reproduction and results

- Solution build completed with warnings treated as errors. Eight proof
  modules and the Solution wrapper compiled successfully.
- The Challenge compiled with exactly four intentional theorem holes. It
  imports only Mathlib. The Solution has no holes.
- The [axiom audit](axioms.txt) checks the four results and seven key
  supporting lemmas. The complete transitive proof for each selected result
  uses only propext, Classical.choice and Quot.sound.
- The [fixture source](../scripts/Fixtures.lean) compiled with warnings as
  errors. It proves exact parity on all two-bit inputs, with an inconsistent
  earlier rule, a duplicate linear row and arbitrary affine offsets.
  It also proves exact distance two and checks uncovered evaluation returns
  none.
- [Comparator](comparator.txt) accepted all four exact Challenge/Solution
  theorem statements. con-ron verified 29,091 exported declarations.
  NanoDa and Lean also accepted. The accepted final replay exited successfully. The local source export uses the installed
  trusted toolchain, without Linux bubblewrap. Both full preflight and
  hosted intake remain a separate future step.
- A first local comparison was rejected because structurally identical-looking
  definitions had different universe parameter names, generated match
  auxiliaries and proof arguments. The final proof uses explicit consistent
  universe parameters, first-match folds and the natural infimum of possible
  XOR word lengths. The Challenge presents those exact definitions. Both
  distance attainment and minimality are proved. No hypothesis or bound was
  weakened and no check or permitted axiom list was changed.
- The [metadata check](metadata-schema.txt) passed the previously retrieved
  v0.4 schema and arXiv/MSC taxonomies, checked every selected declaration
  record, and matched each recorded axiom set to the audit output.
- The final Challenge has 96 physical lines and 3,414 bytes. The longest
  proof file has 366 lines. These are within the source limits in the
  2026-12-23 Palomar agent protocol. The Solution export is approximately
  150 MiB, and the local accepted Comparator run took about 32 seconds
  in the timed replay. Hosted memory and time availability must be
  confirmed with Palomar's exact public-commit preflight.

See environment.txt and verified-proof.sha256 for the toolchain and
source bindings. The project and taxonomies are checked locally; the
review metadata records author review. Bo Cowgill confirmed his review of
this standalone result and his responsibility as author and maintainer.
Full hosted preflight and Palomar intake are separate steps.
