# A quadratic lower bound for affine conjunction decision lists

**Bo Cowgill**

Lean formalization prepared using Codex.

**Working paper in preparation.** The mathematical argument is available in
the [research note](research-note.md).

## Main theorem

Fix a dictionary of affine binary features

$$
     \phi_j(x)=a_j\cdot x+b_j,\qquad x\in\mathbb F_2^n.
$$

Assume the linear parts span the input space, and let $p\ne0$ be a
target parity. Let $\rho(A,p)$ be the smallest number of actual
dictionary labels whose linear parts XOR to $p$.

Consider any ordered list of conjunctions of feature literals, with a
constant Boolean output attached to each conjunction. Every input must
match a rule, and the first matching rule must return $p\cdot x$.
If the list has $L$ rules, including its final rule, then

$$
                         L\ge \frac{\rho(A,p)^2}{65536}.
$$

Equivalently the minimum rule count $D(A,p)$ is
$\Omega(\rho(A,p)^2)$.

The dictionary may have duplicated, dependent and overlapping features.
Each test can have arbitrary width, and tests can be correlated.
Correctness is on the underlying affine code. For ordinary coordinate
features, classical parity lower bounds are substantially stronger.
The theorem addresses the general dictionary model.

## Proof

Each consistent test can be reduced to an independent subset of its
own literals. A weighted subspace construction models the first-match
order and gives either a primal or a dual witness with mean squared
cost bounded by $5s$, where $s=\lfloor\sqrt L\rfloor+1$. Averaging
iterates of two real orthogonal reflections gives a bounded function in
the span of dictionary characters of word length at most $128s$.
A telescoping identity controls the approximation error of the false
inputs. On true inputs a fixed vector supplies the complementary
estimate. The total mean error is below one half.

Fourier orthogonality implies that some frequency of word length at
most $128s$ represents the target. This proves the bound. All these
steps, including literal-basis normalization, the reciprocal mean
cost estimate, witness composition, the reflection argument and
distance attainment, are checked in Lean. The proof uses classical
real linear algebra and finite Fourier analysis.

See the [novelty audit](novelty-audit.md) for comparison with the
weighted formula, span-program and polynomial-method literature.

## Formal statements

The small [Challenge.lean](Challenge.lean) defines the model and states
four versions of the lower bound. [Solution.lean](Solution.lean)
imports the proofs.

| File | Content |
| --- | --- |
| [Affine.lean](AffineDecisionLists/Affine.lean) | Affine features with arbitrary offsets, main theorem |
| [LowerBound.lean](AffineDecisionLists/LowerBound.lean) | Quadratic bounds for covering lists and lists with explicit defaults, exact XOR distance |
| [Rules.lean](AffineDecisionLists/Rules.lean) | Test bases and list witness construction |
| [Distribution.lean](AffineDecisionLists/Distribution.lean) | Reciprocal mean cost via coordinate toggles |
| [Witness.lean](AffineDecisionLists/Witness.lean) | Weighted witnesses for series and parallel subspaces |
| [Reflection.lean](AffineDecisionLists/Reflection.lean) | Orbit averaging and telescoping |
| [Approximation.lean](AffineDecisionLists/Approximation.lean) | Positive and negative error bounds and degree |
| [Fourier.lean](AffineDecisionLists/Fourier.lean) | Character multiplication and orthogonality |

The imported solution contains no theorem holes or custom axioms.
The four designated Challenge holes are the statements compared by
Comparator. This result bounds the number of rules in a particular
representation; further consequences for proof systems require an
appropriate extraction theorem.

## Local verification

The project pins Lean 4.35.0 and Mathlib revision
56a005855ea17e0b0958f73ec801ae140b0a1679.

~~~bash
lake exe cache get
lake --wfail build Solution
lake build Challenge
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env lean -DwarningAsError=true scripts/Fixtures.lean
bash scripts/verify-comparator.sh
~~~

The [verification report](verification/REPORT.md) describes the exact
local checks, external-kernel replay and preflight status. The
[controls](scripts/Fixtures.lean) include a list over dependent rows
with affine offsets, an inconsistent rule, exact dictionary distance
two, and a noncovering input example.

Licensed under [Apache-2.0](LICENSE).
