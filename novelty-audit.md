# Source and novelty audit

## Result and precise contribution

For an arbitrary fixed finite spanning dictionary of binary affine
features, every covering constant-output conjunction list computing a
nonzero target parity has at least ρ²/65536 rules. Here ρ is the
shortest XOR representation by actual linear parts. There is no
maximum test width, independence across tests, or regular-matroid
assumption. This is a length bound in the specified representation
model.

The November 6 W005 proof used fixed rank-dependent conductances in a
series-parallel network, a bound on its mean connected-side resistance,
and established quantum-query and polynomial theorems. This
standalone proof implements the same rank weighting using real
subspaces and primal/dual witnesses. A direct Cesàro average of the
two reflections, controlled by a telescoping displacement identity,
gives the approximation and permits complete Lean verification.

## Primary-source comparisons

1. **Reichardt, Reflections for quantum query algorithms (SODA 2011).**
   Section 2, equations (2.5)–(2.6), uses the fixed subspace reflection
   and an input-coordinate reflection. Lemma 3.4 bounds the spectral
   contribution of near-zero phases. These are antecedents for the
   approximation mechanism, including the use of positive and negative
   witness vectors. The present proof derives its own finite-orbit
   average estimate by telescoping and uses an input mean of squared
   witness norms. We claim no priority for the two-reflection
   construction.
   [Primary paper](https://arxiv.org/pdf/1005.1601)

2. **Jeffery and Kimmel, Quantum Algorithms for Graph Connectivity and
   Formula Evaluation (Quantum 2017).** Claim 5 gives the electrical
   series/parallel rules. Theorem 15 gives a weighted promise formula
   query bound involving maxima of primal and dual resistances, and
   Claim 17 connects the dual with exchanging series and parallel.
   The November 6 argument applied this theorem using an average
   resistance bound depending on list length. The general theorem
   does not itself give that estimate for correlated affine-list
   inputs. The Lean proof rederives every witness composition used here
   directly, without assuming Theorem 15.
   [Primary paper](https://arxiv.org/pdf/1704.00765)

3. **Beals, Buhrman, Cleve, Mosca and de Wolf, Quantum Lower Bounds by
   Polynomials (FOCS 1998; JACM 2001).** Lemmas 4.1–4.2 turn query
   amplitudes and squared norms into low-degree polynomials. Fourier
   orthogonality and this polynomial principle are established. This
   submission proves the degree filtration and squared-norm bound from
   finite linear algebra. Its contribution is the list-specific
   construction with degree controlled by rule count.
   [Primary paper](https://arxiv.org/pdf/quant-ph/9802049)

4. **Bun, Kothari and Thaler, Quantum Algorithms and Approximating
   Polynomials for Composed Functions with Shared Inputs (SODA 2019).**
   Theorems 1–2 study composition with overlapping conjunctions. The
   input-variable and outer-query-complexity parameters are distinct
   from unconstrained affine dictionary size and number of list rules.
   Section 6 and Tal's *Formula Lower Bounds via the Quantum Method*
   demonstrate that approximation followed by substitution and
   correlation is an established approach. The new calculation sought
   here is the expected weighted witness cost as a function of rule
   count alone.
   [Bun–Kothari–Thaler](https://arxiv.org/pdf/1809.02254);
   [Tal](https://www.ias.edu/sites/default/files/math/csdm/16-17/TalSTOC2017.pdf)

5. **Rossman, Shrinkage of Decision Lists and DNF Formulas (ITCS 2021).**
   The main theorem bounds expected reduction in minimum decision-list
   size under independent coordinate restrictions on a Boolean cube.
   It gives very strong parity lower bounds for ordinary coordinate
   tests. In the present model the feature vector ranges over an
   affine code, and independently restricting feature coordinates can
   destroy those dependencies. The proof here uses the uniform
   original input space and has no width bound.
   [Primary paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol185-itcs2021/LIPIcs.ITCS.2021.70/LIPIcs.ITCS.2021.70.pdf)

6. **Rossman, Subspace-Invariant AC0 Formulas.** Lemma 4.1's
   depth-two setting uses terms or clauses whose satisfied inputs
   certify the relevant output; a first-match rule need only be correct
   on its remainder after earlier rules. Theorem 1.1 makes a syntactic
   invariance assumption. The theorem in this package covers arbitrary
   first-match tests.
   [Primary paper](https://www.math.utoronto.ca/rossman/invariant.pdf)

7. **Beyersdorff, Chew and Janota, Proof Complexity of Resolution-based
   QBF Calculi (STACS 2015).** The strategy extraction and parity
   lower bounds motivating W005 concern specified proof systems and
   clause decision lists in original variables. The present theorem is
   about length of a conjunction list over an arbitrary specified
   dictionary, independent of extraction. A proof-size consequence
   would require a separate faithful extraction preserving the actual
   dictionary and charged number of rules.
   [Primary paper](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2015.76)

## Search boundary

The November 6 audit searched weighted formula evaluation, distributional
quantum queries, affine subspaces and conjunction-list lower bounds.
The December 23 refresh searched combinations of affine or parity
features, conjunction or subspace decision lists, length, Fourier
distance, span programs and query complexity. It opened the primary
papers relevant to the construction. Searches also surfaced work on
real linear-threshold decision lists, a distinct model, and work on
learning and property testing.

No matching general theorem with this actual-dictionary distance
and rule count was located. The closest methodology combines known
reflection, witness and polynomial ideas. A specialized distributional
query theorem or a different characterization of affine-code decision
lists might imply the same result. The search is focused. The
appropriate publication claim is a fully formalized general
quadratic lower bound with an elementary explicit proof. Literature
priority and the optimal growth rate remain open to expert review.

A further relevant comparison is Beyersdorff, Chew and Janota,
*Extension Variables in QBF Resolution* (2016), Theorem 3 and
Theorem 6. The former builds a linear-length extended-Q-resolution
refutation by defining prefix XORs; the latter extracts small lists
for weak extended Q-resolution. If the target XOR is itself made an
available feature, its actual-label distance drops to one. This is
consistent with the present theorem and explains why unrestricted
extension systems require separate analysis.
[Primary paper](https://cdn.aaai.org/ocs/ws/ws0197/12612-57446-1-PB.pdf)
