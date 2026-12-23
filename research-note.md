# A quadratic lower bound for affine conjunction decision lists

## Claim

Let $A=(a_j,b_j)_{j\in J}$ be a finite dictionary of affine Boolean
features on $X=\mathbb F_2^n$, whose linear parts span
$\mathbb F_2^n$. Let $p\ne0$ and let $\rho$ be the minimum
number of actual dictionary labels whose linear parts sum to $p$.
A rule is a conjunction of literals in the dictionary followed by a
constant output. Count every rule, including the final default. For any
covering first-match list of length $L$ computing $p\cdot x$,
$$
 L\ge \rho^2/65536.
$$
The constant here is conservative. The proof requires no bound on
rule width, regularity hypothesis or independence across tests.

## Proof

Remove inconsistent tests and truncate at a tautology, or make the
last test a default. In each consistent proper test keep an independent
basis of its actual linear parts. Consistency implies all removed
equations. The number $K_i$ of false retained literals has the binomial
distribution $\operatorname{Bin}(r_i,1/2)$, with rank $r_i>0$.
Put $s=\lfloor\sqrt L\rfloor+1\ge1$. Then $L\le s^2\le4L$.

### Weighted subspaces

For a set of occurrence coordinates $E$, use a fixed real subspace
$S\subseteq\mathbb R\oplus\mathbb R^E$, with first coordinate
called the flow. Each input specifies which leaves are available.
A positive witness is $(1,w)\in S$, with $w$ supported on available
leaves. A negative witness is $(1,u)\in S^\perp$, with $u$
supported on unavailable leaves. Their costs are $\|w\|^2$ and
$\|u\|^2$, respectively.

For an AND of two disjoint programs use the subspace defined by
$(I,w_1)\in S_1,(I,w_2)\in S_2$. For an OR use the subspace of
$(I,w_1,w_2)$ for which $I=I_1+I_2$ and
$(I_j,w_j)\in S_j$. In the AND, positive witness costs add and a
negative witness can use either false child alone. In the OR, negative
costs add and a positive witness can use either true child alone.
For the AND negative claim, the chosen child's orthogonality gives
$I+\langle u_j,w_j\rangle=0$ for every vector in the composed
subspace. For the OR negative claim add both identities and use
$I=I_1+I_2$. These constructions give actual witnesses.

For the label-one rule $T_i$, use an AND of its $r$ literal bits
with subspace $w_j=I\sqrt{s/r}$. If it is true, take every
$w_j=\sqrt{s/r}$ with cost $s$. Otherwise take
$u_j=-\sqrt{r/s}/K$ on the $K$ false literals and zero elsewhere.
This gives a negative witness with cost $r/(sK)$.
For the label-zero attachment use an OR of the negated literals with
subspace $I=\sqrt{s/r}\sum_j w_j$.
When $K>0$, take $w_j=\sqrt{r/s}/K$ on the available leaves
and zero elsewhere, of cost $r/(sK)$.
When $K=0$, the negative witness has every $u_j=-\sqrt{s/r}$
with cost $s$.
For the default use one leaf with $w=I$, available iff the default
is one, with cost one for either polarity.

Compose the rule blocks from the end of the list.
A label-one attachment is $T_i\vee F_{i+1}$; a label-zero
attachment is $(\neg T_i)\wedge F_{i+1}$.
Following first match yields the witness for the answer of cost
$$
 W(x)\le s+\frac1s\sum_i r_i\mathbf1_{K_i>0}/K_i.
$$
For a failed rule with the same label as the answer skip its
attachment; with opposite label add its failed-block cost. A triggered
rule contributes cost $s$. A default costs one. Define the failed-block cost to be zero at $K_i=0$.
For a proper test of rank $r$, the independent linear parts admit
translations of the uniform input cube that flip exactly one chosen
literal. Flipping each true literal $j$ changes the false count
from $K$ to $K+1$. By this measure-preserving bijection,
$$
\mathbb E\frac{r-K}{K+1}
=\sum_j\mathbb E\frac{\mathbf1_{\text{literal }j\text{ true}}}{K+1}
=\sum_j\mathbb E\frac{\mathbf1_{\text{literal }j\text{ false}}}{K}
=\Pr(K>0).
$$
Every summand at $K=0$ with denominator $K$ is defined as zero.
Since $K/(K+1)\le1$, this implies
$$
 \mathbb E\frac r{K+1}\le2,\qquad
 \mathbb E\left[r\mathbf1_{K>0}/K\right]\le4.
$$
Thus $\mathbb EW\le5s$, including the default. No conditioning on
which rule triggers is performed. In the formal construction $W$
is an energy envelope obtained by adding all failed-block costs to
$s$, so it bounds the cost of either witness for the list's answer.

### Reflection averaging

In the fixed subspace scale the flow coordinate by
$\alpha=\sqrt{64s}$. Write the resulting subspace as $S'$.
Let $P$ be its orthogonal projection and $Q_x$ the coordinate
projection retaining the flow and exactly the available leaves.
Write $e$ for the unit flow vector,
$U_x=(2Q_x-I)(2P-I)$, and
$m_x=T^{-1}\sum_{k=0}^{T-1}U_x^ke$, with $T=64s$.
Both factors preserve Euclidean norm. Set $F(x)=\|m_x\|^2$.
Hence $0\le F(x)\le1$.

On a positive input the vector $v=(\alpha,w)$ lies in both
projection ranges. It is fixed by $U_x$ and $U_x^{-1}$.
Therefore $\langle v,m_x\rangle=\alpha$.
Cauchy–Schwarz gives
$$
 1-F(x)\le W(x)/\alpha^2.
$$
On a negative input let $v=(1/\alpha,u)\in(S')^\perp$.
Then $Q_xv=e/\alpha$, so
$$
 (I-U_x)v=2Q_xv=2e/\alpha.
$$
The sum telescopes,
$m_x=(\alpha/(2T))(v-U_x^Tv)$, giving
$$
 F(x)\le (1+\alpha^2W(x))/T^2.
$$
Averaging both bounds with the actual output bit $f(x)$ gives
$\mathbb E|F-f|\le5/64+1/4096<1/2$. Therefore
$\mathbb E[(2f-1)(2F-1)]>0$.

The fixed projection $P$ has constant matrix entries. Each diagonal
entry of $Q_x$ is the constant one or a literal of one actual
feature (possibly negated; the default is constant). Thus each
coordinate of $U_x^ke$ is a polynomial of degree at most $k$
in the actual feature bits. $F$ has degree at most $2(T-1)$.
Every such polynomial of degree below $\rho$ is orthogonal to
the nonzero target sign: expand each literal as a constant plus a
multiple of the sign of its actual linear part, multiply characters
by XOR, and use uniform orthogonality of distinct characters.
Positive correlation implies $\rho\le 2T=128s\le256\sqrt L$.
Square the last inequality.

The development uses finite-dimensional real linear algebra and
elementary finite Fourier analysis. The two-reflection construction and
the polynomial method have established antecedents. The telescoping
identity supplies the needed direct estimate, without an external
quantum-query theorem. See the [novelty audit](novelty-audit.md) for
precise source comparisons.

## Statement correspondence

The Lean type Bits n is Fin n → ZMod 2. A literal specifies one label
and a required affine value. The function evaluateAffinePartial returns
the first matching output, or none. The theorem assumes that the result
is the target bit for every input. The dictionary is fixed before
these inputs are quantified. An indexed dictionary may even contain
duplicate rows. The distance is the natural infimum of the lengths of
all words in the actual label type whose rows sum to the target.
Spanning ensures this set is nonempty, and the lemmas xorDistance_spec
and xorDistance_min establish attainment and minimality. Repeated
labels can be removed in pairs in characteristic two. Thus the
minimum agrees with the shortest subset representation. The
cardinality of a rule's test is unrestricted. Repeated literals in a
conjunction may be collapsed to a finite set without changing
satisfaction or the number of rules.

The Lean degree space is the span of characters represented by words
of bounded length. Matrix-coordinate linearity gives the same degree
bound as expanding a polynomial in the original features. The
orthogonality lemma is proved by finite input translation. The main
proof uses unnormalized finite sums throughout, which are equivalent
to uniform expectations because the input cube is nonempty.

There is a covering list whenever the target has an actual-label XOR
representation. Enumerate the Boolean patterns of the finitely many
features in one such representation, with a conjunction testing each
pattern and the required constant parity as its output. Consequently
the minimum list length exists under the spanning hypothesis, and the
universal lower bound applies to that minimum.

The statement includes the ordinary coordinate dictionary as a
special case, but stronger classical parity results apply to that
case. Its scope is arbitrary correlated binary affine dictionaries
with the distance measured using only their actual labels.
