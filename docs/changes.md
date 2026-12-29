# Proof changes and limits

## Reference version

The [v1 PDF](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/e9598d3fb625b39c2ea6d4024258ad59bbf65a82/publications/collisions.pdf) has SHA-256 `28cf6b2209eedacd52b6458bd3e82ae56ff2620d95e1b2f27c6fa10db76a0ccb`. The accompanying Lean 4.35.0 checks have been moved to the Lean 4.37.1 module system. Attribution and licensing are recorded in [NOTICE](../NOTICE).

## Reading the comparison

The [statement table](statements.md) distinguishes the original results from stronger conclusions. For a compact review of scope, start with the following points. Detailed arguments appear below.

- **Theorem 1.1 and Corollary 1.2.** The power of the density in the count of equal labels is sharp. The supremum of the possible exceptional exponents in the arc bound is δ/2 when 0 < δ < ε < 1/20. Whether it is attained in the original positive intervals remains open. See [the density example](../MixedCube/ExampleSharp.lean) and [the arc examples](../MixedCube/ArcSharpness.lean).
- **Theorem 1.3.** For small conductors, the paper uses the short interval theorem of Perelli, Pintz and Salerno via [the result for classes of small height](https://doi.org/10.5281/zenodo.25700054). The Lean proof uses a proved nonvanishing theorem and gives a power saving. The [dependency audit](verification.md) identifies precisely which targets use it. Corollary 1.4 is independent of this input.
- **Lemma 8.1.** There is an attribution issue in §§1 and 8 of the first edition. [Runbo Li, Lemma 4.3](https://hexagonmath.org/2612.09014v1) prescribes one direction and bounds the remaining multiplicity. Fixing both directions uses the divisor argument once for each, as in [Cubic, Lemma 8.1](https://doi.org/10.5281/zenodo.25699099). This distinction matters for the history of the argument. The multiplicity bound here has a [direct Lean proof](../MixedCube/FixedRows.lean).
- **Comparison with other work.** [Dai and Li, Theorem 1.1](https://hexagonmath.org/2612.10483v1) allow a common short list of fractions with numerators that may exceed X. Writing $d=10^{-26}$, the stated theorem allows at most $X^d$ fractions with $1\le |a|\le X^{1+d}$, $1\le b\le X^d$, and lifts with $e\le (\log X)^B$ for fixed $B$. Theorem 1.3 here allows all fractions of sufficiently small power height and lifts of small power size. In the common range, the fractions of height at most $X^h$ fit on a list of length $X^d$ whenever $0<2h<d$, since their number is $O(X^{2h})$. This overlap gives no comparison for all numerators or at all levels.

The last two points include a reading of the cited papers. The kernel checks the stated Lean propositions. It cannot certify attributions or comparisons of bibliographic scope.

## Lemma 2.2 · Counting by divisors

The proof in the paper estimates square roots separately at each prime power. The [finite proof](../MixedCube/QuadraticFibres.lean) instead fixes a root $z$ in each nonempty fibre of $a x(x-t)=c$ modulo $q$. Factor the difference as $(x-z)(x+z-t)$. Assign to $x$ a divisor $d$ of $q$ such that $d$ divides the first factor and $q/d$ divides the second.

For a fixed $d$ the solutions lie in one class modulo $\operatorname{lcm}(d,q/d)$. This modulus is a multiple of $q_*$, since its square is divisible by $q$. Thus a single fibre occupies at most $\tau(q)$ classes modulo $q_*$. Write $g=\gcd(d,q/d)$. The same two divisibilities imply $g^2\mid a t^2+4c$. For the lifts of the residues in an arc of length $U$, at most $1+4qU/g^2$ values of $c$ occur in this branch. There are at most $2g$ choices for $x$ per value in an interval of diameter $q$. Since $g^2\mid q$, the resulting bound is

$$\tau(q)\bigl(2\sqrt q+8qU\bigr).$$

This also covers $q=1$, powers of two, zero-length arcs and closed arcs crossing zero. It makes both losses explicit, with no change to the hypotheses or the asymptotic conclusion.

## Lemma 2.1 · Counting short multiples directly

Write $D=1/\lambda$, $K=M/(100D^2)$ and let $n_h$ count the representations of a nonzero difference. For $n_h\ge K$, the first linear test gives $r_h\le 2048M/n_h$ with $\|2r_h h\alpha\|\le48 E/n_h$. Retain **all** the integers $2r_h h j$ for $1\le j\le n_h/K$. Their absolute values are at most $10^7D^2M$ and their errors are at most $48 E/K$. Given the integer, $h$ must be a signed divisor and $j$ is then unique. This counts the multiplicities in one sum and eliminates the dyadic selection.

Suppose $T\ge1$ dominates $\tau$ through $X^{20}$, $M\le X$, $10^{16}TD^2\le M$ and $10^7D^2E\le1$. The second linear test yields a reduced $a/Q$ with $Q\le10^{11}TD^2$ and $M^2|Q\alpha-a|\le120000TD^2E$. These numerical constants are sufficient and have not been optimized. The finite statement allows signed inputs with $|z|\le4M$. The asymptotic statement specializes it to the domain in the article.

## Lemma 2.3 · Selecting the opening edges

The initial marking can be done at all real scales at once. In one column pick the leftmost bad starting point and a witnessing forward interval. Discard its starting point and every bad point it covers. Continue from the remaining points. The resulting intervals have disjoint interiors and total length at most $9M$. This gives the required density at every later choice of length, with no union over scales.

For the third neighbour write $t_r$ for the gap to the next neighbour and $y$ for a later one. At fixed $y$ the intervals $(y-r-t_r,y-r]$ are disjoint. Thus the sum of $t_r/(y-r)$ over $r<y$ is at most $1+\log(8M)$. Discarding large row sums leaves enough long extensions in a single window $W=M/(T^3R^3)$. This replaces the quartile selection and the block endpoints. The output pair still consists of consecutive neighbours in the original graph.

## Lemma 2.3 · Real lifts and the intercept

The finite version assumes error at most $4/N$ and allows signed vertices on both sides. A linear level common to the entire triple gives the exact affine lift. Subtracting the affine identities at two different points bounds the oscillation of the residual polynomial. Two applications of the arc estimate then control the intercept. The monotonicity step uses the factorization of a difference of quadratics, so it only needs inequalities at the sampled points.

The split between the two branches is $M=T^{20}R^6$. The parameter $T$ pays for fixed constants, the harmonic sum and divisor counts. The common rational slope, the grid approximation and the exact product congruence all hold on the original selected edges. On every subset $U$ of a pair's row containing at least $2T$ points, two points have separation at least $|U|\sqrt{Q}/(4T)$.

## Lemma 2.3 · Displacement and reduction

Let $G=tQ|\beta|$. Choose the forward length $V=M/(1+T^5R^3G)$, using the all-length density estimate. The harmonic sum now produces a positive displacement $\ell$ with at least $WV/\ell$ common neighbours. After the linear test, [SmallPerturbation](../MixedCube/SmallPerturbation.lean) removes the integer error exactly and compares two reciprocal values by clearing their denominators. The resulting bound is $NG\le T^8R^6$. The statement uses $A=T^6R^5$, $B=T^{10}R^6$ and a common denominator bound $T^6R^4$ when $M\le R^9$. Taking $T$ to be an arbitrarily small power of $X$ gives the published exponents. The formalized argument for the small branch even gives a common product fraction for $M\le T^{64}R^9$.

No grid assumption on the right labels is needed through this lemma. The integer grid in Theorem 1.1 enters the path count later.

## Lemma 3.1 · A single positive kernel

Use the sum
$$
H_p(z)=\sum_{t=1}^p t^{-2}\left|\sum_{j=0}^{t-1}e(jz)\right|^2.
$$
For $V\le p$ and $6V|z|\le1$ it satisfies $V\le8H_p(z)$. Each cosine coefficient lies between zero and $2(1+\log p)$. This lets all the arc widths enter a single positive sum.

For each $k$ one may include every translate $y/(Dk)$, with $0\le y<Dk$. This includes the lifts of the two unit residues. After the transform only $Dk\mid u$ survives. At $u\ne0$ the multiplicity is bounded by the ordinary divisor function of $u$. This avoids the estimate for weighted Ramanujan sums and preserves both choices of the Weil majorant. The equality tests and both Parseval arguments apply also when $p$ is composite.

## Lemma 3.1 · Counting the possible values of D

Here is a finite alternative to the Euler product. If $D\mid d^i$ and $j\ge1$, divide every prime exponent of $D$ by $j$ with remainder. This gives $D=ab^j$ with $a\mid d^j$. Thus the number of such $D\le X$ is at most $\tau(d^j)X^{1/j}$. For any fixed positive loss choose $j$ sufficiently large and apply the ordinary divisor bound to $d^j$. The argument is uniform for $d\le X$.

For a fixed difference of fractions, the residue count retains $2\tau(d)\sqrt{d\gcd(v,d)}$. Comparing any two solutions cancels two units and gives a monic quadratic test modulo $d/\gcd(v,d)$, so there is no need to identify the gcd of the leading coefficient separately.

## Lemma 3.1 · One spacing argument

For two right vertices use $I=1+N|\beta h|/M$ and $J=1+N|\beta|$. The difference condition on both edges gives $|h|\le M$, hence $I\le J$. The reciprocal difference argument already used in Section 2 gives span at most $129M/I$ for a fixed rational difference. No differentiation is needed.

Write $k$ for the reduced denominator after multiplication by $P=dD$. The two edge budgets give $P^2 k\le A^2$ and $JP^2 k\le BA$. For two distinct differences, the denominators $k,k'$ thus satisfy $JP^4kk'\le BA^3$. Their spacing is at least $1/(Pkk')\ge JP^3/(BA^3)$. This gives the required count in one interval, with no division into ranges of $k$ or $I$.

## Theorem 1.1 · A larger signed box

All vertices may lie in $[-4M,4M]$ as long as $M<s-r\le2M$. The permitted circle error is $4/N$. With $X=MN$ and $R=1/\rho$ the proof gives the stated $\rho^2M^2/X^\delta$ bound for every $\delta>0$. This allows the two sides to be exchanged by the single reflection $(r,s)\mapsto(-s,-r)$.

## Corollary 1.2 · More flexibility in the exceptional exponent

For every $0<\gamma<\min(\varepsilon,\delta/2)$ the same $4X^\delta/\rho^2$ arcs per side, each of length $1/X$, suffice with at most $2X^{-\gamma}\rho M^2$ exceptional edges. Thus one may take $\delta/3$ in place of $\delta/4$ under the published assumptions. The result also applies to a graph with fewer than $\rho M^2$ edges. The density parameter still has to satisfy the two lower bounds of Theorem 1.1.

Round just the side being covered. The new edge error grows by at most $1/N$, so the original error can be as large as $3/N$. Retain cells with at least $3X^{-\delta}\rho^2M$ vertices. If the light cells had more than $X^{-\gamma}\rho M^2$ incident edges, Theorem 1.1 with density parameter $X^{-\gamma}\rho$ and loss exponent $(\delta-2\gamma)/2$ would contradict the upper bound $36X^{-\delta}\rho^2M^2$ for the equal pairs. The reflected graph gives the other cover, without splitting the vertices into blocks.

## Corollary 1.2 · The best exponent and the signed endpoint

In the range $0<\delta<\varepsilon<1/20$, the supremum of the possible exceptional exponents in the original positive box is $\delta/2$. The [upper estimate](../MixedCube/Covers.lean) works for every smaller positive exponent. The [examples](../MixedCube/ArcSharpness.lean) below exclude every larger exponent, even with arbitrary fixed constants. For the larger signed box the endpoint itself fails with the two constants in the upper estimate. The examples do not decide the endpoint for the original box.

### One construction in both boxes

Take positive integers $t,B$, set $H=2t^2B$, $M=2H$, and place left and right intervals of length $H$ with origins $o$ and $o+3H$. In each block $b$ write

$$r=o+bH+i,\qquad s=o+(b+3)H+j,\qquad 0\le i,j<H.$$

All differences satisfy $M<s-r<2M$. Use $n$ full blocks $0\le b<n$. In the last block $b=n$ use the same rule on the first half, and join every left vertex of the second half to every right vertex of the second half with zero labels. This complete square supplies $M^2/16$ edges.

On the other pieces use the edges $i\equiv j\pmod t$ and the labels

$$f(r)=\frac{i}{t^2}+\frac{b}{13t^2},\qquad
g(s)=\frac{j\bmod t^2}{t^2}+\frac{b}{13t^2}.$$

Both $s-r$ and $j\bmod t^2-i$ are divisible by $t$. Thus the circle error is zero with shift zero. The [encoding](../MixedCube/ArcCodes.lean) uses $a=j\bmod t^2$. The repetitions are given by $i=(a\bmod t)+tu$, $j=a+t^2v$, so there are $4tB^2$ edges of each right label in a full block and $tB^2$ in the half block. The number of sparse edges is $(4n+1)t^3B^2$.

For $n\le12$ the codes $(b,a)$ have different values on the circle. When $13t^2<X$, a closed arc of length $1/X$ [meets at most one code](../MixedCube/ArcSeparated.lean), even across zero. The labels also belong to a [common grid](../MixedCube/ArcLifts.lean) of denominator $13t^2\lceil X/(13t^2)\rceil\in[X,2X]$. Hence $K$ arcs on the right [miss at least](../MixedCube/ArcMissed.lean)

$$(4n+1)t^3B^2-4KtB^2$$

edges. The complete square can only increase the number missed.

### Choice of scales

Fix $\rho=1/16$, $0<u<1/20$ and take $t=\lceil16X^u\rceil$, $B=\lceil X^{1/4}\rceil$, $N=X/M$. Then $X^{1/4}\le M\ll X^{7/20}$, so $M\le N$ for large $X$. For every fixed $\varepsilon<1/20$ the density threshold tends to zero. The [scale estimates](../MixedCube/ArcPeriods.lean) hold for every sufficiently large real $X$.

**Positive box.** Take $o=1$ and $n=1$. The vertices lie in the two intervals in Theorem 1.1. For $0\le\delta<1/10$ and $2\gamma>\delta$, choose $\delta/2<u<\min(\gamma,1/20)$. For any fixed $C>0$ the budget $K\le C X^\delta/\rho^2$ is $o(t^2)$. The missed count is at least $(5-o(1))t^3B^2$, whereas $C X^{-\gamma}\rho M^2=o(t^3B^2)$. Using the larger of two fixed constants covers unequal constants.

**Signed box.** Take $o=-8H$, $n=12$ and $u=\gamma$. The vertices have absolute value at most $4M$. At $\delta=2\gamma$ the budget $4X^\delta/\rho^2$ is at most $4t^2$. At least $33t^3B^2$ edges remain uncovered. Dividing by $X^{-\gamma}\rho M^2$ gives a lower bound $33X^\gamma/t$ tending to $33/16$. This rules out every fixed exceptional constant strictly below $33/16$, in particular two. No optimality claim is made for $33/16$.

The freedom to use a signed box matters for the last argument. The positive example proves sharpness of the exponent, with a different choice of scales. The proofs use only the right cover, so allowing an additional left cover cannot repair the obstruction.

## Proposition 4.2 · Exchanging the differences in physical space

After the first Cauchy inequality change the variable $h$ to $y=h+mn$. Apply Cauchy directly to the sum over $m,k,y$ of the multiplicative derivative times the remaining sum in $n$. On opening the latter square at $n+v,n$, set $h=y-m(n+v)$. The two shifted frequency labels now occur at $h$ and $h+mv$, and the product of the four coefficients is symmetric in $k,v$. This recovers the required square directly. The two intermediate Fourier transforms in the exchange are unnecessary.

For each $v$, repeatedly take the largest remaining squared value and delete the points within $1/N$ of it on the circle. Each deleted set costs at most the maximum arc occupancy times its selected value. The selected frequencies are separated and have common period $p$, so the finite additive large sieve gives the arc estimate. This avoids differentiating the trigonometric polynomial. The explicit estimate for the unnormalised sum of squares is $120N^2$ times the maximum arc occupancy.

## Proposition 4.2 · Direct summation over all graphs

Write $R$ for a reciprocal density threshold, $E$ for the number of edges and $D$ for the number of ordered collisions at distinct right vertices. Every graph satisfies $E\le M^2/R+24T^{14}RD$. Indeed, if $E>M^2/R$, apply the finite version of Theorem 1.1 at $A=\max(1,M^2/E)\le R$. Then $M^2/(T^{14}A^2)\le D$ and $E\le24M^2/A$. This linear inequality sums over all graphs directly. Each fixed pair of rows has at most $24MT$ preimages for nonzero steps, by counting signed divisors of the unique short integer product. The proof permits composite periods throughout $4000X\le p\le8000X$.

## Lemma 5.3 · An elementary proof of the periodic character estimate

Write $\nu=\max|\widehat f|$ for a function of modulus at most one on $\mathbb Z/q$ satisfying $f(xy)=f(x)f(y)$. The proof gives
$$
 \|f\|_{U^3}^8\le 4\tau(q)^3\nu^2 .
$$
For the primitive character this gives the needed $q^{-1/8}$ up to a divisor loss. The divisor factor is larger than in Lemma 4.2 of [the cited paper](https://doi.org/10.5281/zenodo.25699099). The new proof treats the full ring at once, including even $q$.

Let $a(x)$ count the annihilator of $x$. Its average is at most $\tau(q)$. Replacing $h$ by $-h$ preserves the absolute value of the square average with steps $h,k$. It exchanges $a(k+h)$ and $a(k-h)$. At cost two in the eighth moment retain only $a(k+h)\le a(k-h)$.

Fix $d=k-h$. Set $r(z)=z(z+d)$ and $K(t)=\#\{z:r(z)=t\}$. For a retained $h$, $K(r(h))\le\tau(q)a(d)$. Indeed, put $u=z-h$ and $b=2h+d$. The equation is $u(u+b)=0$. Split by $l\mid q$, $l\mid u$, $q/l\mid u+b$. Within one piece, two choices $u,v$ satisfy $u(v+b)=v(u+b)=0$, so $b(u-v)=0$. This gives the bound.

For fixed $u$, the equation $u(2h+u+d)=0$ has at most $a(2u)\le2a(u)$ solutions in $h$. Thus $\mathbb E_tK(t)^2\le2\tau(q)$ uniformly in $d$. The square average is $A(r(h))$, where $A(t)=\mathbb E_z f(r(z)-t)\overline{f(r(z))}$. Parseval gives $\mathbb E_t |A(t)|^2\le\nu^2\mathbb E_t K(t)^2$. Multiply by the retained multiplicity, average over $d$, and include the factor two for the sign choice.

## Lemma 5.2 · Use a discrete trace estimate in place of differentiating the error

For a real frequency $\xi$ take $D=B$ if there is no integer $0<k<B$ with $\|k\xi\|_{\mathbb T}\le B/X$. Otherwise reduce the corresponding fraction and take $D$ to be its denominator. Uniqueness inside $1/(4\lfloor B\rfloor^2)$ gives $\|j\xi\|_{\mathbb T}>D/X$ for $0<j<D$. A cell of width at most $1/(4N)$ contains at most $2M/D$ of the points $m\xi$. If the closest index gap $g$ is shorter than $D$, the determinant identity bounds the cell diameter in index space by $gM/D$. This proves the claimed occupancy in either case.

Let $P$ be a weight on the product interval with $|P|\le A$ and $|P(y+1)-P(y)|\le K/X$. Put $u(i,j)=\sum_m a_m P(mi)e(-\xi mj)$. The cell estimate and the additive large sieve imply
$$
 \sum_j |u(i,j)|^2\ll M^2N A^2/D,\qquad
 \sum_j |u(i+1,j)-u(i,j)|^2\ll M^2N (2K/N)^2/D .
$$
Telescope $|u(i,j)|^2$ down to $i=j$ and apply Cauchy. The resulting bound on the weighted bilinear sum is $O(X\sqrt{(A^2+KA)/D})$.

On the central arc use Poisson summation at the displaced frequency for the *linearized* kernel. Its response is exactly one because of the plateau. The linearization error is $O(k/B)$ in supremum norm, and its first difference is $O(1/X)$ by the separate bound on the exact response. Taking $D=k$ gives $O(X/\sqrt B)$ directly. In the complementary case take $D=B$ and $A,K=O(1)$. For the distant fractions a single difference suffices after retaining the factor $1/k^2$ from $T_k^2$. The proofs allow $B^6\le X$ and $B\le M\le N$.

## Lemma 5.2 · Obtain the second uniformity estimate independently of Lemma 5.1

Sample the transform at the $p$ grid points. The weight used for the central discrepancy can depend on the sampled frequency. Partial summation costs one terminal prefix and $O(1/X)$ times the sum over all prefixes. Each has normalized second counting norm bounded by the maximum divisor count. On the distant arcs of a fraction $a/k$, the discrete response is bounded using
$$
 \frac{1}{1+B^2\|\xi-a/k\|_{\mathbb T}}.
$$
This envelope has second counting norm at most $4\sqrt{p/B^2}$. The factor multiplying it in the unnormalized transform is $O(B^4/k^2)$. After division by $p$ the product is $O(1/k^2)$ since $B^6\le p$. The loss after summing over the fractions is logarithmic. This proves a second moment bound for the full discrepancy. Combining it with the pointwise Fourier estimate gives the $U^2$ estimate.

## Lemma 5.1 · The long polynomial needs only one application of the hybrid sieve

Use the common interval $|t|\le100B/r$ for all primitive characters of conductor $d\le B/r$ on the long side. Since $B^6\le X$ and $N\ge\sqrt X$, the hybrid cost satisfies $(B/r)^2(100B/r)\le100N/l_2$ for every $l_2\mid r$. This removes the dyadic split in the conductor. On the short side use one conductor at a time and test the mass against a vector of second norm at most one. For the small box the common bound $R^3\le M$ suffices for both sides, with any independent choice of the window scale at each conductor.

## Lemma 5.3 · Exact agreement of the retained coefficients

Take the characteristic function of $r^2d(1+|t|)\le R$ and set the cutoff factor to one there in the definition of $H_R$. This gives a definition without $B$ or $\Phi$. The identity in Lean assumes only that the full window covers this set with a factor four to spare. Both $T_k=100B/k$ with $R^2\le B$ and the constant length $100R$ meet that condition.

## Lemmas 5.1 and 5.3 · Shared denominators

The statements used from §4 of *Cubic* about repeated prime powers and their summation are proved here. Given a zero sum of frequencies, the additive order of any one divides the least common multiple of the other orders. Every prime power in a given face therefore appears at least twice there. Two distinct vertices carrying the power differ in some coordinate. Each of the two opposite faces at that coordinate contains at least two such vertices. This proves the fourfold occurrence without a field-rank calculation.

Removing one factor of a prime from every position containing it preserves the occurrence condition. This yields a direct induction on the sum of the denominators. In the reverse direction inserting the prime changes just one variable indexed by a subset. When Hölder is applied in that variable, summing over the product of two integers costs at most the ordinary divisor bound in each counting moment. The proof gives an explicit common bound for both exponents, with no squarefreeness restriction.

## Lemmas 5.1 and 5.3 · Keep the real phases on the original cyclic group

Compare a product of samples with the product of two independent averages. The smooth factors stay on the original group and the periodic factors live on a common period. Any surviving cube lifts because one corner plus at most three copies of the base point is a sum of at most four short representatives. Every such sum is less than $p$. For a balanced tuple of Fourier frequencies the two expressions agree identically.

Otherwise translate just the vertices of a face with nonzero frequency by one. Its additive order is at most $B^4$. On the diagonal shift all four positions. For a profile with additive mass at most $B$, the full expansion then costs at most $B^b$ for $b$ positions. The smooth factor at height $|t|\le100B$ has differences of order $j$ bounded by $C_j(101B/X)^j$. The zero interval at the left endpoint handles wraparound for every shift used. For $b\le8$, $B^6\le X$ and $X>136$, 68 differences give an error at most a fixed constant times $X^{-10}$. The general inequality lets the number of differences vary. No Poisson summation in the four geometric variables is required.

## Lemma 5.1 · A common progression inside the period

For $l\mid r$, leave the divisibility condition in the periodic function $1_{l\mid x}\psi(x/l)$. At every nonzero Fourier coefficient of this function, multiplying the frequency by $l$ gives exact order $d$. This remains true on passing to a common multiple of the periods. The zero sum at the four positions therefore forces repeated prime powers of the conductors. The first absolute moment on the period supplies the factor $1/l$ and all four real weights remain at the scale $X$. This also accounts for shared prime factors of $l$ and $d$.

## Lemma 5.3 · Normalization before summing

On a common period the eighth power of the $U^3$ norm of the profile is at most $4\tau(r)^8\tau(d)^3/d$. The factors from dilation and the Gauss coefficient combine as $(l/r)^4\le1$ for each $l\mid r$. Divide each discarded profile by $r^{1/4}$, putting that factor into the integral weight. The product of its eighth power and the corresponding real eighth power now admits a single bound proportional to $1/R$ across all denominators. This permits testing the mixtures one position at a time.

## Lemma 5.3 · Compare the smooth models separately with the short model

Each of the two high portions satisfies the target decay on its own. The comparison of the two smooth models follows by the triangle inequality. These estimates are uniform for every $R\ge1$ with $R^2\le B$ and $R^3\le M$.

## Lemma 5.3 · A difference estimate for the actual smooth summands

For $G(x)=e(\nu x/q)F(x)$ take $G(x+1)-e(\nu/q)G(x)$. The value $F(0)=0$ handles the cyclic boundary even when $q$ does not divide $p$. With $T=1+|t|$, Parseval bounds the two square sums for $G$ and this difference by $C^2$ and $(CT/X)^2$, respectively. Cauchy–Schwarz against $T/(T+p\|\xi/p-\nu/q\|)$ gives Fourier mass at most $40000 C\sqrt T$. This avoids the derivative test and the logarithmic loss for the smooth factors actually used here. The argument requires the stated difference bound. It makes no claim about cutting an individual term at arbitrary endpoints.

## Theorem 4.1 · Upper bounds on a cyclic group

The argument extends to any cyclic group of order $p$ with $4000X\le p\le8000X$. For the short model $G$, the autocorrelation of $|\widehat G|$ controls all Fourier transforms of its first multiplicative differences simultaneously. The sum of this majorant is $\|\widehat G\|_1^2$. The envelope inequality in the Complements library gives the required insertion estimate directly. This proves it for any $G$ in one step and includes each individual wave as a special case.

## Theorem 4.1 · A single witness and an explicit lower constant

Choose any nonprincipal character on a prime $2R<q\le4R$ and take both sequences equal to the inverse character. The proof only needs multiplicativity, vanishing mean and the unit condition. Counting adjacent pairs gives main correlation at least $1/128000$ in probability measure. The error for either model is at most $1/256000$ once $X$ is large enough.

For each period $k$ of the model, translate by $kj$ over $j\bmod q$. The periodic part is fixed, the character average vanishes, and one finite difference controls the smooth weight. This avoids separate geometric sums for the two models. Finally an arbitrary unit-bounded periodic test of period $q$ on the first half of a cyclic group satisfies
$\left|\mathbb E_x F(x)v(x\bmod q)\right|^8\le 2q\|F\|_{U^3}^8$ when $F$ is supported there. The lower bound for each residual is $R^{-1/8}/512000$. The constant is explicit and deliberately coarse.

## Lemma 7.1 · Larger range for the simultaneous congruences

Divide both variables by the common step modulo the hyperbola modulus $s$, and choose increasing lifts. The resulting intervals can be translated independently. Four applications of the existing initial rectangle estimate suffice. For $s$ sufficiently large, $C\ge1$ and $0<\Delta\le C$, the bound $340 C\Delta s/D^2$ holds whenever $D^2\le\Delta s^{1/3}$ and $(D,s)=1$. This includes the stated range as soon as $s\ge L^{81}$. The count allows arbitrary subsets of the indicated progressions.

## Lemma 8.1 · Six divisor choices without primitive normalization

Fix one actual pattern as a reference. Its rows provide bounded representatives of both directions. For any parallel row $B$ and reference row $A$, use $B_2(A\cdot Z)=A_2(B\cdot Z)$. If $p$ does not divide $A\cdot Z$, it divides $B_2=r(j-k)$, hence $b$. This works without taking a primitive direction. After the two prime choices, the two ratios, the common prime and the common factor each require one divisor choice. The remaining two offsets follow by taking the determinant of two parallel rows. For a common divisor-function bound $T$ on the relevant integers the final count is at most $(2T)^6$.

## Lemma 9.1 · Counting slopes and translating the sampling square

For fixed content $h$ and a visible point $x$, two possible ratio vectors $A,B$ satisfy $hd\mid c\det(A,B)$ by Bézout. Within either orientation, parallel vectors of content $h$ coincide. The slopes therefore have spacing at least $h|d|/(4cR^2)$. This proves the required count directly, including the additive term. No basis of a plane lattice is needed.

Take $N=\lfloor Y\rfloor$ and translate $[1,2N]^2$ upwards by $\lfloor Y^7\rfloor$. Every nonzero integral row of height at most $Y^5$ is nonvanishing throughout this box. The three divisor tests still use integers of size at most $Y^{20}$. For every period $m\le N$ the proof injects at least $(N/m)^2$ lifts per class into the box. One obtains the bound without enumerating exceptional lines. The proof permits different periods for every pair, arbitrary further restrictions on the classes and $0<c\le Y^2$, even without assuming $c\mid |ad|$.

## Lemma 7.2 · Delay the choice of the common factor

Keep the exclusion $mn\ne a$ from the first copy. Fix $s,\ell,p,p',r,r',j,j',k,k'$ and count $t,v$ first. The first interval has length $O(s)$ and the second length $O(Js/R)$ by the first offset alone. Swap the two coordinates if the second interval is longer. The step needed in Lemma 7.1 is just $\ell pp'\operatorname{lcm}(|r|,|r'|)$. The residue of $t$ is fixed modulo the lcm. Once $t$ is fixed modulo the three primes, the residue of $v$ is fixed modulo their product.

Now $g$ divides the nonzero integer
$$(js+rv)(sp-t\ell)-ar\ell = r\ell(mn-a).$$
Counting its divisors absorbs the whole choice of $g$. This removes the supported part of $g$, the inverse-square sum over the coprime part and the partition of the $v/s$ interval. In the formal statement the nonvanishing and polynomial bound for this integer are explicit. The other lift conditions modulo $g$ may be discarded here.

## Section 11 · Fewer exceptional triples

For each block of three differences, it suffices that the empty subset sum be isolated. Evaluating the cleared polynomial at that pole shows it cannot vanish identically, even when some other subset sums coincide. The exceptional probability is at most $7/P$ per block, bounded by $8/P$ in the proof. Moving both final translations into the initial complete average also allows the smooth multiplier to be frozen before the six Cauchy inequalities.

## Lemma 10.1 · A lattice estimate with first differences only

The proof uses the reduced index-$P$ bases from *Complements*, taking bands according to the shortest vector. It keeps the extra real phase exactly. Inversion $x\mapsto x/\lVert x\rVert_2^2$ gives a direct bound for its variation. Average all eight shifts first. On the common square the variation can then be paid before raising the sum to its 64th power. This removes the mixed derivative requirement and the two partial summations of Section 11. The statement only uses a Lipschitz bound on the lattice and the annular support.

With $L$ as in Section 6, the verified range includes $L^{120}\le P\le L^{2305}$, inner radius $T\ge L^{4798}$, period $m_0\le L^{98}$, row heights at most $L^4$, normalized Lipschitz constant $L^{55}$, and $|hD_0|\le m_0L^{34}T^2$, assuming $P\nmid m_0 hD_0$. The finite estimate keeps the average absolute value of the periodic coefficient. No vanishing assumption outside unimodular classes is needed in this estimate.

## §12. Four factors over the plane

The argument works entirely with translations. Average along the kernel of the last row, then apply Cauchy–Schwarz. This retains its L² norm. For three rows, the two differences left over factor through a bijection of the plane. Cauchy–Schwarz in the shift gives both U² norms. For four rows apply this result in the shifted average, then use Hölder in the shift. This replaces the Fourier sum on a line and uses no restriction on the characteristic.

## §12. Twists and cuts

For an input supported on the first half of the cyclic group, the second multiplicative difference of the quadratic modulation is constant wherever the input square contributes. Taking one more norm eliminates this constant. This gives a direct check of invariance without enumerating eight corners.

The three squares are separated by an explicit identity in the basis of the first two rows, valid for any three distinct directions over the reals. The cut lemma treats integer polynomials and uses the interval Fourier mass in a cyclic group of order twice the bound on their absolute value plus one. No arbitrary real sign classification is asserted.

## §12. Repeated last row

To handle a coincident pair, translate the range of the extra form by a multiple of the common divisor near the centre of each tile. Its indicators then have representatives of absolute value at most five times the field size. This proves an explicit L² bound on each translated tile, even when the box contains many tiles. The original two coordinate divisibilities stay in the sum.

## §12. Summing the two densities

The density is kept as gcd divided by the modulus until the last sum. In the last factor it can be kept as gcd of the least common multiple with the exact denominator divided by that least common multiple. For the final estimate the arithmetic–geometric mean inequality reduces the product of square roots to two harmonic sums.

## §12. Reducing the period

Factor the integral character row as its content times a primitive row. Divide the content and the modulus by their gcd. This also covers a trivial character and modulus one. In unimodular coordinates the fibre size is at most the gcd of the reduced modulus and a single determinant. That same gcd divides the fourth numerator. A residue completion on all classes can be arbitrary off the unimodular locus, since only its support and unit bound are used before Möbius inversion. The completed weight agrees with every actual choice on primitive points.

## §§10–12. A finite alternative for the real conditions

At fixed integral first entry of the second column, multiply each displaced test by the positive first coordinate of the primitive column. The sign is then the sign of an explicit integer polynomial of degree at most two. The zero-mode estimate applies directly. The use of a common integer displacement in every test allows averaging these estimates without changing the Fourier bound. The reduction of general real thresholds by a vertex argument is not needed for this family.

## §10. Regularity after averaging over integer thresholds

The score is the proportion of displacements for which every inequality holds. Changing the first column by one lattice step shifts the permitted set of displacements by at most the largest change of one threshold, rounded up. This gives a Lipschitz bound independent of the number of cuts. For a fixed displacement the accepted first entries on the fibre form an integer interval. Geometric summation gives the supremum bound with the full reciprocal frequency gain. The phase conversion to the orthogonal projection retains the determinant exactly. For |h| ≤ m L²⁵ the normalized envelope satisfies the L⁵⁵ Lipschitz estimate required in the check of Lemma 10.1.

## §10. Unit averaging

For an arbitrary residue of the first column let g be the gcd of the period and the value of the linear form. If a unit activates a mode, the frequency is a multiple of g, and at most g units can activate it. Summation over the signed multiples cancels this factor. The resulting loss is at most twice the divisor count of the period times the harmonic sum. Transitivity of a unit orbit is unnecessary.

## A discrete treatment of the determinant progression (§10)

Average an independent integral displacement of the first coordinate in addition to the common threshold displacement. Finite orthogonality gives a complete expansion even when x₁ and the period m have a common factor. Each of the 6,000 independent summands of the displacement gives a geometric progression. On the discarded part of the spectrum their product absorbs the full cost of counting the input points, without a differentiability assumption or an infinite summation formula. The depth is chosen for convenience. This estimate concerns the smoothed sum. The cost of returning to the original cuts has to be counted separately.

## Removing the active restriction in the constant term (§10)

[MeanReading](../MixedCube/MeanReading.lean) projects the inactive classes onto their exact average along the determinant progression. On the original weight both the average and the progression vanish there. After expansion this projection keeps the constant term on every class. It removes the other terms on the excluded classes before any absolute values are taken.

## Returning to the original inequalities (§10)

[LevelCard](../MixedCube/LevelCard.lean) counts singular and regular slices separately. For any nonconstant integral face the level count is at most 18 times the box radius and the divisor bound. [ShiftedFrame](../MixedCube/ShiftedFrame.lean) and [ShiftDistance](../MixedCube/ShiftDistance.lean) keep track of the extra first-coordinate displacement. Its contribution to the threshold error includes the slope of the determinant line.

## Auxiliary prime and aspect ratio (§10)

[ScaleReserve](../MixedCube/ScaleReserve.lean) uses nine iterations of Bertrand’s postulate to avoid the nonzero determinant. The prime number theorem is unnecessary for this choice. [AspectScale](../MixedCube/AspectScale.lean) keeps the content in the aspect ratio until the estimate for (R + p₀)² is inserted. This gives the required saving also at the largest allowed contents.

## A common set of amplifying primes (§7)

[CommonPrimes](../MixedCube/CommonPrimes.lean) uses primes from L to 64L after removing divisors of the representative. The number of primes needed follows from the estimate in *Numerators*. In the first Cauchy step group the primes and the moduli by two additional integer indices. The small variation of each ratio ensures that the recovered entries are positive. Primes dividing n need no preliminary exclusion. The coprimality is recovered on the retained configurations. The bound on (m,a) already forces mn ≠ a on the support.

## A weighted first count (§7)

Sum gcd(m,r) over all configurations directly. Once a divisor of m is fixed, requiring r to be a nonzero multiple of that divisor pays for its full weight. [RatioCut](../MixedCube/RatioCut.lean) discards a single interval of small ratios. The proposed use of this saving at the vanishing minors requires a separate count.

## A second use of the second square (§7)

[PartnerMinors](../MixedCube/PartnerMinors.lean) shows that the vanishing first minor forces the reduced ratio r/gcd(m,r) to divide the prime difference. For distinct primes the quotient is nonzero. The count of multiples therefore has no additive constant. The weighted first count pays for gcd(m,r). For the other exceptions apply the same Cauchy inequality with coefficients one, then absorb the term linear in the number of rows. This route dispenses with the separate single-row count by congruences. The double-row count of Lemma 7.2 is still needed.

## The simpler route through §7 is verified

`Band.trimmed` now proves the second-square reduction without a remaining assumption on the number of partners. Only the two dyadic indices for g and the absolute value of r are used. The identities of [LiftEquations](../MixedCube/LiftEquations.lean) retain both full-modulus tests. No weakening of the exponent in Proposition 6.2 is needed in this reduction.

## Retaining the content condition (§8)

The proof of the cutoff uses only gcd(m,a) ≤ A. The gcd of the content with a divides m, and the content divides the product of that gcd and d. This avoids computing the full triple gcd. The remaining factors on X are removed by weighted Cauchy, with all off-diagonal exclusions kept.

## Repeated directions (§8)

The count handles ordered pairs, including the swapped order. The proof uses the divisor budget at Y² for the auxiliary integer sizes in Lemma 8.1. This is compatible with every fixed positive subpower allowance.

## Reversibility at the full moduli (§8)

The two linear exclusions are oriented by the sign of each difference pm − b. This costs at most sixteen choices across the four rows and keeps a single intersection of half-spaces for each choice. The reconstruction in [RowRebuild](../MixedCube/RowRebuild.lean) explicitly uses both lifts. It recovers the full modulus conditions before reconstructing the canonical Bézout coefficients.

## Large divisors (§8)

At fixed s and t, the line spacing argument used in the third square bounds the number of choices of u by twice the gcd. This suffices and allows us to sum the gcd over the unrestricted coordinate even when neither coprimality is available. The argument does not require the separate least common multiple sum.

## Uniform Fourier mass (§8)

With no extra gcd bin, the coprimalities in a single pattern test just three primes against s and t. Once the four divisors of a have been fixed, all the other periodic tests are single homogeneous linear congruences. The Fourier mass per pattern is at most 2⁶. Both patterns together cost at most 4096. Clearing denominators in the lifted equations uses d r, since ℓu contributes the determinant of the offsets with Z divided by d.

## Signed rational rows (§10)

Normalize a denominator by its sign and absolute value. Multiplication by its full value would square its size, exceeding the height allowed by the determinant estimate. The sign convention preserves the row heights and the integer arguments, including negative inputs to the cyclic read.

## Size tests (§8)

The four remaining dyad restrictions on the arguments of F can be read from its support. The exact region therefore uses eight common inequalities and twelve per pattern. [GateLevels](../MixedCube/GateLevels.lean) distinguishes strict lower limits from closed upper limits even when the real threshold is an integer.

## Summing the Möbius terms (§13)

Choose a term of maximal absolute value separately for each pair of patterns. This permits the period and the active set to depend on the pair, as allowed in [JointCount](../MixedCube/JointCount.lean). If a long divisor occurs, the elementary estimate suffices with the empty active set and period one. This reduces both cases to one bound without imposing an extra common period on different pairs.

### §7. Initial gcd cutoff

The cyclic function may be any extension agreeing on the positive dyad. Two prefixes implement the restriction and the condition on the gcd. This avoids applying a separate interval truncation to the convolution error, and allows one cyclic extension for both dyads. Large steps, including multiples of the cyclic prime, require a separate singleton case before inversion.

### §6. Proposition 6.2

The stated saving β = (1−2ρ)/300000 can be raised to (1−2ρ)/240000. This uses slack already present in the proof of the first edition. In fact the finite square bound x¹⁴Y⁴/A allows any fixed exponent below (1−2ρ)/230400 if x is chosen with a sufficiently small exponent. `RawScale` and `RawEstimate` check the explicit choice 240000. They even allow a factor x⁶ in the U³ hypothesis. Here x = Y^((1−2ρ)/10¹¹). The prime need only be greater than 10M and at most x¹⁰M for the finite inequality.

### §6. The model in varying classes

A general projection argument replaces the separate analysis of the rational and archimedean factors. For any unit group, the projection onto an arbitrary set of conductors has sup norm at most τ(q)² by averaging over the kernels of reduction and applying Möbius inversion. In the additive expansion the discrepancy with projection at D kills every denominator at most D. The remaining modes cost at most (1+τ(q)²) times the maximum in Theorem 2.1 of *Numerators*. Restricting a cyclic Fourier mode to an interval J costs at most |J|/q plus a logarithmic term. Thus a bound on total additive Fourier mass suffices, without reference to a particular representation of the model. The auxiliary conductor cutoff can be higher than the level of the model.

### A discrete cutoff in Theorem 6.1

On the three dyads every product lies below Y⁴. Clipping both endpoints there and expanding the coded logarithm puts the unrestricted estimate under one common positive majorant. This handles an empty interval or an endpoint on an integer exactly. The total price is at most Z² in `cut_cost`, with Z = Y^((1−2ρ)/10¹³). The stronger estimate for one representative gives |A| Z⁷ Y^(2−(1−2ρ)/240000) for a list A, before the final choice of cardinality.

### §6. Removing the projection without losing the interval

The paragraph after Theorem 6.1 allows a maximum over the list in the sum without a product cutoff. The same maximum can retain an arbitrary product interval at each modulus. The result uses precisely the subinterval condition (6.3) of *Cubic*, including the extra coprimality test at an independent modulus. One sufficiently large logarithmic order suffices. The power saving in the projected estimate becomes an arbitrary logarithmic saving for the ordinary discrepancy.

Here is the distinction between the two bounds. In [projection_cost](../MixedCube/SWProjection.lean) the error for each modulus is uniform over **all** signed representatives and product intervals. It costs at most $MN/(\log Y)^A$ after summing and requires only $U,V,N\geq Y^{1/10}$, $UV=M$, $8MN\leq Y^4$, $1\leq Q\leq Y^4$ and the coefficient hypotheses. There is no height or list condition on this correction. In [siegel_walfisz](../MixedCube/SWTheorem.lean) the list and the original size constraints reappear in the use of Theorem 6.1. The conclusion is a maximum over eligible numerators for each modulus. Summing the unprojected errors over the list could incur its cardinality.

For the proof put $Z=(\log Y)^2$ and take $W$ a sufficiently large fixed power of $Z$. Up to conductor $W$, fix the other two factors and intersect the remaining dyad with the inverse image of the product interval. This is a segment. The local discrepancy bound on that segment gives cancellation for the induced character. In the range from $W$ to $M^{1/2400}$, separate the product interval into three unit twists at total cost at most $Z^2$. The large sieve absorbs this logarithmic cost. The supremum over the signed representatives is harmless in both ranges because the conjugated character at the target has modulus at most one.

### §14. Losses from changing a cutoff and lifting a fraction

A bound at conductor cutoff one uniform over all units transfers to every cutoff W ≥ 1 at cost τ(q)², by applying the kernel average of §6 to the already centered sum. This removes the separate estimates on the added characters in the long and three-interval cases. The rectangular class comparison of *Complements* applies to all three side lengths. In particular it avoids the 0.41 split and the exceptional set of moduli in this case. With a long side at exponent at least 0.495, the test in *Numerators* can be used at 0.494 after regrouping.

For lifts we discard q divisible by j² for some j > V. Their number on the dyad is at most 4Q/V. The largest factor D of a retained q supported on the primes of e divides a product of an integer ≤ e and a square ≤ V². We can take V equal to the height U, so D ≤ U³. This weaker exponent on D leaves a power saving with the smaller explicit height in `BoxZone`. For the central case, we keep Y = √X even after dilating by the denominator. The subpower factor in `Projection.Frame` absorbs this single dilation in all size conditions.

### §14. Choice of the two groups

The relevant exponents can always be chosen with ℓ ≥ 0.165, ℓ ≤ k ≤ 1−k−ℓ, and 0.5 ≤ s = k+ℓ ≤ 0.6. Either s ≤ 0.558 or s+2ℓ ≤ 1. The factor at ℓ is a single interval. Thus NK/X ≤ 1 for the nominal scales. After subdivision a subpower factor is sufficient. This removes the separate power range D > 1 in the published test. The choice does not assert any distribution estimate on its own.

For four intervals ordered by decreasing exponent, write r for the total of the auxiliary factors. If t₂+t₃+r > 1/2, take t₂+r and t₃. Otherwise isolate t₄ and pair it with the smaller of t₁ and t₂+t₃+r. For five intervals apply the same comparison to t₁+t₂+r and t₃+t₄ with t₅ isolated, using the first two intervals directly when t₁+t₂+r > 1/2. For six take t₁+t₂+r and t₃. The short-group extraction uses no bound on the number of input variables. The uniform cost of grouping still depends on that number.

For the short-factor square, subtract the exact complete mean at period qd. The product of lifted high characters then vanishes by a conductor comparison. Inverting the two low projections gives single residue classes, possibly empty, and a discrepancy at most one for each translated interval. At levels q, d near Q with divisor counts at most Z, this gives the explicit error 2 Z⁴ W/Q + (Z⁴ W/Q)². No character sum estimate or smoothness of the outer interval is needed for this step.

With subpower pointwise divisor bounds, first count the divisors of um−a at each m. The low projection has ℓ¹ mass at most 2 τ(q)³ N/q on the short factor, even when N is much smaller than the modulus. These two bounds save a full factor W on the large common divisors and on short arguments with a square divisor j², j>W. The latter condition makes no assertion about squarefreeness.

The majorant is a box translated by a sum of independent, uniformly distributed integers. The Fourier transform is a product of geometric sums. Truncating at an integer n below half the modulus q costs at most k/Yʲ, where k is the box length, j the number of translations, and Yq ≤ ℓn for translation length ℓ. This route uses finite sums throughout.

`Marked.mixed_phase` is an identity of complex numbers. In particular its reciprocal uses the entire modulus bt even when b and t are not coprime. The small continuous phase is removed with a total error bounded by 256 Z² n² W² N for cutoff n and coefficients bounded by Z². At most W¹¹ packets are used here, allowing the supported part to be as large as W³.

Using all colourings with weights avoids selecting a random cover. The weight of a separated column is bounded by the product of the two short divisor counts. The averaging identity is exact.

The range isolated for the short factor permits signed frequencies up to X^(4/5) and both smooth variables at scale R ≥ X^(49/100). In this range the lower height condition follows directly, even when the frequency exceeds the product of the other two dyadic scales.

The stripped integer slope is coprime to the product bc. For zero numerator, fixing the second column and first frequency forces b and c to divide a fixed nonzero integer. For coincidences of refined frequencies, the difference of the two first frequencies gives the same test. This gives bounds 8 Z² N² n for zero frequencies and 96 Z⁴ N⁴ n² for the second moment of multiplicities, provided n ≤ N². Here n denotes the frequency cutoff.

Writing n ≤ H N for the common cutoff, the finite packet estimate saves D³ provided 2304 Z¹⁰ H D⁶ ≤ N and 6291456 Z²⁷ W¹⁰ H³ D¹² N³ ≤ Q, in addition to the stated box-size and divisor hypotheses. This is the unmarked case of the short-factor argument. No estimate for arbitrary marked supports is claimed.

The simultaneous choice in [ChooseExponents](../MixedCube/ChooseExponents.lean) allows the whole short-factor range from 3/10000 to 165/1000, with a possible change of the long scale by any positive integer at most X^ω. Smooth the outer square by 10⁷ independent translates of width ⌊M/Z⌋. The cutoff is ⌊Q²X^(1/10⁶)/M⌋. The proof only needs eventual inequalities and makes no numerical assertion about their starting point.

The two-column trace estimate uses only the spectral support starting at 3/16 in the imported library. The cost of the exceptional spectrum after inserting positive weights Z and W is max(1, Y²/(ZW))^(1/4) at transform scale Y. This estimate alone does not give the needed gain for products above the modulus.

For an inverse pair x,y modulo q set z₁ = da₁x + qk₁ reduced to the nearest residue modulo dq and use z₂ analogously. The product z₁z₂ has a single residue modulo dq. Counting these products by size first uses just one dyadic sum. Counting factorizations afterwards avoids any coprimality assumption on d or either slope. This works also when a prime divides both the additive denominator and the level.

For a bound A (1+|t|)⁴ on the complete sums at each of these multiples, the geometric term costs at most 100000 A times a fixed fourth moment divided by N. This estimate does not require the frequencies to fill their interval.

Expanding the complete Kloosterman sum first and using summation by parts for the logarithmic phase gives the bound 16 Z² ((2P)²+qd)(1+|s|)²(1+|t|)⁴ for the finite square in `raw_peak`. Here s is the original modulation and t comes from the positive test. This gives the needed rational-phase weight without averaging over the levels.

A single Mellin parameter separates the two coefficient sums from the smoothed modulus. The derivative budget costs a sixth power and the two column bounds together a fourth power. The twelfth moment of the Mellin transform is finite by the Schwartz property. This leaves an explicit penalty in the two exceptional heights.

For a difference aiv + bju with u, v coprime, its common divisor with uvr divides |ai|·|bj|·r. This pointwise estimate keeps both row indices and allows a larger spectral height for sparse rows. The basic bound in [LevRates](../MixedCube/LevRates.lean) costs no arithmetic term when the exchange range is empty.

For a logarithmic phase f and x + w = y + z the mixed difference multiplied by f(x) equals f(xw) − f(yz) + (f(y) − f(x))(f(z) − f(x)). The factorisation of xw − yz makes the mixed variation summable. Two one-dimensional reciprocal estimates then suffice, even when the quotient moduli have common factors.

The choice of the first spectral height cancels the left frequency length from the ratio in [LevPenalty](../MixedCube/LevPenalty.lean). The second height uses the full level divided by the denominator of the rational phase. The size of that denominator enters the final estimate once.

For sparse rows the first height is raised by X^0.075. For dense rows this factor is X^0.04 on rectangles away from zero. The signed contributions to the difference are sorted in cells before separating the frequency dyads. Cells meeting the zero line are summed together. Their small total cardinality is used only once, without a separate triangle inequality for each cell. The uniform saving per packet is X^0.000392, before summation over the slopes.

The positive majorant before the square must be common to all progressions. Take a common multiple B of the periods d and a Fejér length nB on the modulus cB. On every function of period cd it projects exactly to the weight of length nd on cd. This keeps positivity and the exact frequency range. There is no truncation error and the size of B has no effect on the estimate.

After dividing k by c in the residue ring, enumerate simultaneous solutions modulo the least common multiple of the two progression moduli. They lie in one class modulo the least common multiple with the fixed factor removed. [SwCompat](../MixedCube/SwCompat.lean) bounds the number of lifts even if that factor shares primes with the two moduli. This avoids a further splitting of the factor by prime support.

Keep the divisor r in the lower bound for the length nd of the completed sum. Both estimates for a matrix entry then contain 1/r. Use r as the weight of the square in Cauchy’s inequality. For distinct short variables r divides their nonzero difference. For equal short variables use R ≤ X^0.000001 √L. On the equal-product part the factor E from counting triples cancels that from the period. The gain comes from the joint bound on RH, which must be used before estimating either factor separately.

The same interval operator as in §6 applies after switching, with two inputs set equal to 1. Its Fourier majorant is uniform in both endpoints. In particular no regularization of the last interval, nor any additional boundary term, is needed.

For n and t = gcd(n,kl), choose the least divisor w of n containing t and coprime to n/w. Such a divisor exists even when some primes of t occur in n with higher multiplicity. On integers without a square divisor of index greater than V and with t ≤ U, [SwGoContent](../MixedCube/SwGoContent.lean) gives w ≤ UV². This choice makes w a function of the outer variables alone once t is fixed.

The same auxiliary scale works throughout this range. The inequalities s ≥ 1/2 + 100000ξ and Q ≤ X^(s − 100000ξ) follow from the separation of the two level parameters. They leave room for the lifted moduli at the upper end and for the integral part of Q/(20M) at the lower end.

For fixed n let r be the absolute least remainder of a/n modulo q. The geometric sum over any interval of frequencies is at most q/r and q divides (nr)² − a². Both r and the latter integer are nonzero here. Summing over the divisors of this integer and then harmonically over r gives [RiEdge](../MixedCube/RiEdge.lean). This controls the excluded terms without an auxiliary cutoff on the nonzero difference of the two products.

The contribution of a single mixed product admits a power saving without averaging the common divisor of h and the large variable n. In this range the trivial bound by |ah| in the Weil–Estermann estimate suffices. The exact reciprocal totient formula in PrimeVariance and the progression estimate in FreeNumerator apply to the varying modulus, also when the added prime divides it.

Complete additive Fourier control is stable under restriction to any progression whose modulus divides the full modulus. Two applications of this contraction to a Kloosterman sum suffice for the product of low parts. This handles imprimitive characters and composite moduli without a separate estimate for their Gauss sums.

The first dispersion square uses a positive finite Fejér kernel centered at the reciprocal residue. Its constant coefficient is exact. The high conductor tail is estimated by a dyadic large sieve on two adjacent product lengths and two adjacent modulus ranges. This step avoids smooth majorants and the error from a continuous Fourier truncation.

The full projection identity for the centered difference holds for every positive auxiliary integer e. Testing the high conductor kernel on a character gives its eigenvalue exactly, and changing its level leaves its conductor unchanged. This bypasses the formula for the size of the unit kernel. At most e representatives suffice in Cauchy. The auxiliary primes will only be needed to control omissions.

The rectangular estimate now holds with any fixed number of factors. For the unbalanced input above the central range the shortest side may carry any coefficient bounded by one. The long product side need not be split by a further moving product condition. To bound omissions, at a fixed product index at most τ(n) auxiliary primes need to be removed. The raw hits are counted by the divisors of mn − a and the low part by the previous progression estimate. The prime count in the auxiliary dyad uses Mathlib’s ordinary prime number theorem.

The mesh is safe at the singleton factor 1. Its dyad has base 1/2, but the normalizing scale is 1. Its logarithmic exponent therefore vanishes while the point remains in the support. All other dyads retain their original base. The criterion for a free interval is checked even when an entire Möbius factor is zero.

A common price for every full cell works for every prefix simultaneously. The remaining contributions are supported at the two ends of the product interval. Bounding the sum of absolute coefficients before summing over these incomplete cells avoids a factor equal to the number of cells. In the formal argument the exponent 0.15 suffices for arbitrary short coefficients.

For a prefix bounded by X one may use the prime identity with truncation X^(1/7) itself. The logarithm is expanded before applying the mesh. Its total coefficient mass telescopes to log ⌊X⌋.

The proof of the prime assertion in §14 keeps a fixed power saving at the stage of the real endpoint ψ discrepancy. It uses the checked twist theorem even for imprimitive characters, so no additional hypothesis is needed here.

The removal of prime powers in §14 also works for unrestricted residue classes, including nonunits. The bound for any fixed ε > 0 is $X^{3/4+η+ε}$ for sufficiently large X. For the square of a class sum, charge equal indices once per modulus, and unequal indices to the divisors of their difference. The total weight is bounded by the Chebyshev estimate in Mathlib. This avoids separate root counts for squares and cubes.

**Theorem 1.3.** `Transfer.primes_power` proves that one can replace the right hand side for both ψ and π by $C_η X^{-κ}$, with the same κ for the height, the short interval scale and the saving. This uses the external checked nonvanishing proof via PrimeVariance and Windows for the small conductors. The original short interval route of v1 only needs logarithmic savings. Keeping a power saving on prefixes makes division by $X^{1-κ}$ sufficient for all interval lengths.

For the unit estimate in Corollary 1.4 the proof uses the identity for a difference of powers in the ring of arithmetic functions. The coefficient on the long factor is bounded by $j$ times a divisor function. The primitive Pólya–Vinogradov bound in PrimeVariance gives a square-root conductor loss before the sum over characters.

The shifted divisor identity in the proof of Corollary 1.4 has a direct elementary proof without prime-by-prime polynomials. Write the first factor of dm as $(d/b)u$ with $b\mid d$, $u\mid m$, $(u,b)=1$. This representation is unique. Inserting a Möbius divisor of b and applying the identity for j−1 gives at most $\tau(d)^{2(j-1)}$ terms of modulus at most one. Each shift divides $d^{j-1}$. These bounds hold before grouping equal shifts.

**Corollary 1.4.** The proof gives a common choice δ = 6κ after shrinking the allowed height. It treats all gcds at once, including d = q, and all X ≥ 1. This ratio records a sufficient choice of parameters. It has no optimality claim.

## Proposition 14.1 · Choice of exponents for given lengths

For a fixed level and a given small conductor exponent, the same height exponent $\omega$ and saving $\sigma_0=\omega/5$ work for every fixed number of factors. Only the threshold depends on the number, comparison constant and divisor bounds. If the exponent in the uniform rectangle bound is $w$, use $\omega=w/2$. Its right hand side is $Y X^{-w/5}$ for $Y=\prod X_i$. The factor in $Y\le BX$ costs at most $X^{w/10}$ eventually. The conversion from actual lengths, without rounding the exponents, is checked in `Lengths.natural_lengths`.

## The density exponent in §1

Take any integer $t\ge2$ and let $M=N=t^{12}$, $p=X=t^{24}$ and $\rho=1/t$. The labels $s/t^2$ lie on this grid without rounding. For each $1\le r\le M$ use precisely the neighbours $r+M+tk$ with $1\le k\le t^{11}$. Their differences are divisible by $t$, and the edge errors are zero. There are exactly $\rho M^2$ edges. Each of the $t^2$ labels occurs $4t^{10}$ times on the right, giving exactly $16\rho^2 M^2-4M$ ordered pairs of distinct vertices. The example meets the density condition with $\varepsilon=1/120$. This proves sharpness within the range of Theorem 1.1 along an explicit infinite sequence.

## The numerator and the exceptional moduli in §1

For a fixed level in Theorem 1.3, the prefix estimate for $\pi$ gives the assertion in the abstract. In fact there are $\gamma,\sigma>0$ such that the sum of maximal errors is at most $X^{1-\sigma}$ for all sufficiently large $X$ and every signed integer $a$ with $1\le|a|\le X^\gamma$. The maximum over the endpoint is inside the sum. Here the moduli are coprime to $a$.

There is also a choice of $\kappa>0$ for which a **single** exceptional set suffices for every permitted class and every interval of length at least $X^{1-\kappa}$ in $[0,X]$. Its cardinality is at most $X^{1/2+\eta-\kappa}$ and the sum of $1/\varphi(q)$ over it is at most $X^{-\kappa}$. Elsewhere the interval $(s,t]$ contains at least $(t-s)/(2\varphi(q)\log X)$ primes in each of the permitted classes.

To see this, let $E(q)$ bound the errors in all the prefixes of the prime logarithm sum against $y/\varphi(q)$, uniformly in the classes. Its sum is at most $X^{1-\sigma}$ with a suitable positive $\sigma$. Decrease the height exponent if necessary so that $3\kappa\le\sigma$. Discard the moduli for which $4E(q)>X^{1-\kappa}/\varphi(q)$. The estimate for the reciprocal totients follows by summation, and $\varphi(q)\le X^{1/2+\eta}$ gives the cardinality estimate. Both endpoints together cost at most half the main term on the remaining moduli. Each prime contributes at most $\log X$. The use of prime logarithms here keeps the argument free of higher prime powers.

These consequences use the same checked nonvanishing input as the power saving for Theorem 1.3. See [the audit](verification.md) for the exact dependencies.
