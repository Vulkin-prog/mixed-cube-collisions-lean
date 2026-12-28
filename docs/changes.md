# Proof changes and limits

## Reference version

The [v1 PDF](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/e9598d3fb625b39c2ea6d4024258ad59bbf65a82/publications/collisions.pdf) has SHA-256 `28cf6b2209eedacd52b6458bd3e82ae56ff2620d95e1b2f27c6fa10db76a0ccb`. The accompanying Lean 4.35.0 checks have been moved to the Lean 4.37.1 module system. Attribution and licensing are recorded in [NOTICE](../NOTICE).

## Lemma 2.2 · Counting by divisors

The proof in the paper estimates square roots separately at each prime power. The [finite proof](../MixedCube/QuadraticFibres.lean) instead fixes a root $z$ in each nonempty fibre of $a x(x-t)=c$ modulo $q$. Factor the difference as $(x-z)(x+z-t)$. Assign to $x$ a divisor $d$ of $q$ such that $d$ divides the first factor and $q/d$ divides the second.

For a fixed $d$ the solutions lie in one class modulo $\operatorname{lcm}(d,q/d)$. This modulus is a multiple of $q_*$, since its square is divisible by $q$. Thus a single fibre occupies at most $\tau(q)$ classes modulo $q_*$. Write $g=\gcd(d,q/d)$. The same two divisibilities imply $g^2\mid a t^2+4c$. For the lifts of the residues in an arc of length $U$, at most $1+4qU/g^2$ values of $c$ occur in this branch. There are at most $2g$ choices for $x$ per value in an interval of diameter $q$. Since $g^2\mid q$, the resulting bound is

$$\tau(q)\bigl(2\sqrt q+8qU\bigr).$$

This also covers $q=1$, powers of two, zero-length arcs and closed arcs crossing zero. It makes both losses explicit, with no change to the hypotheses or the asymptotic conclusion.
