# The exact prime input for the joint problem

For odd $n>1$ put
$$
 \kappa(n)=\min\{k\ge1:kn+1\ \text{is prime}\},\quad
 T(n)=m(C_{\kappa(n)}),\quad H(n)=\frac{m(\alpha_n)}{n},
$$
where $\alpha_n$ is the Gaussian period of the order-$\kappa(n)$ subgroup at this least prime. We use logarithmic Mahler measure of the integral minimal polynomial. Throughout this note an estimate for almost all odd $n$ means at most $o(X)$ odd exceptions up to $X$, with fixed implied constants.

## The reduction

The following three statements are equivalent.

1. Both $H(n)\asymp T(n)$ and $H(n)\asymp\log\log n$ hold for almost all odd $n$. These are [Conjecture 9.2.2](https://arxiv.org/pdf/2507.09303#page=55) and [Conjecture G](https://arxiv.org/pdf/2507.09303#page=7).
2. The two one-sided estimates $T(n)\ll H(n)$ and $H(n)\ll\log\log n$ hold for almost all odd $n$.
3. There is a **single positive integer** $d$ such that for almost all odd $n$ some $k\le(\log n)^d$ makes $kn+1$ prime.

The Lean statements are [one_sided_iff and joint_prime_window](Cyclo/Transfer/Reduction.lean). The same file constructs the least multiplier, chooses a primitive generator, proves the degree of the period, and defines both estimates. The [density predicate](Cyclo/Transfer/Typical.lean) counts failures of an implication with oddness as its antecedent. The equivalence leaves the prime existence statement open. It concerns the conjunction of the two conjectures.

* The first statement implies the second by inspection.
* For the second to imply the third, use the [unconditional estimate](Cyclo/Result.lean) $\log\kappa(n)\le192\,T(n)$. It gives $\log\kappa(n)\ll\log\log n$. Increase the implied constant to a positive integer.
* For the converse, the third statement implies $\kappa(n)^3\le n$ outside a density-zero set. The [finite comparison](FINITE.md) now gives $H(n)\asymp T(n)$ and
$$
 \frac{\log\kappa(n)}{576}\le H(n)\le\log\kappa(n).
$$
The lower bound $\log\log n\le 3\log\kappa(n)$ holds for almost all odd $n$ by the elementary count below. Thus $H(n)\asymp\log\log n$.

In fact the statement $\kappa(n)^3\le n$ for almost all odd $n$ alone implies 9.2.2 and the lower bound in G, with $\log\log n\le1728 H(n)$. This is [cube_suffices](Cyclo/Transfer/Reduction.lean).

## Counting small multipliers

Let $K$ be the largest integer with $K^3\le\log X$. For $n\le X$, if $kn+1$ is prime and $k^3\le\log n$, then $1\le k\le K$. Each $k$ contributes at most $\pi(KX+1)$ possible $n$ by injectivity. Chebyshev's upper bound gives
$$
 K\pi(KX+1)\ll\frac{K^2X}{\log X}=o(X).
$$
See [no_tiny_typical](Cyclo/Transfer/Typical.lean). Lemma 9.2.5 of the original paper has a stronger cutoff using primes in progressions. Only this elementary bound is needed here.

## The upper bound holds without a cutoff

For every $k\ge1$ and $p=kn+1$ prime, write $L=m(\alpha_{p,k})/n$. The bound $L\le\log k$ is immediate from a sum of $k$ unit vectors. For $k\ge3$ the sharper estimate is
$$
 L\le\frac12\log k-\frac{k-1}{2(p-1)}.
$$

Indeed $2k\log^+ t\le k\log k+t^2-k$ for $t\ge0$. Use the tangent to the logarithm at $k$ for $t\ge1$, and $\log k\ge1$ for $t<1$. The sum of squares over the nonzero frequencies is $pk-k^2$. Summation and the minimal polynomial identity give the estimate.

Consequently for every $\varepsilon>0$, all sufficiently large $k$ satisfy $L\le(1+\varepsilon)m(C_k)$ uniformly in the prime and in $n$, by [the leading asymptotic](ASYMPTOTIC.md). For the least multiplier, $H(n)\le192\,T(n)$ for **all** odd $n>1$, and $H(n)\le(1+\varepsilon)T(n)$ for almost all odd $n$. See [corrected_upper, uniform_asymptotic, pointwise_upper and upper_almost](Cyclo/Transfer/Upper.lean). The remaining direction of 9.2.2 is the lower bound.
