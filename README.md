# Logarithmic growth for every cyclovariety

For unrestricted integer orders $k\to\infty$ we prove the sharp leading asymptotic
$$
   \lim_{k\to\infty}\frac{m(C_k)}{\log k}=\frac12 .
$$
See [the proof](ASYMPTOTIC.md) and [the Lean limit theorem](Cyclo/Sharp/Asymptotic.lean). The argument uses independent cyclotomic blocks and a finite trigonometric test at the origin. No condition on the number or sizes of the prime factors is imposed. This answers [Question 10(vi)](https://arxiv.org/pdf/2507.09303#page=56) on first-order growth.

The normalized walks also have [weak Gaussian limits](NORMAL.md) for all even and odd orders, with an explicit error bound for each test direction. See [the formal probability statements](Cyclo/Normal/Law.lean).

This repository also supplies an AI-assisted proof in Lean of the lower bound in **Conjecture 9.2.1** of Gunther Cornelissen, David Hokken and Berend Ringeling, [*The asymptotic Mahler measure of Gaussian periods*](https://doi.org/10.1112/plms.70198), [arXiv:2507.09303](https://arxiv.org/abs/2507.09303). The estimate holds for every integer $k\ge2$.

$$
 \boxed{\displaystyle
   \frac{\log k}{192}\ \le\ m(C_k)\ \le\ \frac{\log(k+1)}{2}.}
$$

The application to $k=\kappa(n)$ therefore needs no restriction on the distribution of the least prime in an arithmetic progression. In fact [conjecture_9_2_1](Cyclo/Result.lean) allows an arbitrary index function. The bound concerns the torus measure $m(C_k)$.

## A point on every unit torus

For every $k\ge2$ the image of $F_k$ on the unit torus contains the entire real interval $[0,k]$. In particular $C_k$ meets the unit torus for every $k\ge1$, with $x_0=-1$. This answers [Question 10(iii)](https://arxiv.org/pdf/2507.09303#page=56). See [the reflection argument](INTERSECTION.md) and [the Lean proof](Cyclo/Intersection.lean).

## A range of Conjecture 9.2.2

For $p=kn+1$ prime we also treat actual Gaussian periods, including their integral minimal polynomials. The [finite-field comparison](FINITE.md) holds outside one density-zero set of indices $n$ simultaneously for every $k\ge2$ with $k^3\le n$. For fixed $k$, the product of all primes where the additive energy of the order-$k$ subgroup exceeds $4k^2$ is at most $4^{k^2}$. See [the product estimate](Cyclo/Transfer/Primes.lean) and [the density theorem](Cyclo/Transfer/Density.lean).

The [upper bound](Cyclo/Transfer/Upper.lean) holds without a cutoff, with comparison factor $1+\varepsilon$ for all sufficiently large $k$. For the least multiplier, we prove that **Conjectures 9.2.2 and G together** are equivalent to the existence of a fixed positive integer $d$ such that almost every odd $n$ has a prime $kn+1$ with $k\le(\log n)^d$. See [the reduction](PRIMES.md) and [the formal equivalence](Cyclo/Transfer/Reduction.lean). This prime-distribution problem and the unrestricted conjectures remain open here.

## Precise object

Let $d=\varphi(k)$. For $0\le i<k$, let $v_i\in\mathbb Z^d$ be the coefficient vector of the remainder of $X^i$ modulo $\Phi_k(X)$. This follows the construction in §4.1.2 of the paper. Write

$$
 F(x)=\sum_{i=0}^{k-1}x^{v_i},\qquad C_k:\ x_0+F(x)=0.
$$

We use normalized Haar probability on each unit circle and the logarithmic Mahler measure. The [definition and Jensen identity](Cyclo/Wave.lean) use the actual circle average in $x_0$, then the torus integral in the remaining coordinates. The [power-basis proof](Cyclo/Cyclotomic.lean) verifies the coefficient construction in Lean.

## Proof

Let $Y=|F|^2$ with the torus argument distributed by Haar probability. Jensen's formula in $x_0$ gives $m(C_k)=\tfrac12\mathbb E\log\max(1,Y)$.

1. Orthogonality gives $\mathbb E Y=k$. The fourth moment $\mathbb E Y^2$ counts ordered solutions of $v_i+v_j=v_a+v_b$.
2. With $\zeta$ a primitive $k$-th root, the additive map $(u_s)\mapsto\sum_s u_s\zeta^s$ sends the vectors to distinct points of the unit circle. An unordered pair of circle points with nonzero sum is determined by its sum. Indeed complex conjugation also gives the sum of their reciprocals, hence their product. Each such sum gives at most two ordered pairs. At most $k$ ordered pairs have sum zero, each with at most $k$ partners. Thus $\mathbb E Y^2\le 3k^2$. See [Energy](Cyclo/Energy.lean) and [Moments](Cyclo/Moments.lean).
3. For $1\le b\le k$, set $s=k-b$ and $M=3k^2$. Pointwise,
   $$
   2M^2\log\max(1,|F|)\ \ge\
   (\log b)\big(2Ms(Y-b)-s^2(Y-b)^2\big).
   $$
   The right side is nonpositive for $Y\le b$. Above $b$ use $2Mu-u^2\le M^2$. Now $\mathbb E(Y-b)=s$ and $\mathbb E(Y-b)^2\le M$. Integrating yields
   $$
    m(C_k)\ \ge\ \frac16\left(1-\frac bk\right)^2\log b .
   $$
   This [free cutoff estimate](Cyclo/Growth.lean) implies the displayed lower bound with $b=3k/4$, since $b^2\ge k$. Taking $b=\delta k$ with any fixed $0<\delta<1$ gives a lower asymptotic slope approaching $1/6$.
4. For the upper bound, use the tangent to $\log(1+Y)$ at $Y=k$ and the exact second moment.

This proof also works for distinct integral frequencies labeled by distinct points of the unit circle through any additive map. It does not require that the steps of the walk be independent. The specific constant $1/192$ is chosen for a simple bound at every $k$, with no claim of optimality.

## Reproduction

The package uses Lean 4.33.1 with [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). It has no dependency on the OpenAI period comparison library.

In a checkout with Git and Elan, use a POSIX shell.

```sh
lake exe cache get
lake build Cyclo
lake env lean -j1 --run Verify.lean Cyclo $(cat theorems.txt)
```

[The verification record](verification.txt) gives theorem signatures, the logical axioms in each closure and the independent kernel replay. The audit utility is adapted from [the companion Mahler specialization project](https://github.com/famininoo/smyth-mahler-specializations/blob/3898b446db038bad5d6a20d842dec5d5dea6f480/Verify.lean). Source modules were checked locally with the pinned Mathlib cache, followed by the standalone Lean replay. No priority or independent human-review claim is made.
