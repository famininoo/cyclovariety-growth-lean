# The distributions of the normalized cyclotomic walks

Let $F_k$ be the sum of monomials specified in [the definition](Cyclo/Cyclotomic.lean) at a Haar random point of the corresponding torus. Put $W_k=F_k/\sqrt{k}$. We prove weak convergence of the probability laws on $\mathbb C$.

* Along even orders, $W_k$ tends in distribution to a real standard Gaussian, embedded in $\mathbb C$.
* Along odd orders, $W_k$ tends in distribution to the isotropic Gaussian on the plane with variance $1/2$ in each real coordinate.

Both [even_law and odd_law](Cyclo/Normal/Law.lean) use Mathlib's probability measures and its Lévy convergence theorem. The ratio for the logarithmic Mahler measure in [ASYMPTOTIC.md](ASYMPTOTIC.md) is proved separately, since weak convergence alone does not control the logarithmic singularity. These probability laws concern continuous Haar sampling on the cyclotomic torus.

## Directional estimates

Test a direction $u\in\mathbb C$ by $z\mapsto \Re(uz)$, and write
$$
 b_k(u)=
 \begin{cases}
  (\Re u)^2 & k\text{ even},\\
  |u|^2/2 & k\text{ odd}.
 \end{cases}
$$
The variance of $\Re(uF_k)$ is $k b_k(u)$. Indeed $\mathbb E F_k^2$ counts antipodal pairs. There are $k$ ordered pairs in even order and none in odd order. This uses the rational linear independence of the cyclotomic power basis to recover exponent relations from relations among the labels. See [ExactRoots](Cyclo/Normal/ExactRoots.lean) and [Exact](Cyclo/Normal/Exact.lean).

Use the same decomposition $k=(r+1)m$ as in [the leading asymptotic](ASYMPTOTIC.md), with $r\ge2$. The degree condition implies that $k$ and $m$ have the same parity, so the corresponding block variances are $m b_k(u)$. Put $q=\sqrt{m/k}=1/\sqrt{r+1}$.

For a block sum $X$ set $Z=\Re(uX)$. By the fourth moment estimate and elementary inequalities,

$$
 \mathbb E|Z|\le |u|\sqrt m,\qquad
 \mathbb E|Z|^3\le(1+3|u|^4)m^{3/2}.
$$

Taylor expansion with [global remainder bounds](Cyclo/Normal/Taylor.lean) gives
$$
 \left|\mathbb E e^{i Z/\sqrt k}-e^{-b_k(u)q^2/2}\right|
 \le \left(8(1+3|u|^4)+b_k(u)^2\right)q^3 .
$$

[Independence of the first $r$ blocks](Cyclo/Block.lean) lets us multiply their characteristic functions. Replacing the factors one at a time costs at most $r$ times the last bound. Dropping the dependent block costs at most $2|u|q$, and dropping one Gaussian factor costs at most $b_k(u)q^2/2$. This proves the explicit estimate in [distance](Cyclo/Normal/Limit.lean),

$$
 \left|\mathbb E e^{i\Re(uW_k)}-e^{-b_k(u)/2}\right|
 \le \frac{2|u|+8(1+3|u|^4)+|u|^4+|u|^2/2}{\sqrt{r+1}} .
$$

As $k$ grows the available $r$ tends to infinity. The two limits of characteristic functions are those of the indicated Gaussians. Conjugating the test direction gives the conventional real inner product on $\mathbb C$.
