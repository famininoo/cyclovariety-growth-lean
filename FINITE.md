# Finite Gaussian periods and the exceptional primes

For integers $k\ge 2$ and $n\ge1$ with $p=kn+1$ prime, let $H\subset\mathbb F_p^\times$ be the subgroup of order $k$ and set
$$
 \alpha_{p,k}=\sum_{h\in H}e^{2\pi i h/p},\qquad
 L(p,k)=\frac1n\,m(\operatorname{minpoly}_{\mathbb Z}\alpha_{p,k}).
$$
Here $m$ is logarithmic Mahler measure. The conjugates and the integral minimal polynomial are included in the formal proof.

## A simultaneous comparison

There is a single set $E\subseteq\mathbb N$ of natural density zero such that for **every** $n\notin E$ and **every** $k\ge2$ with $k^3\le n$ and $p=kn+1$ prime, the minimal polynomial is of degree $n$ and
$$
 \frac{\log k}{576}\le L(p,k)\le \log k,\qquad
 \frac{m(C_k)}{576}\le L(p,k)\le192\,m(C_k).
$$
The two formal statements are [cube_range and density_zero](Cyclo/Transfer/Density.lean).

More quantitatively, take $Y>X\ge576$ and an integer $K\ge1$. One can remove at most
$$
 \frac{K^3\log4}{\log X}
$$
indices $X<n\le Y$ to obtain the same conclusions simultaneously for $2\le k\le K$. See [exceptional_log](Cyclo/Transfer/Exceptional.lean) and [simultaneous_comparison](Cyclo/Transfer/Range.lean). Independently, there is a direct comparison whenever $p\ge576$ and $p>4^{\varphi(k)}$.

This gives a range of [Conjecture 9.2.2 of Cornelissen, Hokken and Ringeling](https://doi.org/10.1112/plms.70198). For odd $n>1$ choose the least positive multiplier $\kappa(n)$ for which $\kappa(n)n+1$ is prime. The comparison applies outside $E$ whenever $\kappa(n)^3\le n$. The exceptional density is measured in the ambient integers, also giving relative density zero among odd integers. No conclusion on the density of $\{n:\kappa(n)^3\le n\}$ is asserted here. The [joint reduction and unrestricted upper estimates](PRIMES.md) identify the missing prime input. The unrestricted Conjecture 9.2.2 and Conjecture G remain open here.

## The certificate

Let the additive energy of $H$ be
$$
 \mathcal E(H)=\#\{(u,v,x,y)\in H^4:u+v=x+y\}.
$$
Call a prime bad for $k$ when a subgroup of order $k$ exists with $\mathcal E(H)>4k^2$. For **any finite collection** $P$ of distinct bad primes,
$$
 \prod_{p\in P}p\le4^{k^2}.
$$
This is [bad_product](Cyclo/Transfer/Primes.lean). The estimate treats all orders, with no restriction to even $k$.

For each triple $a,b,c\in\{0,\ldots,k-1\}$ take
$$
 f_{a,b,c}(T)=1+T^a-T^b-T^c,\qquad
 R_{a,b,c}=\operatorname{Res}(\Phi_k,f_{a,b,c}).
$$
The positive integer certificate $D_k$ is the product of the absolute values of all **nonzero** $R_{a,b,c}$. Each factor is at most $4^{\varphi(k)}$ by evaluation at complex roots, so $D_k\le4^{\varphi(k) k^3}$. The argument is in [Certificate](Cyclo/Transfer/Certificate.lean).

For each primitive generator $w$ at a bad prime, there are more than $4k$ triples with $f(w)=0$. Indeed divide each additive relation by its first entry. There are exactly $k$ preimages of every normalized relation, and changing the generator permutes the indices. At most $3k$ triples have resultant zero, by the complex circle bound and [normalization](Cyclo/Transfer/Normalize.lean). At least $k$ extra triples therefore occur for **each** of the $\varphi(k)$ primitive generators.

If one polynomial has $s$ different common roots with $\Phi_k$ modulo $p$, its resultant has a factor $p^s$. To see this, use the $s$ evaluation rows on the Sylvester matrix and complete them with coordinate rows. Modulo $p$ the determinant of the row transformation has a nonzero Vandermonde factor. Each transformed evaluation row has every entry divisible by $p$. The [multiplicity proof](Cyclo/Transfer/Multiplicity.lean) also handles reduction of the degree of the second polynomial.

Summing these counts gives $p^{k\varphi(k)}\mid D_k$ for every bad prime. Comparing the product of these prime powers with the bound for $D_k$ proves the certificate inequality. In particular there are at most $k^2\log4/\log X$ bad primes greater than $X$. For fixed $k$ the map $n\mapsto kn+1$ is injective. Summing the resulting bounds over $k\le K$ gives the simultaneous comparison's exceptional count. To get a single density-zero set, fix a lower cutoff $D\ge576$ and let $K$ be the largest integer with $K^3\le X$. The count up to $X$ is bounded by $D+1+X\log4/\log D$. Let $X$ tend to infinity first, then let $D$ grow.

## From energy to an integral minimal polynomial

For $S(a)=\sum_{h\in H} e^{2\pi i ah/p}$, [orthogonality](Cyclo/Transfer/Moments.lean) gives
$$
 \sum_{a\in\mathbb F_p}|S(a)|^2=pk,\qquad
 \sum_{a\in\mathbb F_p}|S(a)|^4=p\mathcal E(H).
$$
At a good prime, the polynomial minorant used for the continuous walk, with the fourth-moment constant enlarged from 3 to 4, gives $\sum_a\log^+|S(a)|\ge p\log k/288$. Removing $a=0$ costs $\log k$. Dividing by $p-1$ gives the announced lower bound for $p\ge576$. The upper bound follows from $|S(a)|\le k$. See [Estimate](Cyclo/Transfer/Estimate.lean).

The [Galois action](Cyclo/Transfer/Orbit.lean) gives the conjugates for the nonzero frequencies. They agree exactly on the multiplicative cosets of $H$, by [Fibers](Cyclo/Transfer/Fibers.lean). Hence every conjugate is counted $k$ times. The last step, including the normalization by $n$, follows from [Conjugates](Cyclo/Transfer/Conjugates.lean) and [integer_average](Cyclo/Transfer/Integer.lean). The generators are supplied by cyclicity of the multiplicative group.
