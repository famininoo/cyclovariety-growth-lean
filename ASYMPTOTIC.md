# The leading asymptotic for arbitrary orders

For the cyclovariety of Cornelissen, Hokken and Ringeling, the limit along **all** integers exists and satisfies
$$
 \lim_{k\to\infty}\frac{m(C_k)}{\log k}=\frac12 .
$$

The statement is [Cyclo.asymptotic](Cyclo/Sharp/Asymptotic.lean). In particular the factorization of $k$ may vary without restriction. Compare [the original article, Theorem E, §§6 and 9](https://doi.org/10.1112/plms.70198). The paper obtains more terms for specific sequences of orders. The formal theorem here treats the leading ratio. It does not give an additive constant or an asymptotic for the finite Gaussian periods.

## 1. An arithmetic decomposition

Fix a positive integer $B$. For every sufficiently large $k$ we can write
$$
 k=(r+1)m,\qquad r\ge B,\quad m>0,\quad r\varphi(m)\le\varphi(k).
$$
If some prime divisor $p$ is larger than $B$, take $r+1=p$. Otherwise take $m=\gcd(k,B!)$. Every prime divisor of $k$ then divides $m$, so $\varphi(k)=(k/m)\varphi(m)$ and $m\le B!$. See [Factors](Cyclo/Sharp/Factors.lean).

On the original probability torus partition the walk as
$$
 F_k=X_0+\cdots+X_{r-1}+Y.
$$
The blocks correspond to the exponent classes modulo $r+1$. Each has $m$ summands with distinct unit-circle labels. The first $r$ blocks are independent. We impose no independence condition on $Y$.

To justify this, let $\zeta$ be a primitive $k$-th root and $E=\mathbb Q(\zeta^{r+1})$. The relative degree in the tower $\mathbb Q\subseteq E\subseteq\mathbb Q(\zeta)$ is at least $r$. Thus the first $r$ powers $1,\zeta,\ldots,\zeta^{r-1}$ are independent over $E$. Each block's labels belong to its corresponding $E$-line. For a chosen line take an $E$-linear projection fixing it and annihilating the other $r-1$ lines. See [BlockField](Cyclo/BlockField.lean).

To move just the chosen block, lift the coordinates of an arbitrary torus translation to reals, and realize those values as a rational linear functional on the power basis. Composing with the projection gives a new translation on the original torus, realizing the desired shift on that block and leaving all the other selected blocks fixed. Haar translation invariance and Fubini then factor the integrals of products of continuous functions of the blocks. No measurable choice of the new translation is needed. See [BlockHaar](Cyclo/BlockHaar.lean) and [decompose](Cyclo/Block.lean).

## 2. Controlling finitely many frequencies

Let $X$ be one of the blocks and $Z=\Re X$. Haar orthogonality and the [fourth moment argument](Cyclo/Moments.lean) imply
$$
 \mathbb E Z=0,\qquad
 m/2\le\mathbb E Z^2\le m,\qquad \mathbb E Z^4\le 3m^2.
$$
For the lower bound use $2Z^2=|X|^2+\Re X^2$ and note that $\mathbb E X^2$ counts ordered pairs of opposite frequencies.

Set $u=t^2m$. When $u\le1/200$, the characteristic function $\psi(t)=\mathbb E e^{itZ}$ satisfies
$$
 |\psi(t)|^2\le1-u/16.
$$
Indeed $|\psi(t)-1|\le3u$ by subtracting the linear term. The pointwise inequality $\cos x\le 1-x^2/8+x^4/8$ gives $\Re\psi(t)\le 1-u/16+3u^2/8$. Substitute these in $|\psi(t)|^2=|\psi(t)-1|^2+2\Re\psi(t)-1$. The stated constants follow. See [Decay](Cyclo/Sharp/Decay.lean) and [Variance](Cyclo/Sharp/Variance.lean).

The product of the first $r$ characteristic functions therefore has squared modulus at most $1/(1+ru/16)$ by Bernoulli's inequality. The error in dropping the remaining block is at most $2|t|\sqrt m$, by $|e^{ix}-1|\le 2|x|$ and its second moment. See [Product](Cyclo/Sharp/Product.lean).

For an integer $N>8$, choose
$$
 B=65536N^6+1,\qquad t_0=16N/\sqrt k .
$$
Then for each $1\le j<N$ at $t=jt_0$ we have $u\le1/200$, $ru\ge64N^2$ and $16N^2u\le1$. Both the independent product and the error from the last block have size at most $1/(2N)$. This gives
$$
   \left|\mathbb E e^{ijt_0\Re F_k}\right|\le1/N .
$$
The numerical inequalities are in [Parameters](Cyclo/Sharp/Parameters.lean).

## 3. A small-ball test and the limit

Consider the nonnegative trigonometric kernel
$$
 H=\left|\sum_{j=0}^{N-1}e^{ijt_0\Re F_k}\right|^2 .
$$
The preceding bounds give $\mathbb E H\le2N$. Whenever $|F_k|\le1/(2Nt_0)$, each pair of phases differs in argument by at most one radian, so $H\ge N^2/4$. The probability of this small-value set is at most $8/N$. Jensen's formula now gives the explicit lower bound
$$
 m(C_k)\ge (1-8/N)\left(\tfrac12\log k-\log(32N^2)\right)
$$
whenever the arithmetic decomposition in §1 holds with the displayed $B$. See [Frequency](Cyclo/Frequency.lean) and [explicit_lower](Cyclo/Sharp/Asymptotic.lean).

For every fixed $N$ the bound applies eventually. Divide by $\log k$ and then let $N$ grow. The upper estimate $m(C_k)\le\tfrac12\log(k+1)$ gives the opposite inequality. This argument avoids passing a singular logarithm through a distributional limit.
