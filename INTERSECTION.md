# A real interval of values and a point on every unit torus

This answers [Question 10(iii)](https://arxiv.org/pdf/2507.09303#page=56) of Cornelissen, Hokken and Ringeling. Their [Proposition 5.3.1](https://arxiv.org/pdf/2507.09303#page=23) proves nonemptiness under conditions on the order and its totient.

Let $v_i$ be the coefficient vector of $T^i$ modulo $\Phi_k$, for $0\le i<k$, and let $F_k(x)=\sum_i x^{v_i}$. For **every** $k\ge2$,

$$
 [0,k]\subseteq F_k(\mathbb T^{\varphi(k)})\cap\mathbb R .
$$

In particular, one may take $x_0=-1$ in the equation $x_0+F_k(x)=0$ on the unit torus for every $k\ge1$. For $k=1$ just take $x_1=1$. See [real_interval and torus_point](Cyclo/Intersection.lean). The last theorem uses complex coordinates of absolute value one and the integer powers of the actual exponent vectors.

## Proof

Use the reversal $i^*=k-1-i$ and the differences $u_i=v_i-v_{i^*}$. The auxiliary walk
$$
 W(x)=\sum_i x^{u_i}
$$
is real because $u_{i^*}=-u_i$. Its maximum is $k$, attained at the identity. Write $\mathbb E$ for normalized Haar integration. Distinct powers of a primitive root of unity are distinct, so the $v_i$ are distinct. There is at most one fixed index. Orthogonality gives
$$
 \mathbb E W=\#\{i:u_i=0\}\le1,\qquad
 \mathbb E W^2=\mathbb E |W|^2=\#\{(i,j):u_i=u_j\}\ge k .
$$

Let $a$ be the minimum. If $a>0$, then $(W-a)(k-W)\ge0$ implies

$$
 k\le \mathbb E W^2\le (k+a)\mathbb E W-ka
 \le k-a(k-1)<k .
$$

Hence $a\le0$ and connectedness gives every value in $[0,k]$.

It remains to explain why the image of $W$ is contained in that of $F_k$. Fix a primitive $k$-th root $\zeta$ and identify the exponent lattice with $\mathbb Z[\zeta]$ via its power basis. Complex conjugation preserves this lattice. The additive map
$$
 A(z)=z-\zeta^{k-1}\overline z
$$
sends each $\zeta^i$ to $\zeta^i-\zeta^{k-1-i}$. Thus every character $x$ of the lattice gives a character $y=x\circ A$ with $F_k(y)=W(x)$. The Lean proof implements this step by [prescribing the values on basis elements](Cyclo/Block.lean) and [evaluating the remainder vectors](Cyclo/Cyclotomic.lean).

The paper's dynamical interpretation uses the torus intersection criterion for non-expansiveness. Only the interval and the geometric intersection are asserted in the formal result.
