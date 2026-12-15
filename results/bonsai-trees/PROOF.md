# Two rootings with identical expected bonsai counts

**Theorem.** For every integer $k\ge 0$, some unrooted tree of order $134+18k$ has two nonisomorphic rootings with identical expected numbers of bonsai trees of every order under uniform bijective labeling. The two distinguished vertices are adjacent. In particular, [Conjecture 6.9 of Lillo and Rosas, arXiv:2612.18870v1, p. 20](https://arxiv.org/pdf/2612.18870v1#page=20), is false.

A labeling is a bijection from the vertices to $\{1,\ldots,n\}$. A record is a vertex whose label exceeds every strict ancestor’s label. Delete the edge from each nonroot record to its parent, with all records determined before deletion. Write $N_m$ for the number of resulting components with $m$ vertices. These components are the bonsai trees. We do not claim minimality.

## 1. Two polynomials for a forest

Write $B(F)$ for the tree obtained by adjoining a root whose children are the roots of $F$. Products of forests denote disjoint union. Use fresh copies for every occurrence, even when two factors are equal. A tree can also denote a one-component forest. Let $x,y$ be indeterminates, $p=1-y$, and define
$$
\begin{aligned}
 P_{\varnothing}&=1, &P_{FG}&=P_F P_G, &P_{B(F)}&=y+x P_F,\\
 D_{\varnothing}&=0, &D_{FG}&=D_F+D_G, &D_{B(F)}&=xP_F+pD_F.
\end{aligned}
$$
Here $P$ is a root percolation polynomial. Related bivariate invariants appear in [Eisenstat, Gordon and Redlich, §3](https://www.davideisenstat.com/cv/EisenstatGR08.pdf#page=7) and [Burghart](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i4p37/pdf/). We use only the displayed recursions. Both polynomials are invariant under rooted isomorphisms.

For $E_m(F)=\mathbb E[N_m(F)]$ in the notation of the paper,
$$
 E_F(z):=\sum_{m\ge1}E_m(F)z^m
   =\int_0^1 D_F(pz,1-p)\,\frac{dp}{p}.                 \tag{1}
$$
To see this, give the vertices independent uniform labels on $[0,1]$ and take ranks. This gives each bijection the same probability. Condition on the label $u\in[0,1]$ of a vertex $v$. If $v$ has $d-1$ strict ancestors, they are all smaller with probability $u^{d-1}$. On that event a descendant belongs to the bonsai of $v$ exactly when all labels strictly below $v$ on the connecting path are less than $u$. Because the strict ancestors and strict descendants of $v$ are disjoint, these two events are conditionally independent given $u$. At a child, either the branch is excluded with probability $1-u$, or its first vertex contributes $uz$ and its children are treated independently. Thus the conditional generating function for the size at $v$, given that $v$ is a record and has label $u$, is $zP_{F_v}(uz,1-u)$, where $F_v$ consists of its child branches.

By structural induction on the recursion $D_{B(F)}=xP_F+pD_F$ (with $p=1-y$), we have the closed form
$$
 D_F(x,y)=\sum_{v\in F} p^{d(v)-1} x P_{F_v}(x,y),
$$
where $d(v)=1+\#\mathrm{ancestors}(v)$ so the root receives weight $p^0=1$ and adjoining a root multiplies all descendant terms by $p$. Substituting $x=pz$ and $y=1-p$ (which agrees with $p=1-y$ and makes $p$ the integration variable), every monomial of $D_F$ carries a factor of $x$, so $D_F(pz,1-p)/p=\sum_v p^{d(v)-1}zP_{F_v}(pz,1-p)$ has a removable singularity at $p=0$. Integrating over $p\in[0,1]$ and noting that every bonsai has one record at its root gives (1). This uses all strict ancestors in the record test, as required in [§2 of the paper](https://arxiv.org/pdf/2612.18870v1#page=4).

## 2. Three input forests

Let $L=B(\varnothing)$ be a leaf, let $Q=B(L)$ be a two-vertex path, and put $\ell=P_L=x+y$. Choose any rooted forest $K$ of order $k$, including the empty forest when $k=0$. Define
$$
 H=L B(QK),\qquad S=LH=L^2 B(QK),\qquad T=Q B(L^2K).
$$
All the powers of forests here mean repeated disjoint copies. Since $P_Q=y+x\ell$, the terms involving $P_K$ cancel in
$$
 P_S-P_T=y(\ell^2-P_Q)=y^2(\ell-1).
$$
Take
$$
 F_1=B(S),\qquad F_2=L B(H),\qquad F_3=B(T),
 \qquad a_j=P_{F_j}.
$$
Each forest has order $s=6+k$. The second forest has two components. Directly from the recurrence,
$$
\begin{aligned}
 a_2-a_1&=y(\ell-1),\\
 a_3-a_1&=-xy^2(\ell-1),\\
 a_3-a_2&=-y(\ell-1)(1+xy).
\end{aligned}                                                    \tag{2}
$$
In particular, none of these differences depends on $K$.

## 3. Six branches from the permutations of three columns

Build the following array of forests and the corresponding array of their $P$-polynomials.
$$
 G=\begin{pmatrix}
 F_1&F_2&F_3\\
 B(LF_1)&B(LF_2)&B(LF_3)\\
 B(F_1)&B(F_2)&B(F_3)
 \end{pmatrix},
 \qquad
 M_{\bullet j}=\begin{pmatrix}a_j\\ y+x\ell a_j\\ y+xa_j\end{pmatrix}.
$$
For $\sigma\in S_3$ let
$$
 R_\sigma=B\left(\prod_{i=1}^3 G_{i,\sigma(i)}\right),
 \qquad u_\sigma=\prod_{i=1}^3 M_{i,\sigma(i)}.
$$
Let $\Sigma_+$ and $\Sigma_-$ consist of the even and odd permutations, respectively. For each sign, let $V_\pm$ be the forest of the three $R_\sigma$ with $\sigma\in\Sigma_\pm$ and put $U_\pm=B(V_\pm)$. Write $\Delta$ for even minus odd. Let $e_j$ denote the elementary symmetric polynomial of degree $j$ in the three $u_\sigma$ of a given parity.

In one-line notation, the even choices are $123,231,312$ and the odd choices are $132,213,321$.

The three rows of $M$ lie in the span of $(1,1,1)$ and $(a_1,a_2,a_3)$, so $\Delta e_1=\det M=0$. Each cell of $G$ occurs precisely once for each parity, because each fixed row-to-column assignment has one even and one odd completion. Hence $\Delta e_3=0$. The same observation and the formula
$$
 D_{R_\sigma}=x u_\sigma + p\sum_{i=1}^3 D_{G_{i,\sigma(i)}}
$$
give $D_{V_+}=D_{V_-}$. Since $P_{U_\pm}=y+xP_{V_\pm}$ and $D_{U_\pm}=xP_{V_\pm}+pD_{V_\pm}$, subtracting the two parities gives $\Delta D_U=x\Delta P_V+p\Delta D_V=x\Delta P_V=\Delta P_U$. Therefore
$$
 \Delta D_U=\Delta P_U
   =x\left(\prod_{\sigma\in\Sigma_+}(y+xu_\sigma)-\prod_{\sigma\in\Sigma_-}(y+xu_\sigma)\right)
   =x^3 y\,\Delta e_2.                                     \tag{3}
$$

The remaining difference is a determinant. Replace each entry of $M$ by the product of the other two entries in its column. In the determinant of the resulting matrix the term for $\sigma$ is, apart from the sign, the product of the six cells outside its three chosen cells. These are precisely the cells used by the other two permutations of the same parity. Thus the determinant equals $\Delta e_2$. Its column at $a_j$ is
$$
 \begin{pmatrix}
 (y+x\ell a_j)(y+x a_j)\\
 a_j(y+x a_j)\\
 a_j(y+x\ell a_j)
 \end{pmatrix}
 =
 \begin{pmatrix}
 y^2 & xy(\ell+1) & x^2\ell\\
 0 & y & x\\
 0 & y & x\ell
 \end{pmatrix}
 \begin{pmatrix}1\\a_j\\a_j^2\end{pmatrix}.
$$
Taking determinants and using (2) gives
$$
 \Delta e_2=xy^3(\ell-1)(a_2-a_1)(a_3-a_1)(a_3-a_2)
           =x^2 y^7(\ell-1)^4(1+xy).
$$
In particular, (3) becomes
$$
 \boxed{\Delta D_U=\Delta P_U=x^5 y^8(x+y-1)^4(1+xy).}        \tag{4}
$$

## 4. Join the roots

Connect the roots of $U_+$ and $U_-$ by one edge. Root the result at one endpoint or the other. The two rooted trees are
$$
 W_+=B(V_+ U_-),\qquad W_-=B(V_- U_+).
$$
The two descriptions use the same underlying unrooted tree. Every $R_\sigma$ has $1+s+(s+2)+(s+1)=3s+4$ vertices, so each $U_\pm$ has $9s+13$ and each $W_\pm$ has $18s+26=134+18k$.

Expanding $P_{U_\pm}=y+x P_{V_\pm}$ cancels the common product $P_{V_+}P_{V_-}$, giving
$$
 \Delta P_W=y\Delta P_U.
$$
This is a nonzero polynomial by (4). A root-preserving isomorphism would preserve $P$, so the two rootings are nonisomorphic. On the other hand, using $D_{V_+}=D_{V_-}$ and (4),
$$
 \Delta D_W=\Delta P_W-p\Delta D_U=(y-p)\Delta P_U.
$$
Insert $x=pz$, $y=1-p$ into (1). The difference of the expected-count polynomials is
$$
 E_{W_+}(z)-E_{W_-}(z)
 =z^5(z-1)^4\int_0^1
   p^8(1-p)^8\big(1+p(1-p)z\big)(1-2p)\,dp=0.
$$
The change of variable $p\mapsto1-p$ negates the integrand. This proves equality coefficient by coefficient, including the first and last orders. All higher orders have zero count in both trees. $\square$

**A structural check at order 134.** When $K$ is empty, both rootings have branch orders $22,22,22,67$. Exactly one branch of order 22 has four children at its root, with subtree orders $1,5,7,8$. The order-7 child has a unique child. That vertex has three children in $W_+$ and two in $W_-$. This gives a second certificate of nonisomorphism without any polynomials.

The result concerns the first moments in Conjecture 6.9. It does not assert equality of the joint laws in Conjecture 6.8 or the record-count laws in Conjecture 6.13.

## 5. More orders

**Corollary.** Such pairs also exist for every $n\ge164$ with $n\equiv 2\pmod 6$.

In the second and third rows of $G$, replace $B(LF_i)$ and $B(F_i)$ by $B(CF_i)$ and $B(EF_i)$ respectively, for forests $C,E$. The first determinant still vanishes, and both $\Delta e_3=0$ and $D_{V_+}=D_{V_-}$ carry over unchanged because each cell of $G$ still appears once in each parity class regardless of row contents. The coefficient matrix in the second determinant now has rows
$$
 (y^2,xy(P_C+P_E),x^2P_C P_E),\quad
 (0,y,xP_E),\quad (0,y,xP_C).
$$
Its determinant is $xy^3(P_C-P_E)$. Thus the only change in (4) is to replace one factor $\ell-1$ with $P_C-P_E$.

Take any forest $J$ of order $j\ge0$ and use the two singleton forests
$$
 C=B\big(L B(J)\big),\qquad E=B\big(B(LJ)\big).
$$
Both have order $3+j$. The recursions give $P_C-P_E=xy(\ell-1)$. The extra factor $xy=p(1-p)z$ preserves the symmetry required in the last integral and keeps the polynomial difference nonzero. The resulting order is
$$
 2\big(9s+10+3(|C|+|E|)\big)=164+18k+12j.
$$
Every nonnegative integer except 1 can be written as $3k+2j$ with $k,j\ge0$. The one missing order $170$ already occurs in the first construction at $k=2$. $\square$
