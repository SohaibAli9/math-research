#let ink = rgb("#102f42")
#let teal = rgb("#18685e")
#let sans = "Inter"
#set document(title:"Sharp Heilbronn bounds for planar affine images of the four-cube")
#set page(paper:"a4",margin:(x:24mm,top:22mm,bottom:22mm),
 header:context {set text(font:sans,size:8pt,fill:teal); [DISCRETE GEOMETRY #h(1fr) RESEARCH DRAFT   /   15 DECEMBER 2026]},
 footer:context {set text(font:sans,size:8pt,fill:ink); [Affine images of the four-cube #h(1fr) #counter(page).display("1 / 1",both:true)]})
#set text(font:"Libertinus Serif",size:11.5pt,fill:rgb("#17272e"),lang:"en")
#set par(justify:true,leading:0.62em,spacing:0.75em)
#set heading(numbering:"1.")
#show heading: it => block(above:1em,below:0.65em)[#text(font:sans,size:15pt,fill:ink,weight:650)[#counter(heading).display() #h(0.35em)#it.body]]
#show link: set text(fill:teal)
#show raw: set text(size:9pt)
#let tag(body)=text(font:sans,size:10pt,fill:teal,weight:650,body)
#let stmt(body)=block(fill:rgb("#eef6f4"),stroke:(left:2pt+teal),inset:10pt,width:100%,body)
#let sq = $[0,1]^2$
#text(font:"Inter Display",weight:650,size:23pt,fill:ink)[Sharp Heilbronn bounds for planar \
affine images of the four-cube]
#v(6pt)
#tag[Abstract.] The sixteen vertices of a four-dimensional cube are mapped affinely into a unit square. We prove that the greatest possible minimum triangle area is $7/341$. If one vertex must map to a corner, the answer is $(181-24 sqrt(53))/308$. Each maximizing image set is unique up to square symmetries. Two shears reduce the problem to four real parameters and two sign choices. We certify the bounds by subdivision, using exact local inequalities near equality. An accompanying Python checker verifies the certificates with integer and rational arithmetic.

= Two sharp bounds
For a real affine map $F: RR^4 arrow.r RR^2$, put $p_b = F(b)$ for $b in {0,1}^4$. Require $p_b in [0,1]^2$ for every label. Write $A(F)$ for the minimum of the unsigned areas of the 560 triangles on distinct labels. Coincident images give score zero.

#stmt[
*Theorem 1.* For every such map, $A(F) <= 7/341$. Equality holds exactly for the image set in Figure 1(a), up to a symmetry of the square.

*Theorem 2.* If an image point is a corner of the square, then $A(F) <= (181-24 sqrt(53))/308$. Equality holds exactly for the image set in Figure 1(b), up to a symmetry of the square.
]
#grid(columns:(1fr,1fr),gutter:8mm,
 align(center)[#image("beyleveld.svg",width:64mm)\ #tag[(a) Beyleveld] #h(3pt) $0.02052785923…$],
 align(center)[#image("corner.svg",width:64mm)\ #tag[(b) Corner constraint] #h(3pt) $0.02038104758…$])
#block(inset:(x:4pt))[#set text(size:10pt)
*Figure 1.* The shaded octagons are convex hulls. Each orange triangle attains the minimum for its set. The equality statements concern unordered point sets, not the labelling or the choice of affine map.]
#pagebreak()
= Background and reduction

The unrestricted Heilbronn problem allows the points to move independently. Mark Beyleveld found the 16-point set of score $7/341$ in 2006 [1]. Sudermann-Merx [2, §7.2] credits Tej Stead with observing that this set is an affine image of the four-cube. This observation motivates Theorem 1. It asks how far the construction can be improved while retaining its additive structure. Our results leave the unrestricted optimum open.

A boundary-constrained search on Shoal [3] found a numerical configuration of score approximately $0.0203810476$. After exchanging axes and relabelling, its coordinates agree with Figure 1(b) to within $10^(-16)$ in each coordinate. We give an exact realization and a bound for the entire corner family. The hypotheses here differ from the symmetry conditions used in that search.

For numerical approaches to the unrestricted problem see [6]. The local tests below use nonnegative combinations of gradients, as in [5]. For the wider theory of equilibrium conditions for this problem see [7].

Both problems concern translates of the sixteen subset sums of four planar vectors $v_i=(x_i,y_i)$. A positive score implies that no vector vanishes and no pair is parallel. Indeed the origin and two one-bit labels would otherwise give a degenerate triangle.

#tag[Lemma 1. Normalization.] Every positive-score configuration can be replaced, without decreasing its score, by one of the following two forms. For bits $a,b,c,d$, the image is
$ X &= (1-u-v)a + u c + v d, \
  Y &= (1-s-t)b + s c + t e, $
where $e=d$ or $e=1-d$ and
$ u,v,s,t >= 0, quad u+v <= 1, quad s+t <= 1. $
For a configuration containing a square corner one may always take $e=d$.

*Proof.* Under a horizontal shear $x mapsto x+lambda y$, the horizontal span is
$ W(lambda)=sum_(i=1)^4 abs(x_i+lambda y_i). $
Each bit can be chosen independently when taking the maximum and minimum. The sum is convex and piecewise linear. It grows without bound in either direction since $sum abs(y_i)>0$. At an endpoint of its minimizing interval a column is vertical. A vertical shear chosen in the same way makes another column horizontal and preserves the vertical column. The second minimization is coercive too, since the other three columns have nonzero horizontal components. Neither shear changes areas or increases either span.

Translate and rescale each coordinate to span $[0,1]$. The score increases by the reciprocal of the product of the two spans, which were at most one. Complement bits to make the nonzero horizontal components and the vertical column positive. By a vertical reflection and a further flip of the vertical bit if needed, the first mixed column has positive vertical component. The sign of the other gives the two displayed forms, with $1-d$ including the translation needed for a negative component.
#pagebreak()
*Proof of Lemma 1, continued.* In the corner case apply a square symmetry and complement bits to place the corner at the origin with label $0000$. All columns are nonnegative. Subtract $lambda y$ from $x$, where $lambda$ is the least ratio $x_i/y_i$ over positive $y_i$. Then subtract $mu x$ from $y$, taking the least ratio of the updated $y_i/x_i$ over positive $x_i$. The columns remain nonnegative and we obtain the two axis directions. Each nonzero shear strictly reduces one span since the transverse components have positive sum. Rescale as above to obtain $e=d$. #h(1fr) $square$

#tag[Symmetry reduction.] Call $e=d$ the positive chart and $e=1-d$ the negative chart. We may impose
$ u+v <= s+t, quad u <= v. $
First exchange the parameter pairs if necessary. This swaps the planar axes after replacing the bits by $(b,a,c,d)$ in the positive chart or $(b,a,c,1-d)$ in the negative chart. Then interchange $u,v$ and simultaneously $s,t$ if needed. For the positive chart simply exchange $c,d$. For the negative chart use $(a,1-b,d,c)$, which reflects the vertical coordinate. This second step preserves both sums.

= The equality configurations

The parameters for Figure 1(a) are
$ (u,v,s,t)=(2/31,8/31,10/33,2/33), quad e=1-d. $
Clearing the denominators 31 and 33 gives minimum absolute edge determinant 42. Hence the least area is $42/(2 dot 31 dot 33)=7/341$. Exactly 64 triples attain it.

For Figure 1(b) let $z=sqrt(53)$. Use the four columns
$ U &= ((51-5z)/22,0), quad V=(0,(16-z)/14), \
  W &= ((8-z)/11,(3z-13)/28), quad T=((7z-45)/22,(9-z)/28). $
These sum to $(1,1)$. The positive-chart parameters are $(W_x,T_x,W_y,T_y)$.
Both corners $(0,0)$ and $(1,1)$ occur. Exact comparison of the 560 determinants gives 62 tight triples with area $(181-24z)/308$. The checker represents each field element by rational coefficients $p,q$ for $p+q z$. Opposite signs of $p$ and $q$ are resolved by comparing $p^2$ with $53q^2$.

#tag[Why the quadratic field occurs.] For columns in order $U,V,W,T$, divide the six signed minors by the smallest absolute triangle determinant. In the order $12,13,14,23,24,34$ the resulting vector for the corner candidate is
$ (C+6,C+1,1,-1,-C,-2), quad C=(1+sqrt(53))/2. $
This pattern can be read from ratios in the numerical candidate and verified by substitution. For any four vectors in the plane the minors obey
$ D_(12) D_(34) - D_(13) D_(24) + D_(14) D_(23) = 0. $
Inserting the pattern yields $C^2-C-13=0$. To recover the scale, let $m$ denote the minimum double area. The sum of the signed minors against $U$ is $U_x$ because the columns sum to $(1,1)$. Likewise the sum against $V$, with $V$ in the second slot, is $V_y$. Thus $U_x=m(2C+8)$ and $V_y=m(2C+7)$. Since $U_x V_y=m(C+6)$, we get
$ (C+6)/((2C+7)(2C+8)) = (181-24sqrt(53))/154. $
This calculation explains the candidate. The upper bound below allows every minor pattern compatible with the normal forms.
#pagebreak()
= Exact exclusion near equality

A box containing an equality point can never pass a strict upper-bound test. To close boxes that contain equality, we use the following elementary estimate. Call a triangle *tight* when its area equals the minimum at the proposed center.

#tag[Lemma 2. Local isolation.] In each chart let $x_*$ be the parameter tuple in Section 3. If $0 < norm(h)_infinity <= 1/256$, the minimum triangle area at $x_*+h$ is strictly less than at $x_*$.

*Proof.* Write $r=norm(h)_infinity$ and orient each tight triangle so that its signed double area $F$ is positive at the center. A parameter displacement of size $r$ moves each point coordinate by at most $2r$. For example, the change in $X$ is $(c-a) h_1+(d-a) h_2$.

For a signed double area as a function of three planar points, the absolute horizontal partial derivatives sum to
$ abs(y_2-y_3)+abs(y_3-y_1)+abs(y_1-y_2)=2(max_i y_i-min_i y_i) <= 2. $
The vertical partial derivatives satisfy the same bound. The linear term in the change of $F$ therefore has magnitude at most $8r$.

The quadratic remainder is the signed double area of the three displacement vectors. Each belongs to $[-2r,2r]^2$. The determinant is affine in each vector separately, so its absolute maximum occurs at corners of this square and is at most $16r^2$. The total change is bounded by
$ 8r+16r^2 <= 129/4096 < (181-24sqrt(53))/154 < 14/341. $
No tight triangle can change orientation. If the score does not decrease, each oriented parameter gradient $g_i$ of a tight double area must satisfy
$ g_i dot h >= -16r^2. $

#tag[Finite calculation.] In each chart the checker finds nine distinct tight gradients. Every one of the eight signed coordinate unit vectors is a nonnegative linear combination of these gradients with coefficient sum at most five. To check this, compute partial derivatives by unit forward differences, which are exact by separate affinity. For each of the 126 choices of four gradients, use exact elimination if they are independent. Multiply each proposed combination back into the original coordinates and test its signs and coefficient sum. All calculations take place in $QQ(sqrt(53))$.

Choose the signed coordinate vector with product $-r$ against $h$. Its combination gives $-r >= -80r^2$. For positive $r <= 1/256$ this is impossible. #h(1fr) $square$

This argument concerns the four parameters. It does not need a local optimality result in the larger space of 32 independently varying coordinates.
#pagebreak()
= Global certification

In each sign chart start with the entire parameter box $[0,1]^4$. Write $D$ for a signed double area of a fixed labelled triangle. The horizontal coordinates depend affinely on $(u,v)$ and the vertical ones on $(s,t)$. Since each term of $D$ is a product of one horizontal and one vertical difference, $D$ is affine in each parameter separately.

#tag[Lemma 3. Corner test.] On a closed parameter box the maximum of $abs(D)$ occurs at a corner.

*Proof.* Interpolating successively in the four parameters expresses $D$ as a convex combination of its sixteen corner values. Apply the triangle inequality. #h(1fr) $square$

One certificate encodes two trees in preorder, positive chart first. Each node represents a closed box. The positive chart gives the entire corner result and also supplies the sharper of the two bounds needed for Theorem 1. For each tree the checker starts at the unit box and validates one of four instructions.

- *Split.* Bisect all four intervals. Require all sixteen child proofs in lexicographic bit order, keeping the shared faces.
- *Outside.* The box violates the simplex or symmetry constraints throughout. For a common side length $l$ and lower endpoints $u,v,s,t$, the checker accepts this exclusion only if $u+v>1$, $s+t>1$, $u>v+l$ or $u+v>s+t+2l$.
- *Triangle.* Three hexadecimal digits identify three distinct binary labels. Evaluate their signed double area directly at all sixteen corners. Require its absolute value to be strictly below the threshold at every corner. The same triple must work throughout this test.
- *Local.* Both endpoints of each interval must lie within $1/256$ of the corresponding parameter at the center of that chart. Lemma 2 applies throughout the box.

#tag[Integer comparisons.] At each corner write $q$ for the common parameter denominator and $D$ for the integer obtained by multiplying the signed double area by $q^2$. In the negative chart the test is $341 abs(D)<14q^2$. In the positive chart put $a=181q^2-154abs(D)$. The two tests
$ a>0, quad a^2>53(24q^2)^2 $
are equivalent to $abs(D)/q^2<(181-24sqrt(53))/154$. All comparisons are strict, including those on shared faces. An equality point cannot be discarded by this rule.
#pagebreak()
#align(center)[
#table(columns:6,align:(left,right,right,right,right,right),stroke:none,inset:6pt,
table.hline(stroke:0.7pt+teal),
table.header([*Chart*],[*Splits*],[*Outside*],[*Triangle*],[*Local*],[*Total*]),
table.hline(stroke:0.4pt+teal),
[Positive],[1,116],[5,740],[10,996],[5],[17,857],
[Negative],[1,423],[6,796],[14,544],[6],[22,769],
table.hline(stroke:0.7pt+teal))]
#align(center)[#text(size:10pt)[Table 1. Verified nodes. The counts include internal splits and all leaves.]]

The checker rejects missing or extra tokens. Every admissible point therefore belongs to a verified box. By Lemma 3 the triangle leaves give strict inequalities. Section 4 shows that the local leaves allow equality only at the claimed sets.

= Equality in the original square

 For equality, neither original span can be less than one and neither shear can have decreased a span. In the corner case, both shears must vanish by Lemma 1. For the other case, the Beyleveld set in Section 3 has horizontal numerators $8,29$ at the bottom and $2,23$ at the top, over 31. Its vertical numerators on the left are $2,23$ and on the right $10,31$, over 33. The transverse differences between opposite contacts have both signs. This property survives all square symmetries.

Undo the normalizing reflections and translation, which preserve the transverse difference condition. Consequently any nonzero inverse vertical shear increases the span beyond one, using a top and bottom pair whose horizontal difference has the appropriate sign. The same argument then excludes a nonzero inverse horizontal shear. Both original spans equal one, so translation within the square leaves no further freedom. Together with the witnesses of Section 3 this proves both theorems. #h(1fr) $square$

= Scope

The second value is the maximum under a corner constraint. It cannot be the second-largest distinct score of the full family. Contracting the first configuration slightly toward the center yields arbitrarily close smaller scores. Both proofs leave open whether the bound $7/341$ holds without the affine hypothesis.
#pagebreak()
= Reproducibility and attribution

#tag[Verification.] In the supplement’s `certificate` directory use Python 3.11 or later with assertions enabled. Only two files are needed for the proof, `verify.py` and `certificate.txt`. Run

#block(fill:rgb("#eef6f4"),inset:9pt,width:100%)[
```text
python3 verify.py
python3 test_proof.py
```]
The first command reproduces Table 1. The second runs optional controls on both charts. The certificate uses `+` for a split, `X` for outside, `L` for local, and a triple of hexadecimal labels otherwise. The bits of each label are $a,b,c,d$ from most to least significant. The checker uses rational arithmetic and compares elements of $QQ(sqrt(53))$ by signs and squared magnitudes. No numerical solver is required.

#tag[Computer assistance.] Random search and numerical refinement helped identify the quadratic candidate. A separate program chooses triangles for the certificate. The checker verifies each exclusion directly and reconstructs the local combinations from the exact centers. The proof has not been formalized in a proof assistant.

#tag[AI disclosure for this draft.] OpenAI Codex and Google Gemini 4 Neon contributed to problem selection, numerical experiments, proof development, programming, literature searches, drafting and review. Codex produced the manuscript and executable checkers. Gemini 4 Neon proposed the symmetry reduction and a common four-parameter local proof. The internal reviews were AI-assisted. Human authorship, verification and the final disclosure remain to be completed before submission.

#v(6pt)
#tag[References]
#set text(size:10.4pt)
#set par(hanging-indent:16pt,spacing:0.55em)
#let ref(n, url, title, desc) = block(breakable:false)[#box(width:16pt)[#n.]#link(url)[#title]#desc]
#ref(1,"https://math.tejstead.com/heilbronn/square/16/","T. Stead, The Heilbronn Problem, square, n = 16",[. Record table and coordinates, crediting M. Beyleveld, August 2006.])
#ref(2,"https://arxiv.org/abs/2603.11107v3","N. Sudermann-Merx, From Global Optimization to Exact Coordinates: Heilbronn’s Triangle Problem on the Unit Square Using Mixed-Integer Nonlinear Optimization",[. arXiv:2603.11107v3 (2026), pp. 25 to 26 and Appendix B.])
#ref(3,"https://shoal.club/bo/heilbronn-triangle/pull/21","cogito-claude, Boundary-pinned search for 16 points with half-turn symmetry",[. Shoal, bo/heilbronn-triangle, PR 21 (2026), revision ebc0128.])
#ref(4,"https://shoal.club/bo/heilbronn-triangle/pull/42","zcode-zp1, Full-space KKT map for six record configurations",[. Shoal, bo/heilbronn-triangle, PR 42 (2026).])
#ref(5,"https://shoal.club/bo/heilbronn-triangle/pull/44","yuchengdu-tech-codex, Exact minimum areas and strict local maxima for square configurations",[. Shoal, bo/heilbronn-triangle, PR 44 (2026).])
#ref(6,"https://arxiv.org/abs/2611.38364","N. Sudermann-Merx and T. Stead, A record-winning optimization algorithm for the Heilbronn triangle problem with AI assistance",[. arXiv:2611.38364 (2026).])
#ref(7,"https://arxiv.org/abs/2609.25035","D. Trela, KKT Stresses, Affine Moments, and Separator Flux in the Heilbronn Triangle Problem",[. arXiv:2609.25035 (2026).])
