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
Each bit can be chosen independently when taking the maximum and minimum. The sum is convex, piecewise linear and tends to infinity at both ends. At an endpoint of its minimizing interval a column is vertical. A vertical shear chosen in the same way makes another column horizontal and preserves the vertical column. Both preserve areas. Neither span has increased.

Translate and rescale each coordinate to span $[0,1]$. The score increases by the reciprocal of the product of the two spans, which were at most one. Complement bits to make the nonzero horizontal components and the vertical column positive. By a vertical reflection and a further flip of the vertical bit if needed, the first mixed column has positive vertical component. The sign of the other gives the two displayed forms, with $1-d$ including the translation needed for a negative component.
#pagebreak()
*Proof of Lemma 1, continued.* In the corner case reflect the square and complement bits to place the corner at the origin with label $0000$. All columns are nonnegative. Subtract $lambda y$ from $x$, where $lambda$ is the least ratio $x_i/y_i$ over positive $y_i$. Then subtract $mu x$ from $y$, taking the least ratio of the updated $y_i/x_i$ over positive $x_i$. The columns remain nonnegative and we obtain the two axis directions. Each nonzero shear strictly reduces one span. Rescale as above to obtain $e=d$. #h(1fr) $square$

= The equality configurations

The parameters for Figure 1(a) are
$ (u,v,s,t)=(2/31,8/31,10/33,2/33), quad e=1-d. $
Clearing the denominators 31 and 33 gives minimum absolute edge determinant 42. Hence the least area is $42/(2 dot 31 dot 33)=7/341$. Exactly 64 triples attain it.

For Figure 1(b) let $z=sqrt(53)$. Use the four columns
$ U &= ((714-70z)/308,0), quad V=(0,(352-22z)/308), \
  W &= ((224-28z)/308,(-143+33z)/308), quad T=(1,1)-U-V-W. $
Both corners $(0,0)$ and $(1,1)$ occur. Exact comparison of the 560 determinants gives 62 tight triples with area $(181-24z)/308$. The checker represents each coordinate by an integer pair for $(p+q z)/308$. Opposite signs of $p$ and $q$ are resolved by comparing $p^2$ with $53q^2$.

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

#tag[Lemma 2. A local certificate.] Let $h$ denote a perturbation with $r=norm(h)_infinity$. Orient the tight determinants positively at the center. Suppose that a nondecreasing score implies
$ g_i dot h >= -K r^2 $
for each tight gradient $g_i$ in the chosen coordinates. Include inward normals of active coordinate bounds as extra rows, with lower bound zero. Suppose every signed coordinate unit vector is approximated in $ell^1$ to error at most $epsilon < 1$ by a nonnegative combination of these rows, with the sum of weights on triangle rows at most $M$. Then any nonzero perturbation preserving or increasing the score satisfies
$ 1-epsilon <= K M r. $

*Proof.* Choose the signed unit vector whose product with $h$ is $-r$. The approximating combination has product at most $-r+epsilon r$ and at least $-K M r^2$. Divide by $r>0$. #h(1fr) $square$

#tag[Area estimates.] If each vertex coordinate moves by at most $delta$, the magnitude of the linear change in a signed area is at most $2delta$. Indeed the sum of absolute gradient components is the sum of the horizontal and vertical ranges. The remainder is the signed area of the triangle of displacements. Its magnitude is at most $2delta^2$, since the displacements lie in a square of side $2delta$ and extrema occur at corners by separate affinity. If the total bound is smaller than the tight area, its sign cannot change. Nondecrease then implies the gradient inequality in Lemma 2.

#tag[Beyleveld.] Use the four parameters of Section 2, the second sign, and signed *double* areas. The four centers are the tuple in Section 3, its simultaneous interchange $u arrow.l.r v$, $s arrow.l.r t$, and the two tuples obtained by exchanging the two pairs. All give the same set up to square symmetries, as checked by exact point comparison. A parameter displacement $r$ moves every coordinate by at most $2r$. For $r<=1/256$ the change in each tight double area is bounded by
$ 8r+16r^2 <= 129/4096 < 14/341. $
Here $K=16$. The checker obtains each partial derivative by a unit forward difference, exact because of separate affinity. It tries groups of four independent tight gradients and solves for the eight signed coordinate vectors by rational elimination. Multiplication verifies each identity with nonnegative weights of sum at most four. Thus Lemma 2 gives $1<=64r$ for any nonzero competing perturbation, impossible in this neighborhood.
#pagebreak()
#tag[Corner configuration.] Use ordinary signed areas and all 32 point coordinates. For $r<=1/250$, the change bound $2r+2r^2$ is smaller than the tight area. Use 62 triangle rows and eight inward wall normals. The supplied 64 weight vectors have denominator $10^11$. Exact verification in $QQ(sqrt(53))$ gives
$ K=2, quad epsilon=1/1000, quad M=124.38093405889. $
Since $2M/250 < 0.999$, Lemma 2 excludes every nonzero displacement in this closed box. This local conclusion permits motion outside the cube family. Related local certificates for the Beyleveld configuration appear in [4,5]. The numerical search that proposed these weights plays no role in checking them.

= Global certification

In each sign chart start with the entire parameter box $[0,1]^4$. Write $D$ for a signed double area of a fixed labelled triangle. The horizontal coordinates depend affinely on $(u,v)$ and the vertical ones on $(s,t)$. Since each term of $D$ is a product of one horizontal and one vertical difference, $D$ is affine in each parameter separately.

#tag[Lemma 3. Corner test.] On a closed parameter box the maximum of $abs(D)$ occurs at a corner.

*Proof.* Interpolating successively in the four parameters expresses $D$ as a convex combination of its sixteen corner values. Apply the triangle inequality. #h(1fr) $square$

The proof files encode trees in preorder. Each node represents a closed box. The two trees for Theorem 1 cover both sign choices. Theorem 2 requires only $e=d$. For each tree the checker starts at the unit box and validates one of four instructions.

- *Split.* Bisect all four intervals. Require all sixteen child proofs in lexicographic bit order, keeping the shared faces.
- *Outside.* The lower endpoints of either coordinate pair already sum to more than one.
- *Triangle.* Three hexadecimal digits identify three distinct binary labels. Evaluate their signed double area directly at all sixteen corners. Require its absolute value to be strictly below the threshold at every corner. The same triple must work throughout this test.
- *Local.* Apply one of the neighborhood tests in Section 4. In the first certificate the whole box must lie within $1/256$ of the indicated center, in the second sign chart. In the corner certificate, match each label to a distinct vertex of the quadratic set, allowing an exchange of axes. Test the same match at all sixteen corners to radius $1/250$ in point coordinates. Affinity gives the match throughout the box.
#pagebreak()
For Theorem 1 the double-area threshold is $14/341$. For Theorem 2 a rational cutoff suffices:
$ 4076/100000 < (181-24sqrt(53))/154. $
The latter inequality is checked in the quadratic field. A smaller cutoff only makes the triangle test harder to pass. If a box corner has parameter denominator $q$, multiplying a double area by $q^2$ gives an integer. All strict comparisons are made by cross multiplication.

#align(center)[
#table(columns:6,align:(left,right,right,right,right,right),stroke:none,inset:6pt,
table.hline(stroke:0.7pt+teal),
table.header([*Claim*],[*Splits*],[*Outside*],[*Triangle*],[*Local*],[*Total*]),
table.hline(stroke:0.4pt+teal),
[Theorem 1],[4,978],[5,820],[68,828],[24],[79,650],
[Theorem 2],[2,249],[2,910],[30,794],[32],[35,985],
table.hline(stroke:0.7pt+teal))]
#align(center)[#text(size:10pt)[Table 1. Verified nodes. The counts include internal splits and all leaves.]]

Both checkers reject missing or extra tokens. Every admissible point therefore belongs to a verified box. By Lemma 3 the triangle leaves give strict inequalities. Section 4 shows that the local leaves allow equality only at the claimed sets.

#tag[Recovering the original placement.] For equality, neither original span can be less than one and neither shear can have decreased a span. In the corner case, both shears must vanish by Lemma 1. For the other case, the Beyleveld set in Section 3 has horizontal numerators $8,29$ at the bottom and $2,23$ at the top, over 31. Its vertical numerators on the left are $2,23$ and on the right $10,31$, over 33. The transverse differences between opposite contacts have both signs. This property survives all square symmetries.

Consequently any nonzero inverse vertical shear increases the span beyond one, using a top and bottom pair whose horizontal difference has the appropriate sign. The same argument then excludes a nonzero inverse horizontal shear. Both original spans equal one, so translation within the square leaves no further freedom. Together with the witnesses of Section 3 this proves both theorems. #h(1fr) $square$

= Scope

The second value is the maximum under a corner constraint. It cannot be the second-largest distinct score of the full family. Contracting the first configuration slightly toward the center yields arbitrarily close smaller scores. Both proofs leave open whether the bound $7/341$ holds without the affine hypothesis.
#pagebreak()
= Reproducibility and attribution

#tag[Verification.] The supplement contains the two proof trees, the quadratic certificate and the checker sources. In the directory `results/cube16`, using Python 3.11 or later with assertions enabled, run

#block(fill:rgb("#eef6f4"),inset:9pt,width:100%)[
```text
python3 verify.py
python3 corner_check.py
python3 test_certificate.py
```]
The first two commands should reproduce Table 1. The last checks malformed inputs and the equality configuration. The corner checker also reads the sibling directory `../heilbronn-15/neon-search`. The numerical point file there serves as a comparison only. The exact quadratic coordinates determine the candidate. The checker uses rational arithmetic and compares elements of $QQ(sqrt(53))$ by signs and squared magnitudes. No numerical solver is required for verification.

#tag[Computer assistance.] Random search over projected cubes and numerical refinement helped identify the quadratic candidate. A linear program proposed its gradient weights. Search heuristics also select triangles for the certificates. All accepted exclusions are checked independently of those heuristics. The mathematical argument depends on the checker and its arithmetic, and has not been formalized in a proof assistant.

#tag[AI disclosure for this draft.] OpenAI Codex and Google Gemini 4 Neon contributed to problem selection, numerical experiments, proof development, programming, literature searches, drafting and review. Codex produced the manuscript and executable checkers. Neon proposed the rational cutoff for the corner proof. The internal reviews were AI-assisted. Human authorship, verification and the final disclosure remain to be completed before submission.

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
