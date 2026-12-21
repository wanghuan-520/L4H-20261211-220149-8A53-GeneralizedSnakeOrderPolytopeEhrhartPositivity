# An alternating generalized snake with Ehrhart roots outside the conjectured disk

For the generalized snake word εLRLRLRLRL with nine letters after ε, let L(t) be the Ehrhart polynomial of its order polytope. Its dimension is 22. Set

$$
Q(t)=\frac{22!\,L(t)}{(t+1)(t+2)\cdots(t+12)}.
$$

The circle in Conjecture 5.1(2) of Lee, Vindas-Meléndez and Wang has radius $11/2$ for this word and, using the axis of symmetry in the statement, center $-13/2$. The printed absolute-value expression and the printed axis use opposite signs for the center. The counterexample uses the center on the stated axis. [Conjecture 5.1(2), arXiv:2411.18695v2](https://arxiv.org/pdf/2411.18695v2)

The alternating-word Delannoy formula gives Ehrhart numerator coefficients in increasing order

$$
(1,19,145,575,1289,1683,1289,575,145,19,1).
$$

Write these coefficients as $h_j$. Then $L(t)=\sum_{j=0}^{10}h_j\binom{t+22-j}{22}$, with each binomial interpreted as a polynomial. The same values for every integer $0\le t\le22$ result from counting the bounded weak labelings of the two chains directly, imposing the extra cross-chain comparison at each layer, and summing twice to adjoin the unique minimum and maximum. Since the degree is at most 22, this gives an independent check of the polynomial. [Braun and Jal, alternating-word Delannoy formula](https://arxiv.org/pdf/2607.00922)

Dividing the binomial terms by the twelve common factors and substituting $t=(-13+11w)/2$ gives the identity

$$
2^{10}Q((-13+11w)/2)=(121w^2-1)P(w^2),
$$
where
$$
P(s)=64103928525+436409183628s+1783854491342s^2
  +2006221970060s^3+1230634335821s^4.
$$

The polynomial $P$ has a root of modulus greater than one. For a real polynomial $p(s)=\sum_{k=0}^{d}a_k s^k$, define

$$
T(p)(s)=\frac{a_d p(s)-a_0 s^d p(1/s)}{s}.
$$

Suppose each complex root $r$ of $p$ has $|r|\le1$ and $|a_0|<|a_d|$. For $|s|>1$, the identity

$$
|s-r|^2-|1-\overline r s|^2=(|s|^2-1)(1-|r|^2)
$$

implies $|s-r|\ge|1-\overline r s|$. The real coefficients make the multiset of roots invariant under conjugation. Multiplying the inequalities therefore yields $|p(s)|\ge |s^dp(1/s)|$, and $p(s)\ne0$. It follows from the strict coefficient inequality that $a_dp(s)-a_0s^dp(1/s)\ne0$. Consequently, every root of $T(p)$ also has modulus at most one.

The first two steps of this transformation, dividing the coefficients by their positive greatest common divisor after each step, give the following coefficient lists in increasing order.

| Degree | Coefficients |
| --- | --- |
| 3 | 1595521156508662801473, 8128595727898367834497, 9534961322341184903635, 5899810761129904277611 |
| 2 | 584713286286467530684105969941321724098077, 772948588570324376746070793438642980200034, 576108558147812135225284940966165627587457 |

For the quartic and the cubic, the constant coefficient has smaller absolute value than the leading coefficient. The quadratic instead has constant coefficient strictly greater than its leading coefficient, so the product of the absolute values of its two roots exceeds one. This contradicts the hypothesis that the quartic has all roots in the closed unit disk. Taking a square root $w$ of any root $s$ of the quartic with $|s|>1$ gives a root $t=(-13+11w)/2$ of $L$ for which $|t+13/2|>11/2$.

The exact computations use integers and require Python 3.9 or newer. The accompanying scan reconstructs the Ehrhart quotient from the numerator recurrence and cross-checks the alternating-word values by direct label counting. The Schur certificate uses the coefficient lists above. Floating-point root magnitudes are unnecessary for the inequality.

Zijian Zeng's September 2026 preprint proves the nine-letter assertion in Theorem 1.1(1) and Section 4. Its displayed quartic R in equation (7) gives P(s)=R(121s) above, and the numerator coefficients agree term by term. Zeng uses a rational Rouché disk for this nine-letter case. The reconstruction here independently counts weak layer labelings and certifies the same root-location failure using two exact Schur reductions. The ten-letter instance εLRLRLRLRLR in his Theorem 1.1(2) uses center −7 and radius 6. [Zeng's fixed public manuscript](https://github.com/ArtificialZeng/AI-Has-Taste/blob/ff1f8cbf2c19cdcc8f8f53630181478bb9acd125/pdfs/BigMac1/BM1-AF03-P13_Exact_counterexamples_to_an_Ehrhart_root_disk_conjecture_for_generalized_snake_posets.pdf) · [DOI](https://doi.org/10.2139/ssrn.7407318)
