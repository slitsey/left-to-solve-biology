# Matching reverse-complement palindromes

Let $m\ge1$ and let the alphabet have even size $q\ge2$,
with a fixed-point-free involution on the letters.
Write $R$ for reversal followed by that involution. Match the $q^m$
words $P=R(P)$ of length $2m$ in distinct pairs. Each endpoint earns
$\ell-m$, where $\ell$ is the longest proper suffix of one word equal
to a prefix of the other, measured in letters. Write $s_m(q)$ for the
maximum total. We allow length zero. An overlap at length $\ell$ means
that the two suffixes of length $\ell$ are related by $R$, so the
score is symmetric.

## 1. A recursion without complementation

Write $x^*$ for ordinary reversal. Call a nonempty word **marked** if
it has even length and equals its ordinary reversal. Set $S(x)$ at
length $2m$ equal to the indicator of a mark. Work down to length one,
putting
\[
 A(x)=\sum_a S(ax),\qquad B(x)=\sum_a S(xa),\qquad
 S(x)=
 \begin{cases}
 2\lceil A(x)/2\rceil&\text{if marked},\\
 \max(A(x),B(x))&\text{otherwise}.
 \end{cases}
\]
Then for any letter $a$,
\[
                 s_m(q)=m q^m-q S(a).
\]

**Proof.** Process overlaps from $2m-1$ down to zero, matching as many
remaining endpoints as possible at each length. To see optimality,
take a desired pair $P,Q$ at the current length $h$. If an optimal
completion pairs them with $U,V$ respectively at lengths $i,j\le h$,
then $U,V$ admit length at least $i+j-h$. Indeed in the common
length-$h$ block (suffix of $P$, prefix of $Q$), the last $i$
letters start $U$ and the first $j$ end $V$. Their intersection, if
nonempty, ends $V$ and starts $U$. Thus exchanging the two pairs
costs nothing. Induct on the choices, since no longer edge remains
after a maximal matching at its length.

First use the same recursion with marks defined by $x=R(x)$.
Let $c(x)$ count survivors with suffix $x$ just after its length is
processed, starting at length $2m$ with all endpoints. Define $S(x)$
as the sum of $c(y)$ over all $y$ beginning with $x$, including $x$.
Thus $c(x)=S(x)-B(x)$, taking missing levels as zero. The incoming
count is
\[
 n(x)=\sum_a c(ax)=A(x)-\sum_{a,b}S(axb).
\]
By descending induction $S(x)=S(R(x))$. Indeed the double sum is
unchanged by $R$ and $A(R(x))=B(x)$ by the longer levels. Off a mark,
$c(x)=\max(0,n(x)-n(R(x)))$, giving the maximum rule and symmetry.
At a mark the double sum is even. Nonfixed terms pair off, and the
$q$ fixed terms are all ones at the top or all even by induction
below it. Hence $c(x)$ is the remainder of $A(x)$ modulo two, giving
the rounding rule. An endpoint matched at length $\ell$ contributes
to $\sum_a S(a)$ once at each length above $\ell$, hence $2m-\ell$
times.

Finally substitute the complement at every even position of each
argument. This turns the mark test into ordinary even palindromicity.
By induction the transformed values are invariant under every
permutation of letters. Indeed right extensions merely permute the
summation index, and left extensions also complement the old argument,
which has no effect by permutation invariance at the next level.
This proves the stated recursion and the equality of letter values.
The ordinary recursion also gives $S(x)=S(x^*)$ by induction,
since reversal interchanges the two sums.

## 2. Where a parity exception must occur

Call an end of a word free if no marked block starts there (reading
inwards). For $m\ge2$, if
\[
       s_m(q)/q\not\equiv [m\text{ is a power of two}]\pmod2,
\]
then there is a word $x$ of length **less than $m$** whose left end
is free and whose right end is not, with $A(x)-B(x)$ positive and odd.
Moreover every marked suffix of this witness has length strictly
less than $2(m-|x|)$.

**Proof.** For $1\le |x|\le 2m$ let $U_m(x)$ count marked words of length $2m$ starting
with $x$ and having no proper nonempty marked prefix. In a marked
word, marked prefixes are precisely even-length borders (a border
is a prefix equal to a suffix). A shortest nonempty even proper
border has length at most $m$. Indeed a longer one gives an even
period $p<m$, and subtracting $p$ from the border length gives a
shorter positive even border by periodicity.

If both ends of $x$ are free and $l=|x|$, then $U_m(x)$ depends only
on $l$. For $m<l$ it vanishes, since a completion would put the
nonempty central marked block of length $2(l-m)$ at the right end
of $x$ (and $l>2m$ is impossible). For $m\ge l$,
\[
 U_m(x)=q^{m-l}-\sum_{l\le r\le m/2} U_r(x)q^{m-2r}.
\]
Indeed a shortest border of length $2r$ must exceed $l$ since the
left end is free, and $r<l$ would again force a marked suffix of $x$.
Choose the border with no shorter mark and then the arbitrary marked
middle, allowing the empty middle. Any shorter even border would
already be a marked prefix of the chosen border. This proves the
claim by induction. In particular $U_1(a)=1$ and for $m>1$ reduction
modulo two gives zero for odd $m$ and $U_{m/2}(a)$ modulo two for
even $m$.

At a marked word below the top $S\equiv U_m\equiv0\pmod2$.
At the top a marked word reached by appending to a left-free word
has $S=U_m=1$, since all its proper prefixes are unmarked.
Suppose no word of length below $2m$ with just its left end free
has positive odd $A-B$. Then
$S(x)\equiv U_m(x)$ whenever the left end is free. Descend on
length, starting with the immediate top level. Every $xa$ still has
free left end or is itself marked. Thus $B(x)\equiv U_m(x)$ by
partitioning completions. If the right end is free too, apply the same
argument to $x^*$ and use reversal symmetry of $S$ and the preceding
independence of $U_m$ to obtain $A(x)\equiv U_m(x)$. Otherwise the
absence of a witness gives $S(x)\equiv B(x)$. Apply this to a letter
and use section 1.

It remains to restrict the lengths. Undo the alternating
substitution, which preserves the free-end tests with marks now
defined using $R$. At length $h>m$ any incoming suffix has a marked
prefix of length $2(h-m)$ by reflection in its full word. At length
$m$ a left-free suffix $x$ has a potential partner with suffix $R(x)$.
That partner cannot have been used at any length $m+j$, $j>0$.
Indeed every half participating at positive score has a nonempty
marked suffix, as the next paragraph shows. This would give a marked
prefix of $x$. The partner is distinct since $x$ is left-free, and
each half occurs once. Thus $c(x)=0$ at these lengths, excluding a
positive difference.

**Positive overlaps.** Index each full word by its last half $w$, so
it is $R(w)w$. Write $p_i,s_i$ for prefix and suffix of length $i$
(in this paragraph and below $s_i(w)$ takes a word argument).
An overlap $m+j$ with $0<j<m$ between halves $w,v$ means
\[
 R(p_j(w))w=R(v)p_j(v).
\]
Comparing the two ends and the middle $d=m-j$ letters gives exactly
$w=a p_j(v)$ and $v=R(a)p_j(w)$ for some length-$d$ word $a$.
Hence $w,v$ are the length-$m$ prefixes of the repetitions of
$aR(a)$ and $R(a)a$ respectively. Each ends in a marked suffix.
Take the last block boundary strictly before the end, at distance
$t$ with $1\le t\le d$. The $t$ letters on either side form such a
suffix by reflection.

**The suffix bound.** Keep using reverse complementation. Suppose
$x$ has length $m-h$ with $h>0$ and a marked suffix of length $2r$
with $r\ge h$. We show that no half $w$ ending in $x$ can survive
the positive scores if $x$ is left-free. This suffices since the
incoming counts at shorter lengths come only from survivors.

Put $d=m-r$. The suffix condition gives $w=aR(s_r(a))$ with
$|a|=d$, so it has a candidate at gap $d$ by the preceding paragraph.
Place the full word $P=R(w)w$ on $[-m,m)$ and its candidate $Q$
on $[d-m,d+m)$, numbering letters by unit intervals. They agree on
$[-r,m)$. A mirror at $t$ means that reflected letters across the
cut $t$ are complements.

If $P$ survives, either $Q=P$ or $Q$ was taken at a smaller gap
$b<d$, since at a fixed gap the partner is unique. In the first
case the common interval has a mirror at $d/2$ by reflection in
the two copies of the same word (the overlap equals both a prefix
and a suffix of $P$). Its length is even since there are no fixed
letters. In the second case $Q$ is part of a doubly infinite word
with mirrors at $d+jb$ for every integer $j$, by the alternating
block description at gap $b$ about its centre $d$. Among these
cuts there is one $t$ with $0<t\le d/2$. For $b>d/2$ use $d-b$,
and otherwise use the first strictly positive cut.

Thus in either case there is an integer $0<t\le d/2$ giving a
mirror on $[-r,2t+r)$, which lies in the common interval. Together
with the mirror at zero in $P$ this makes $P$ on $[-r,2t+r)$
agree with the periodic repetition of its block $[0,2t)$.
Indeed the two reflections give equality at positions $i,i+2t$
for $-r\le i<r$. This repetition has mirrors at every multiple of
$t$. Take the first such multiple $s>h$. Then
$2s-h\le 2t+h\le 2t+r$, so $[h,2s-h)$ is a nonempty marked
prefix of $x$, a contradiction.

## 3. Growth for every even $q\ge4$

For fixed even $q\ge4$, as $m\to\infty$,
\[
                        s_m(q)=\Theta(mq^{m/2}).
\]
Throughout this proof marks use $R$.

**Upper bound.** A fold deletes the first $b$ letters if the first
$2b$ are marked, $b>0$. Let $D(w)$ count deletions in letters until
no fold remains. This is well defined. For two possible radii $i<b$,
after deleting $i$ one can still reach $b$ by the inner marked block.
Induction on length gives the same terminal word from both choices.
Appending cannot decrease $D$, and $D(ua)\le |u|+D(a)$. Indeed the
first fold crossing the cut after $u$ can be shortened symmetrically
to start at the cut and reach the same destination.

For each ordered matched pair use the adjusted score
$j+D(w)-D(R(v))$, where $j$ is the score. The adjustment sums to zero
since $R$ permutes the halves. If $j=-i\le0$, write $w=ua$ and
$v=zR(a)$ with $|u|=|z|=i$. The two inequalities for $D$ give adjusted
score at most zero. For $j>0$ use the positive-overlap description.
There are at most $\sum_{d<m/2} q^d=O(q^{m/2})$ ordered possibilities
with $j>d$, each worth at most $2m$.

For $0<j\le d$ we have $w=aR(s_j(a))$ and $R(v)=R(p_j(a))a$.
Folding the latter gives adjusted score $D(w)-D(a)$. If positive,
apply shortest folds to $w$ until the first whose marked block extends
past $a$. Such a fold is necessary since otherwise all deletions work
in $a$. Suppose $n>0$ letters of $a$ remain (each earlier fold left
at least half the then remaining letters). The crossing radius $b$
is at most $n$, since radius $n$ is available if $j\ge n$ and length
forces the bound otherwise. Put $e=2b-n$, so $1\le e\le j$.
The final $2e$ letters of this block are marked by reflection at the
end of $a$. Reflecting them in the block gives a marked prefix of
length $2e$. Minimality forces $e\ge b$, hence $b=n$ and $n\le j$.

For a fixed list of earlier radii of sum $t$, the $n$ remaining
letters determine $a$ by reversing the folds. Since $n+j=m-t$ and
$n\le j$, summing $q^n$ over possible $n$ costs $O(q^{(m-t)/2})$.
The lists avoid consecutive radii $2,1$, since in a block
$x y\bar y\bar x$ the next radius one would require $y=\bar x$,
so radius one was already possible. Here bars denote complements.
The sum of $q^{-t/2}$ over all lists is finite. Bound each part $i$
by weight $2^{-i}$, group successive parts in disjoint pairs and
allow a final singleton. Each pair has total weight at most
$(\sum_{i\ge1}2^{-i})^2-2^{-3}<1$. This proves the required count
$O(q^{m/2})$ of positive contributions, each at most $2m$.

**Lower bound.** At gap $d$ a loop requires $a=R(a)$ by comparing
the initial blocks, giving at most $q^{d/2}$ loops. The nonloops
are disjoint pairs because the block map $a\mapsto R(a)$ is an
involution and the initial block identifies its endpoint.
For even $m=2r$, pair the marked halves
$aR(a)$ with $R(a)a$ for $|a|=r$, earning at least $r$ by section 2.
At most $q^{r/2}$ loops are omitted. Outside these marked halves
pair by $R$ for score at least zero. Arbitrary final pairing of
leftovers costs at most $m$ per endpoint, giving the claim.

For odd $m=2r+1\ge3$ set $d=r+1$. Use the two families of halves having
a marked suffix or a marked prefix of length $2r$, respectively.
Both have size $q^d$. Their intersection has at most $q^2$ elements,
since composing the two reflections gives period two. Work with
separate copies for now.

On the suffix family use the positive overlaps with gap $d$ (score
$r$). These cover the family except at most $q^{d/2}$ loops, since
$aR(s_r(a))$ runs over the family. In the prefix family reserve
the $q^r$ words $aR(a)p_1(a)$ for $|a|=r$ and use gap $r$ (score
$d$), losing at most $q^{r/2}$ loops. The prefix family is indexed
bijectively by its length-$d$ suffix, since reflection determines
the first $r$ letters. Pair these indices by $R$ at score at least
$-r$, skipping pairs touching the reserve and fixed indices.
At most $q^r+q^{d/2}$ unreserved endpoints remain unmatched.

Discard edges meeting the intersection, costing $O_q(m)$ including
final repairs. Outside the union pair by $R$ at score at least zero,
since the union is invariant and $m$ is odd. Pair all remaining
endpoints arbitrarily, possible by even total size. Charging each
unmatched unreserved endpoint the extra $m-r=d$ below its baseline
$-r$, and absorbing the omitted positive loops and fixed indices,
gives a total at least
\[
 r q^d+d q^r-r(q^d-q^r)-d q^r-O_q(mq^{d/2})
 =r q^r-O_q(mq^{d/2}).
\]
This proves the lower bound.

## 4. A restriction on the divisor grammar

Consider expressions in a positive integer $k$ made from rational
constants, variables, sums, products, powers of two or four with
rational affine exponents in the variables, and sums binding a new
variable over the positive divisors of an existing variable. Suppose
$F$ is such an expression, integer-valued on the positive even inputs.

**Recurrence of residues.** Fix any power of two $M$. For every
sufficiently large $a$, for all sufficiently divisible positive $e$
(that is, multiples of some positive integer depending on $a$), there
are infinitely many odd primes $p$ with
\[
                   F(2^a p^e)\equiv F(2^a)\pmod M .
\]

**Proof.** Distribute products, renaming bound variables separately.
Each term is a sum over a finite rooted tree of variables $d_v$,
with root $k$ and each child dividing its parent. Products simply
join trees at the root. The summand has form
\[
       C\prod_v d_v^{b_v}\;2^{(c+\sum_v h_v d_v)/N},
\]
with $C$ rational, $b_v$ nonnegative integers, $c,h_v$ integers and
$N$ a common positive integer. We may discard individual summands
whose exponent numerator is not divisible by $N$. Indeed
$1,z,\ldots,z^{N-1}$ for $z=2^{1/N}$ are a rational basis of
$\mathbb Q(z)$ by Eisenstein at two, and this operation takes the
constant coordinate of a rational answer. Multiply $F$ by a common
positive denominator $D$ so the coefficients are integers. It
suffices to work modulo $H=M\,2^{v_2(D)}$ for $DF$, where $v_2$
counts factors of two.

Fix $a,e\ge1$. Write $d_v=2^{i_v}p^{j_v}$, with both labels weakly
decreasing down the tree, nonnegative, and root labels $a,e$.
For each assignment form the polynomial
\[
                   E(X)=c+\sum_v h_v2^{i_v} X^{j_v}.
\]
Keep only assignments for which $E$ is constant and $N\mid E(1)$,
and evaluate their summands at $p=1$. Call this rational sum
$T_a(e)$, including the multiplier $D$.

For infinitely many primes $p$, $DF(2^a p^e)-T_a(e)$ is an integer
multiple of $H$. To verify this, first consider all large odd primes.
After the coordinate projection, terms with $E(p)$ tending to positive
infinity are integer multiples of $H$. Those tending to negative
infinity have total tending to zero, since exponential decay beats
any polynomial in $p$, even if some terms are discarded. This total
has bounded denominator since the full answer is integral and the
constant-exponent terms have bounded denominator for fixed $a,e$.
It is therefore zero eventually. The remaining terms are a polynomial
in $p$ with dyadic rational coefficients. Taking $p\equiv1$ modulo
a sufficiently high power of two makes its difference from the value
at one a multiple of $H$. There are infinitely many such primes.
For modulus $2^s$, $s\ge1$, a prime factor of $u^{2^{s-1}}+1$ for
even $u$ has order of $u$ equal to $2^s$, and one can exclude any
finite list of primes by making $u$ divisible by them.

For fixed $a$, $T_a(e)$ is a rational polynomial for positive integer
$e$. Indeed, fix the binary labels $i_v$. The condition that $E$ be
constant depends only on the weak ordering of the $j_v$ together
with $0,e$. Each admissible ordering with $t$ distinct interior
levels occurs $\binom{e-1}{t}$ times. All other factors after
evaluation at one are independent of these labels. Write $T_a(0)$
for the polynomial continuation. Taking $e$ divisible by $H$ times
a common denominator of the polynomial coefficients makes
$T_a(e)-T_a(0)$ an integer multiple of $H$. In particular $T_a(0)$
is an integer.

We compare $T_a(0)$ with $DF(2^a)$. Fix a tree and binary labels.
The summand for $2^a$ is multiplied in $T_a(0)$ by the continued
count at zero of the assignments making $E$ constant. This multiplier
is an integer bounded independently of $a$, since
$\binom{-1}{t}=(-1)^t$ and the number of weak orderings is bounded.

Include a dummy vertex with labels $0,0$ for the constant $c$.
Among the distinct binary labels from $0$ to $a$ there is a gap
$[u,v]$ of size at least $a/n$, where $n$ is the number of original
vertices. Split the vertices into low ($i\le u$) and high ($i\ge v$).
The sum of absolute low weights $|h_w|2^{i_w}$ over low vertices $w$, counting the dummy
with weight $c$, is at most $K2^u$ for a fixed $K$, hence less than
$2^{v-1}$ for large $a$. All high weights are multiples of $2^v$.

If the high weights sum to zero, the multiplier is exactly one.
Indeed, constancy requires at every positive prime level that the
high and low weights sum separately to zero, by the gap. The high
weights then also sum to zero at level zero. Thus among high vertices
each group of equal labels must have weight zero. Among low vertices
the same holds after changing the dummy weight by subtracting the
total low weight, since its prime label is zero.
Within either class this condition is a finite union of equality
conditions. Take every partition into blocks of weight zero and
require equal labels within blocks, allowing different blocks to
coincide. The union is nonempty as a family of conditions since the
one-block partitions qualify.

By inclusion-exclusion it suffices to see that each nonempty
intersection of these systems of equalities has continued count one
at zero. Identify equal vertices and impose the weak tree inequalities,
also bounding every label between the dummy and the root. Collapse
cycles of inequalities. The root and dummy remain distinct since no
inequality directed from larger to smaller goes from low to high.
We have a finite partially ordered set with maximum and minimum
fixed at $e$ and zero. The count of weakly increasing assignments
to its other elements is polynomial even at $e=0$, where it is one.
Indeed, group these other elements by their ordered levels, allowing
the extremes as values. Each admissible ordered grouping into $t$
levels gives $\binom{e+1}{t}$ choices. Inclusion-exclusion of ones
now gives one, proving the assertion.

Otherwise $|E(1)|\ge 2^{v-1}\ge 2^{a/n-1}$. Consequently in the
difference $T_a(0)-DF(2^a)$ all surviving positive exponents give
multiples of $H$ for large $a$. The negative ones together tend to
zero since there are polynomially many binary assignments in $a$,
each with prefactor at most exponential in $a$. Their sum is an
integer by subtraction, so eventually zero. This proves the recurrence.

**Consequence for the question.** Let $L(k)$ be the least length of a
circular word on four letters containing $x$ or $R(x)$ for every word $x$
of length $k$. The matching identity is
\[
 2L(k)=4^k+(k/2)4^{k/2}-s_{k/2}(4)\qquad(k\ge2\text{ even}).
\]
It is proved in Lean on Left to Solve: see the reduction
`shortest-double-stranded-dna-all-kmers-even.R1` and the proofs of its
steps H1 and H2. (A matched pair with longest overlap $\ell$ contributes
$2(\ell-k/2)$ to $s_{k/2}(4)$, and there are $4^{k/2}$ palindromes.)
With it, an allowed
formula for $L$ would give the integer-valued expression
\[
 F(k)=\big(4^k+(k/2)4^{k/2}-2L(k)\big)/4=s_{k/2}(4)/4
\]
by section 1. Hence the power-of-two parity law for **four** letters
would disprove existence of the formula. In particular a positive
answer forces witnesses from section 2 for $q=4$ at arbitrarily
large $m$, by applying the recurrence modulo two.

## Observations only

* For $q=2,4,6$ the parity of $s_m(q)/q$ appears to detect powers
  of two for $m\ge2$.
* The stronger inequality $A(x)\le B(x)$ appears to hold whenever
  only the left end is free. A search found no
  exception through $m=21,10,8$ respectively. Allowing both ends
  to be free gives a numerical exception at $q=2,m=16$.

