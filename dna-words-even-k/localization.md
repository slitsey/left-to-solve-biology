# A localization of possible parity exceptions

The parity law is **not proved**. I prove the following bounds for
any even alphabet.
For a word $x$ of length $l<2m$ with no marked prefix,
\[
 \begin{array}{ll}
  A(x)\le B(x) &\text{if } m\le 2l,\\
  A(x)\le B(x) &\text{if } m=2l+1\text{ and }x
                         \text{ has a marked suffix}.
 \end{array}
\]
If both ends are free there is equality in the first range.

In particular a parity failure for four letters requires a word
on **exactly two letters**, with $3\le l\le(m-2)/2$, no marked
prefix, a marked suffix and $A(x)-B(x)$ positive and odd.
The extension sums are still computed on four letters.
Section 5 gives an exact sum for the parity error. Section 6 bounds
$A(x)-B(x)$ at a longest violation of the stronger inequality.

## 1. Definitions and the counting interpretation

Let $m\ge2$ and let the alphabet have even size $q$. Initially a mark
means a nonempty even palindrome under ordinary reversal. At length
$2m$ put $S$ equal to the mark indicator. At shorter positive lengths
put $A(x)=\sum_a S(ax)$ and $B(x)=\sum_a S(xa)$, with sums over
letters. At a mark put $S(x)=2\lceil A(x)/2\rceil$ and elsewhere put
$S(x)=\max(A(x),B(x))$. A free left end means no marked prefix,
including the word itself. Use the corresponding definition at the
right end. Letter permutations preserve $S$ by descending induction
since they preserve marks and permute the summation indices. Reversal
also preserves $S$ by descending induction, since it interchanges the
two sums and fixes each mark.

For the proof of the length bound it is convenient to pair the letters
arbitrarily in disjoint pairs. Write $\bar a$ for the partner of $a$
and $R$ for reversal followed by applying the partner map to every
letter. In Sections 1–4 we now use $R$-marks, meaning nonempty words
$w=R(w)$. They necessarily have even length. Use the same recursion
and free-end definitions with these marks.

Here is why this change is valid. Apply the partner map in positions
$2,4,6,\ldots$ of a word, counting from one. Denote this operation by
$T$. On an even block the reflected positions have opposite parities,
so the block is an ordinary mark before $T$ exactly when it is an
$R$-mark afterwards. This works at every offset. The new value at
$Tx$ equals the old value at $x$, by descending induction. For the
right sum the new last letter ranges over the alphabet. For the left
sum the corresponding old words are $a\bar x$ as $a$ varies, since
prepending changes all old position parities. Their sum is the old
left sum by permutation invariance. This proves the induction and
also transfers the two sums separately.

Start with one object for every length-$2m$ mark. At each length
$L=2m-1,\ldots,1$ use the length-$L$ suffixes of the remaining
objects. Pair as many as possible with mutually $R$-related suffixes,
always using distinct objects, and remove the pairs. Let $c(w)$ be
the number with suffix $w$ just after processing its length. At the
top let $c$ be the initial indicator. Then
\[
                    c(w)=S(w)-B(w),
\]
with missing longer levels counted as zero. To prove this, the
recursion is invariant under $R$ by descending induction just as for
ordinary reversal. Given the identity at longer words, the incoming
number is
\[
  n(w)=\sum_a c(aw)=A(w)-\sum_{a,b} S(awb).
\]
The double sum is unchanged under $w\mapsto R(w)$ by symmetry, so
$n(w)-n(R(w))=A(w)-B(w)$. For a nonmark the remaining count is the
positive part of this difference. At a mark the double sum is even.
The nonfixed terms pair under $R$ and the fixed terms are
$S(aw\bar a)$, even below the top and $q$ ones at the top if that
level is present. Thus the remaining count is $A(w)\bmod 2$ in
$\{0,1\}$, as required since $A(w)=B(w)$. This completes the
induction. In particular at a nonmark the desired inequality is
equivalent to $c(w)=0$.

Index a full object by its last $m$ letters $w$, so the object is
$R(w)w$. The condition for matching two objects at length $L$ is
that the suffix of the first of length $L$ equals the prefix of the
second of that length, because the second object is fixed by $R$.
Call $j=L-m$ the score. A word longer than $m$ appearing as a suffix
of an object always begins with a mark of length $2(L-m)$ by symmetry
about the middle of the object. This proves the claim for $L>m$.

## 2. Positive scores

Use two copies of the length-$m$ words, called sources and targets.
A source $w$ stands for the object $R(w)w$. A target $v$ stands for
the object $vR(v)$, so a single object has source label $w$ and
target label $R(w)$. When two objects are removed by the pairing
algorithm, record both directed matches, one in each order.

For $0<j<m$, set $d=m-j$. An overlap from $w$ to $v$ at score $j$
is exactly
\[
         R(\operatorname{pre}_j w)\,w
                  =v\,R(\operatorname{suf}_j v),
\]
where $\operatorname{pre}_j$ and $\operatorname{suf}_j$ take the
indicated numbers of initial and final letters. Comparing the middle
$d$ letters and both ends, this is equivalent to
\[
       w=a R(\operatorname{suf}_j v),\qquad
       v=R(\operatorname{pre}_j w)a,\qquad |a|=d .
\]
Writing $b=R(v)$ gives $w=a\operatorname{pre}_j b$ and
$b=R(a)\operatorname{pre}_j w$. Thus $w,b$ are the length-$m$
prefixes of the repetitions of $aR(a)$ and $R(a)a$, respectively.
These repetitions solve the equations and the equations determine
successive blocks of $d$ letters, with a possible final partial block.
In particular a score determines at most one partner for any given
object. The objects coincide exactly when $a=R(a)$ by their first
blocks and these repetitions.

A prefix fold deletes $i$ initial letters when the first $2i$
letters are marked, $i>0$. The target $v$ can be folded down to $a$,
deleting $j$ letters. Indeed $v$ ends in the block $a$ and reading
backwards from that block the preceding blocks are alternately
$R(a),a$, with a possibly partial first block. This follows by
applying $R$ to the description of $b$. The partial first block
folds off against the beginning of the next block, and each whole
block before $a$ folds off against the following block.

If $v=PZ$ with $Z$ free on the left, every sequence of prefix folds
deletes at most $|P|$ letters. A first fold passing the cut after
$P$ would have its center strictly after the cut. Trimming the same
number of letters from both ends of its palindrome to start at the
cut produces a nonempty marked prefix of $Z$. Consequently
\[
                           j\le |P|
       \quad\text{for every positive overlap into }PZ.
\]

We need one other elementary reflection fact. If $Z$ is free on the
left and $0<j<|Z|$, the word $Z R(\operatorname{suf}_j Z)$ is
free on the left. Otherwise a marked prefix of length $2i$ must
satisfy $|Z|<2i\le |Z|+j<2|Z|$. Put $e=2i-|Z|$.
The last $2e$ letters of this prefix form a mark by reflection
at the end of $Z$. Reflecting inside the prefix shows that its first
$2e$ letters are marked too. Since $0<e<i$, taking $i$ minimal
gives a contradiction.

Here is a fact about availability at large scores. Call $d$ a
candidate gap for $w$ if $w$ is the length-$m$ prefix of the
repetition of $aR(a)$ for some $0<|a|=d<m$, even allowing a
coincidence of the two objects in this test.

**Gap lemma.** If $2d\le m+1$ and $d$ is a candidate gap, the
object is removed at gap $d$ or earlier. Here earlier means a
smaller gap, since scores are processed from high to low.

To prove this, write $F$ for the two-sided repetition with $a$
starting at position zero. Use positions indexed by the integers,
and cuts immediately before the indicated positions. A mirror at
cut $i$ means that letters in positions $j,2i-1-j$ are partners.
The sequence $F$ has mirrors at $0,d$. Let $g$ be its least
positive mirror. Composing the mirrors at $0,g$ gives period $2g$,
so $F$ is the repetition of its length-$g$ initial block followed
by the $R$-image of that block. It has mirrors at every multiple
of $g$. The sequence for the proposed partner at gap $g$ is $F$
shifted by $g$. It too has least positive mirror $g$, because a
mirror strictly between $g$ and $2g$ would, by reflection about
$g$, give one strictly between $0$ and $g$. The two objects are
distinct. Otherwise the length-$g$ block equals its $R$-image,
so it has even length and the repetition has a mirror at $g/2$.

Neither object admits a smaller gap $k<g$. Indeed its associated
two-sided sequence has a mirror at $g$, and a candidate of gap
$k$ would give another sequence agreeing on the first $m$ letters
and of period $2k$. The latter has the mirror at $g$ throughout
$[g-k,g+k)$, since $g+k\le 2g-1\le m$. This interval contains
one position from each residue class modulo $2k$. Shifting a
position by $2k$ shifts its reflection by $-2k$, so this mirror
holds everywhere. The two sequences thus agree on $[0,g)$
and have mirrors at $0,g$, so they are identical. This contradicts
minimality of $g$. This proves the gap lemma, since $g\le d$.

Two consequences will be useful. First, a positive overlap of an
object with itself can never have that object still present at its
score. Indeed $a=R(a)$ makes $d/2$ a candidate gap, so the gap
lemma applies earlier. Second, no marked suffix of length $m$ or
$m-1$ can occur on an object remaining after the positive scores.
For a suffix of length $2j$ equal to one of those lengths, put
$d=m-j$. The word $w$ is its length-$d$ prefix $a$ followed by
$R(\operatorname{suf}_j a)$, so has candidate gap $d$ with
$2d\le m+1$.

## 3. Comparison with an auxiliary matching

Say that $P$ can be removed from $PZ$ if a sequence of prefix folds
leaves $Z$. For left-free $Z$ we use the following facts.

* The final word after folding as long as possible is unique. If two
  first folds have radii $i<j$, after the first $i$ letters have
  been deleted one can delete $j-i$ using the inner mark of the
  length-$2j$ prefix. The two choices therefore have a common
  descendant. Induction on length proves uniqueness.
* If $P$ can be removed, every suffix $P'$ of $P$ can be removed
  from $P'Z$. Follow a sequence removing $P$ until it reaches or
  passes the cut before $P'$. If it passes the cut, trim the
  crossing mark symmetrically so it starts at the cut and has
  the same center. Then use the rest of the sequence.
* If $P$ can be removed and $aPZ$ has a marked prefix, $aP$
  can also be removed. In fact a fold of radius $j$ on $aPZ$
  has the same destination as deleting $a$ and folding by $j-1$
  on $PZ$, with no fold needed for $j=1$. By uniqueness, the
  latter process can continue down to $Z$.

Let $x$ be left free, of length $l\le m$. Put $h=m-l$. For the
moment suppose that
\[
 c(y)=0\quad\text{for all longer left-free words }y.
 \tag{1}
\]
There is also a variant. If $x$ has a marked suffix we may require
(1) only for longer left-free words having a marked suffix. In
this variant impose the additional restriction below.

Take as labels the decompositions
\[
  PZ,\qquad Z=xQ,\quad |P|+|Q|=h,\quad Z\text{ left free},
             \quad P\text{ removable from }PZ.
\]
In the variant, every prefix of $Z$ of length at least $l$ must
have a marked suffix. Treat different decompositions as separate
labels even when their words coincide.
Write $p=|P|$ for the position of the specified occurrence, counting
the letters before it. Make a source and target copy of each label.
Join a source in position $p$ to a target in position $p'$ if there
is an overlap at score $p'-p$. Here the objects are defined as in
Section 2, and for the definition of this auxiliary graph only, the
overlap test allows the same object on both sides. This convention
gives an identity matching at score zero, using each label with
itself. We will check where the distinctness test matters.

The following observation applies to any remaining subsets of the
sources and targets. If the graph has a matching covering every
remaining source, greedy matching in decreasing score preserves
this possibility. In fact, suppose the next edge chosen goes from
$s$ to $t$ at score $j$. In a covering matching let $s$ go to
$t_1$, and if $t$ is used let its source be $s_1$. If the desired
edge is present there is nothing to change. If $t$ is unused,
redirect $s$ to $t$. Otherwise let the old scores be $i,k$,
respectively. They are at most $j$ if no higher-score edge remains.
The length-$(m+j)$ common block of $s$ and $t$ has a suffix of
length $m+i$ beginning the object for $t_1$, and a prefix of length
$m+k$ ending the object for $s_1$. Their intersection ends the
object for $s_1$ and begins the object for $t_1$. Its length is
$m+i+k-j$, which is positive since $i+k-j$ is exactly the position
of $t_1$ minus that of $s_1$, hence at least $-h$. This gives the
edge $s_1$ to $t_1$. The exchange proves the observation by
induction over the chosen edges. A maximal set at each score
leaves no available edge at that score.

We next specify which copies to delete before running this auxiliary
matching. Consult the actual directed matches at positive scores.
If a matched source label has no target label aligned at that
score, delete the source copy. If a matched target label has no
aligned source label, delete the target copy. In each case we mean
the label of the actual partner at the position prescribed by the
score. Call these deletions external. No copy belongs to two matches,
since an object is used only once and the score prescribes the other
label position.

For any target $v=PZ$, an incoming positive score $j$ is at most
$p$ by Section 2. If $j<|Z|$, the source word is obtained by deleting
$j$ initial letters of $P$ and appending $R(\operatorname{suf}_j Z)$
to $Z$. The extended $Z$ is left free by the reflection fact. The
remaining suffix of $P$ can be removed by the suffix property, and
its folds still work after extending $Z$. In the variant every new
prefix of the continuation has a marked suffix, by reflection at
the end of the original $Z$. Thus a source label exists at $p-j$.

If $j\ge |Z|$, the middle block $a$ in Section 2 ends in $Z$,
and the $j$ letters after $a$ in the source start with $R(Z)$.
The aligned continuation would therefore start with $Z R(Z)$,
which violates left freedom. Consequently the external target
deletions are exactly the actual incoming matches with
\[
                            |Z|\le j\le |P|. \tag{2}
\]

On the undeleted copies all actual internal positive matches can
now be chosen greedily. Indeed every available positive edge
between distinct objects is used at its score by the actual
algorithm, by uniqueness of the partner. A positive edge with
the same object on both sides cannot be available at its score,
by the gap lemma. More explicitly, at each score an undeleted
copy whose object was used earlier has already taken its internal
edge, since an external use would have caused its deletion. Each
internal match is still available at its score because neither
of its copies has any other actual use. Thus taking the internal
edges gives a maximal set at every positive score. After these
scores the remaining copies are exactly those whose objects
survived in the actual process.

At score $-i$ for $0\le i\le h$, group the available copies by
\[
                  PZ,\qquad Z=xQ,\qquad |P|+|Q|=h-i
\]
with the same conditions on $P,Z$ as before. A source in the
group has $i$ extra initial letters before $P$, and a target has
$i$ extra final letters after $Q$. Each group is a complete
bipartite graph, since the common word is exactly the required
overlap and the positions differ by $-i$. Conversely every edge
at this score occurs in such a group. The source position must
be at least $i$, and dropping its $i$ initial letters preserves
the removal condition by the suffix property. The other
conditions on $Z$ are unchanged on the source side. A target
whose trimmed word fails the removal condition has no group.
It cannot have a group at a later score either, since folds on
a shorter word would still work after appending letters.

In each group we want the auxiliary source remainder to be at
least $c(PZ)$ and the target remainder at most $c(R(PZ))$.
At $i=0$ the incoming counts agree with the actual ones by the
positive-score comparison. At $i>0$ the incoming auxiliary source
count is the sum of the preceding source remainders from
$(bP,Z)$ over letters $b$ giving a group. If a group is missing,
$bPZ$ is left free by the third removal fact. Thus $c(bPZ)=0$
by (1), also in the variant since $Z$ has a marked suffix. The
incoming auxiliary target count is the sum of preceding target
remainders from $(P,Zb)$ over the allowed letters. A target in
the present group was in such a group one step earlier, since
removability persists under appending and the other conditions
follow from its full label. The actual target sum includes all
letters, since $R(PZb)=\bar b R(PZ)$. Hence by induction the
incoming auxiliary source count is at least the actual count,
and the incoming target count is at most the actual count.

At a nonmark, taking a maximal matching now proves the comparison.
The remainders are the positive and negative parts of the incoming
difference, meaning $\max(d,0)$ and $\max(-d,0)$ for difference
$d$. At a mark the actual incoming counts agree.
If their common value is even, both actual remainders are zero,
and the auxiliary target remainder is zero as required. If it
is odd and the auxiliary counts agree, first delete one auxiliary
target. This is possible since both counts then equal that odd
value. If the actual value is odd and the auxiliary counts differ,
the source count already exceeds the target count. In both odd
cases maximal matching leaves at least one source and no target.
This proves the comparison in full.

At $i=h$ the group $(\varnothing,x)$, where $\varnothing$ denotes
the empty word, gives an upper bound for $c(x)$ by the total number
of uncovered sources. In particular, if after the external deletions
all sources can be covered, and no marked group needs a target
deletion, then $c(x)=0$ by the exchange observation.

**Application when $m\le2l$.** We prove $c(x)=0$ at length
$l$ by descending induction, starting with lengths above $m$ already
proved in Section 1. Condition (1) thus holds. If $m<2l$ there is
no external target deletion. If $m=2l$, (2) requires $Z=x$ and
$j=p=l$, so $v=R(x)x$. This source word is also used at a
positive score since it is marked of length $m$. Its position
$h$ cannot increase, so its source copy is deleted externally too.
Thus the identity matching covers every undeleted source.
A group word $PZ$ that is marked must have $|P|\ge |Z|$,
since otherwise trimming would give a marked prefix of $Z$.
Here this requires length $m=2l$, where the gap lemma gives
zero actual incoming count. This proves $c(x)=0$. Applying the
result to $R(x)$ gives equality of the sums when both ends are free.


## 4. The case $m=2l+1$ with a marked suffix

Here $x$ is left free with a marked suffix, so $l\ge3$. We can use
(1) by the preceding result. We use the main graph of Section 3,
without the additional restriction of the variant. Any marked
group has length at least $2l=m-1$, so by the gap lemma it needs
no deletion. We prove coverability after the external deletions.

In this section we describe strings in **ordinary reversal
coordinates**. Take the alternating substitution of Section 1,
using as position one the first letter of the specified $x$,
and continue it in both directions. Thus the specified word
has the same spelling in every label. This preserves the fold and freedom
tests. An aligned overlap is still an equality because the
specified occurrences have the same coordinates in the common
block. Every mirror in these coordinates is an ordinary reflection,
since the two positions it exchanges have opposite parity. All
statements about actual object availability refer to the original
$R$-objects. We write $v^*$ for ordinary reversal. In particular,
the test for candidate gap $d$ in these coordinates is that the
source word starts like the repetition of $a a^*$, $|a|=d$.
Indeed the alternating substitution turns each reflection into
ordinary reflection and preserves repetition with the even period
$2d$.

We have $h=l+1$. Condition (2) forces $Z=x$ and $j=l$ or $l+1$.
The possible external target labels therefore have position $h$.
For $j=l+1$ the middle block is $x$, and the target ends in
$x^*x$ by the repetition description. Its source is removed at
a positive score by the gap lemma, and hence externally since a
source in position $h$ cannot have an internal positive edge.

For $j=l$ the middle block is $b x$, where $b$ is one letter.
It is the suffix left after trimming $l$ letters from the target,
so $b$ must be removable from $b x$. Thus $b$ must be the first
letter of $x$. Denote the first two letters of $x$ by $A,B$,
where $A\ne B$. Write $F=(A\operatorname{pre}_{l-1}x)^*$.
By the target formula the sole remaining possible target loss is
\[
                            W= F A x .
\]
Its first $2l$ letters form $F F^*$. If the last two letters of
$x$ coincide, its last letter equals the first letter of $F$.
Thus $W$ has candidate gap $l$ and its source is removed
externally as well. This settles that case by the identity matching.

It remains to consider the case in which a shortest marked suffix
of $x$ has length $2r$ with $r\ge2$. In particular $l\ge 2r+1$.
We may assume that the target $W$ was deleted and its source was
not. We will move this one unmatched source to a label whose source
was deleted but whose target is available. This will repair the
identity matching.

### A way to move the unmatched source

Use a directed step from label $v$ to label $v'$ whenever the
source of $v$ has a graph edge to the target of $v'$. Starting
from $W$, one can reach any label $PZ$ for which $P$ is removable
by folds of radii **strictly less than $l$**. If the destination
is different from $W$, the intermediate labels can all have
positions less than $h$.

Indeed, start at $Z$ and undo the removals to build $PZ$ by
prepending reflections of initial blocks, of lengths
$i_1,\ldots,i_k$ in that order. To make a position-zero label $Y$,
start at $Z$ and append reflections of final blocks of lengths
$i_k,\ldots,i_1$ in that order. Each appending preserves left
freedom by Section 2. The length of $Y$ is $m$, and there is a
step $W\to Y$ at score $-h$, since $W$ ends and $Y$ starts with
$x$. Now successively remove $i_1,\ldots,i_k$ letters on the
right while prepending the reflections on the left as in the
construction of $PZ$. Each step has positive score $i_j$ by
the two overlap equations of Section 2. Indeed the letters dropped
were appended as the reflection of the preceding block of that
length, and the new initial letters reflect the old initial block.
All these blocks are shorter than $l$, so the two constructions
use the same letters as when performed on $Z$ separately. The
remaining right continuations are left free and the prepended
letters can still be folded off. Thus all intermediate words give
labels, and the positions increase from zero up to $|P|$.

If such a reachable label has its source deleted externally and
is different from the possible loss at $j=l+1$, the path suffices.
All targets on the path after its start are present, by the list
of possible losses and the position bound on intermediate labels.
Stop at the first externally deleted source. Use the edge from
each preceding label to the next target and keep the other identity
edges for surviving sources. The path has no repeated label since
positions after the first step strictly increase and the endpoint
is different from $W$. This covers all surviving sources.

### Finding the end of the path

Choose a positive integer $u$ of the same parity as $l$ as follows.

* For odd $l$ use $u=1$.
* For even $l$ and $r>2$ use $u=2$.
* For even $l$ and $r=2$, let $K$ be the number of consecutive
  $B$'s immediately after the first $A$ of $x$. Use the larger
  of two and the largest even integer at most $K$. Here $K\le l-4$,
  because the last four letters have the form $C D D C$ with
  $C\ne D$. In particular $u\le l-4$ and $u+2>K$.

Put $2n=l+2-u$. Consider the position-$h$ word
\[
            w=B^u A^{2n} B\,x[2:l],
\]
where $x[2:l]$ omits the first two letters. Use zero-based indices
in $w$. Its suffix of length $l$ is $x$, since $u+2n=l+2$.
This label is built by short inverse folds. Starting at $x$,
prepend $n-1$ copies of $A$ by unit steps, giving a beginning
$A^n B$. Prepend its reflection $B A^n$, and finally prepend
$u-1$ copies of $B$ by unit steps. The largest radius is
$n+1\le(l+3)/2<l$. The label is different from the possible
loss at $j=l+1$, because a word ending in $x^*x$ would have
$B$ at index $l-1$, where $w$ has $A$.

If $w$ was used at a positive score it is the desired externally
deleted source. It is not $W$, whose source was not deleted.
Otherwise it has an overlap at score $r$ by its
marked suffix of length $2r$. Its proposed target must have been
used at a larger score $k>r$. In fact a self-overlap is excluded
for a surviving word by Section 2, and an available partner would
have been taken. Write $b=k-r>0$.

Put the letters of $w$ on $[0,m)$, so that $x$ begins at $h$.
The proposed target object starts at $-r$ and agrees on
$[-r,m)$ with the reflection of the first $r$ letters of $w$
followed by $w$. Its center is at $m-r$. The actual incoming
overlap at score $k$ gives a mirror at $b$ on
$[-r,2b+r)$ in this target, since the first $2k$ letters of
the overlap are symmetric around the source object's center.
The target half of length $m$ ends with the left-free prefix of
$x$ of length $l-r$. The bound of Section 2 therefore gives
$k\le h+r$, or $b\le h$.

We claim that $2b\le u$. Suppose instead that $2b>u$.
If $b\le u$, the mirror pairs index $u$ carrying $A$ with
$2b-1-u$ carrying $B$. Thus $b>u$. The run of $A$'s is on
$[u,l+2)$, between two $B$'s, and $b\le l+1$. If $2b-u<l+2$,
the mirror pairs $u-1$ with an index in the run. If $2b-u>l+2$,
it pairs $l+2$ with an index in the run. Both are impossible,
so
\[
                             2b=l+2+u .
\]
In all three cases of the choice of $u$ we have $u+r\le l-1$,
so $2b+r\le m$. The reflection about $b$ now forces $u$ copies
of $B$ beginning at index $l+2$, followed by the first $r$
letters of $w$, since the block on $[-r,0)$ is their reversal.
This says that $x$ begins with $A B^u\operatorname{pre}_r w$.
If $r>u$, it has the marked prefix $A B^{2u} A$. Otherwise we
are in the third case, where it begins with at least $u+2$ copies
of $B$ after its first $A$, contradicting $u+2>K$. This proves
the claim.

In particular $b<l-2r$. For odd $l$ the claim already contradicts
$b>0$. For even $l$ with $r>2$ use $b\le1$ and $l\ge2r+2$.
For $r=2$ and even $l$ use $b\le(l-4)/2<l-4$.

The actual incoming source at score $k$ has its center at $b$.
Its length-$m$ source word occupies $[b,b+m)$, the last $m$
letters of the common block $[-r,b+m)$. It thus agrees with $w$
on $[b,m)$. From $h$ onward this word consists of
\[
          U\,(\operatorname{suf}_k U)^*,\qquad
          U=\operatorname{pre}_{l-r} x .
\]
Indeed $U$ ends at the target center $m-r$, and the next $k$
letters are obtained by reflection there. This continuation begins
with $x$ and is left free by Section 2 because $k=r+b<l-r$.
The letters preceding it are the suffix of the removable part
of $w$ obtained by dropping $b$ letters. They can be removed by
folds of radii less than $l$, since the suffix argument of Section 3
only shortens folds and extending $x$ does not destroy them.

We have found a reachable source in position $h-b<h$ used at
score $k$, which is external since $(h-b)+k=h+r>h$.
This completes the path construction and proves $c(x)=0$.



## 5. Parity and the two-letter restriction

Return to ordinary reversal, written $x^*$. Let $U_t(x)$ count
length-$2t$ marks starting with $x$ that have no proper nonempty
marked prefix. Take it to be zero when $|x|>2t$.

An even positive border of a mark, meaning an initial block that
is also a final block, is itself marked, and every marked prefix
is such a border. This follows by reflecting the full word.
The shortest positive even border, if proper, has length at most
$t$. Indeed a longer one of length $b$ gives the even period
$p=2t-b<t$. Equality of the prefix and suffix of length $b$
means that letters at distance $p$ agree whenever both are
present. Applying this equality twice gives a border of length
$2t-2p=b-p$, which is positive, even and smaller than $b$.

Suppose $x$ has both ends free and length $l$. For $l>t$ any
completion would already contain at the end of $x$ the marked
central block of length $2(l-t)$, so $U_t(x)=0$. For $l\le t$,
\[
 U_t(x)=q^{t-l}-\sum_{l\le r\le \lfloor t/2\rfloor}
                          U_r(x)q^{t-2r}.
\]
Indeed $q^{t-l}$ counts arbitrary marked completions. If the shortest
proper positive even border has length $2r$, it must exceed $l$
by left freedom. If $r<l$, the prefix of length $l$ of this border
has a marked suffix of length $2(l-r)$, also impossible. The
border must have no shorter marked prefix. Conversely choose such
a border beginning with $x$, use it at both ends and insert any
mark of length $2(t-2r)$ in between, allowing the empty middle.
This gives exactly the completions with that shortest border
length, since any shorter marked prefix would occur in the chosen
border. These counts prove the formula and by induction show that
$U_t(x)$ depends only on the length for words with both ends free.
In particular $U_t(x)=U_t(x^*)$ for these words.

For a letter $a$, $U_1(a)=1$. For $t>1$ the first term vanishes
modulo two, as do all summands except possibly $2r=t$. It follows
that $U_t(a)$ is even for odd $t>1$, and is congruent to
$U_{t/2}(a)$ for even $t$. Thus it is odd exactly at powers of two.

Now fix $q=4$ and two different letters $a,b$. The following exact
error formula uses a binary tree. All the values $S,A,B$ in the
formula still use the four-letter recursion.

Start at $a$. Stop at a marked word or at length $2m$. At each
other node $x$ put $y=x^*$ if both ends are free and $A(x)>B(x)$,
and put $y=x$ otherwise. Give $x$ the two children $ya,yb$,
keeping all repeated occurrences separate. Every internal node
has free left end. Indeed a reversal here preserves left freedom,
and a new marked prefix after appending a letter would have to be
the whole child. Define
\[
  e(x)=
  \begin{cases}
  (A(x)-B(x))_+ & \text{if $x$ has a marked suffix},\\
  0 & \text{otherwise}.
  \end{cases}
\]
At every internal node $S(x)=B(y)+e(x)$ by reversal symmetry,
and $U_m(x)=U_m(y)$ by the two-free-end count above.

Write $D(v)=S(v)-U_m(v)$. Partitioning the completions of $y$
by the next letter gives
\[
   D(x)=e(x)+\sum_{d}D(yd)
        \equiv e(x)+D(ya)+D(yb)\pmod 2.
\]
The two omitted letters are interchanged by a permutation fixing
$a,b$, so their contributions agree. At any marked leaf the
parent's chosen orientation was left free. Thus the leaf has no
shorter marked prefix, and its two values are both one at the top
or both even below it. At a nonmarked leaf at the top they are
both zero. All leaf differences are therefore even.

Summing over the internal nodes cancels all nonroot internal
differences. Since $s_m(4)/4=m4^{m-1}-S(a)$ has the parity of
$S(a)$ for $m\ge2$, we have proved
\[
 \frac{s_m(4)}4\equiv [m\text{ is a power of two}]
       +\sum_{\substack{\text{internal occurrences }x\\
                          3\le |x|\le (m-2)/2}} e(x)\pmod 2.
\]
Indeed Sections 3 and 4 eliminate all longer contributions.
A left-free word of length at most two cannot have a marked
suffix. A word of length at least two using just one letter
has a marked prefix. Thus a nonzero error requires at least one
word using exactly two letters in the stated range with positive
odd $A(x)-B(x)$.


## 6. A bound in the unresolved range

Suppose the stronger inequality fails somewhere on four letters,
and choose a longest word $x$ with just its left end free and
$A(x)>B(x)$. This choice is over all words without restricting
the number of letters used or the parity of the difference.
Write $l=|x|$ and $t=m-2l$, so $t\ge2$. Then
\[
                       A(x)-B(x)\le \frac{128}{3}\,2^t .
\]

Use the variant of Section 3, with $R$-marks. Its hypothesis holds
by the choice of $x$. Charge one unit for each external target
deletion and each target deleted to handle a marked group at
a nonpositive score. If a matching misses at most $b$ sources,
deleting a target leaves a matching missing at most $b+1$ sources,
and deleting a source never increases this bound. Choosing a
highest remaining edge and removing its endpoints also does not
increase the bound. When both endpoints are matched, use the
exchange of Section 3. When just one is matched, replace its edge
by the chosen edge, and if neither is matched simply add that
edge. Thus the final number of uncovered sources is at most the
total charge, since no edges remain. By Section 3 this bounds
$c(x)$.

Let $H_i$ count compositions of $i$ into positive parts with no
consecutive parts $2,1$, with $H_0=1$. For fixed $Z$ there are at
most $H_i$ removable words $P$ of length $i$. Use the shortest
available fold at every step. This ends at $Z$ by uniqueness.
A shortest fold of radius two uses a block $a b\bar b\bar a$.
If a radius-one fold follows, the adjacent letters $\bar b,\bar a$
are partners, so $a,b$ were partners already, a contradiction.
The list of radii recovers the input from $Z$ by undoing each
deletion of $r$ letters with the unique operation of prepending
the $R$-image of the first $r$ letters.

To count the charges write $z=|Z|=l+s$. There are at most $4^s$
choices of $Z$. Put $k=m-2z=t-2s$. For fixed $Z$ there are two
types of charge.

* A positive match of score $j\ge z$ has middle word $a=P'Z$
  with $P'$ removable and $0\le |P'|=m-j-z\le k$.
  This uses $j\le |P|$ and the suffix property. The middle word
  determines $j$ and the match, hence at most $\sum_{i=0}^k H_i$
  charges arise this way.
* A marked group at a nonpositive score has length at least
  $2z$ by the trimming argument in Section 3. Its first $z$
  letters are $R(Z)$ and its intervening block is fixed by $R$,
  so it is $R(Z)R(V)VZ$ with $2|V|\le k$. The suffix property
  applied to the removable part $R(Z)R(V)V$ shows that $V$
  can be removed from $VZ$. Thus there are at most
  $\sum_{2i\le k}H_i$ charges of this type.

All indices in these sums are nonnegative. In particular no charge
occurs for $k<0$. Bounding each sum by the first gives
\[
            c(x)\le 2\sum_{0\le 2s\le t}4^s
                                         \sum_{i=0}^{t-2s} H_i.
\]
Now $\sum_i H_i2^{-i}\le16$. Indeed, grouping successive parts
in disjoint pairs gives weight at most
$(\sum_{j\ge1}2^{-j})^2-2^{-3}=7/8$ per pair, and an optional
last part gives a factor at most two. Sum the geometric series.
Finally $\sum_{0\le 2s\le t-i}4^s\le(4/3)2^{t-i}$.
Interchanging the two finite sums proves the estimate.

## What remains

The length and alphabet restrictions prove the proposed parity
law outright for $2\le m\le7$. For general $m$ I have not ruled
out or canceled the contributions from words of lengths
$3\le l\le(m-2)/2$ using two letters. The path in Section 4
repairs one missing target. It does not address multiple losses
or marked groups with odd incoming counts. Section 6 bounds their
possible effect for a longest inequality violation but does not
show that it vanishes. I have no alternative exclusion of the
formula class.

