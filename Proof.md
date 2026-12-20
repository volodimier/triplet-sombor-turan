# Why the Turán graph wins

Let $B=T_r(n)$, where $n\ge3$ and $2\le r\le n$. Write $F(X)$ for the triplet Sombor index of a graph $X$, $m_X$ for its number of connected triples and $Q_X$ for the sum of their squared weights. Set $N=\binom n3$.

The proof compares $m_X$ and $Q_X$ first. It then uses the fact that the degrees in $B$ differ by at most one to turn these estimates into a gap for $F$.

## 1. Count how often each vertex appears

Write $c_X(v)$ for the number of connected triples through $v$. Each such triple contains at least one neighbour of $v$. Of the pairs available among the other $n-1$ vertices, exclude pairs of non-neighbours. With $d=d_X(v)$ this gives

$$
c_X(v)\le f(d)=\binom{n-1}{2}-\binom{n-1-d}{2}
=\frac{d(2n-3-d)}2.
$$

In a complete multipartite graph equality holds. If one of the two vertices is in a different part from $v$, the third is adjacent to at least one endpoint of that edge.

Each connected triple contributes three incidences. Each squared weight is the sum of the three squared degrees. Consequently

$$
3m_X\le\sum_v f(d_X(v)),\qquad
Q_X\le\sum_v f(d_X(v))d_X(v)^2.
$$

Both right sides are nondecreasing in every integer degree between $0$ and $n-1$. Indeed $f(d+1)-f(d)=n-2-d$ for $d\le n-2$.

Lean files [Index](Turan/Index.lean), [Counts](Turan/Counts.lean) and [Deficit](Turan/Deficit.lean) give the equivalence with induced connectivity, the double counting and the monotonicity.

## 2. Compare with a complete multipartite graph

Use the degree comparison of Erdős. Choose a vertex of maximum degree and write $U$ for its neighbours. The subgraph on $U$ has no clique of size $r$, since the chosen vertex would extend it to one of size $r+1$. Recursively dominate its degrees with at most $r-1$ parts. Give all vertices outside $U$ a new common colour and join every pair of different colours.

Every vertex of $U$ keeps at least its original number of neighbours inside $U$ and gets every possible neighbour outside. Every outside vertex now has degree $|U|$, the old maximum. The base case with one colour has no edges. The result is a complete multipartite graph $H$ with $r$ classes, some possibly empty, and $d_H(v)\ge d_G(v)$ for every vertex. Thus $m_G\le m_H$ and $Q_G\le Q_H$.

Lean files [Domination](Turan/Domination.lean) and [Model](Turan/Model.lean) handle this step. For background on the degree comparison see [Pikhurko and Taraz, equation (2)](https://opikhurko.warwick.ac.uk/E/PikhurkoTaraz05ejc.pdf#page=2).

## 3. Show that every different shape loses squared weight

Suppose $G\not\cong B$. We prove $m_G\le m_B$ and $Q_G+3N/2\le Q_B$.

**If the classes of $H$ are unbalanced**, move one vertex from a class of size $x$ to one of size $y$ with $x\ge y+2$. A class of size $a$ contributes $M(a)=a f(n-a)$ to $3m_H$ and $P(a)=M(a)(n-a)^2$ to $Q_H$. Put $q=x-y-2$ and $t=n-x-y$. Both are nonnegative.

The change in $3m_H$ is $3(q+1)(q+2y)/2$. For the change $\Delta=P(x-1)+P(y+1)-P(x)-P(y)$, expansion gives

$$
\begin{aligned}
4\Delta&=(q+1)(6N+R),\\
R&=q^3+(2y+1)q^2+(16y+4)q+12y^2+24y\\
 &\quad+t(5q^2+(36y+16)q+36y^2+48y+2)\\
 &\quad+3t^2(7q+14y+3)+7t^3.
\end{aligned}
$$

Every term of $R$ is nonnegative, so even the first move gains at least $3N/2$ in $Q$. Each move strictly decreases the sum of the squared class sizes. We end at balanced sizes, which give the same sums as $B$.

**If the classes of $H$ are balanced**, the degree sums of $H$ and $B$ agree. By the equality case of the classical Turán theorem, $G$ has strictly fewer edges than $B$. The total degree deficit relative to $H$ is therefore at least two.

For $D=d_H(v)$ and $d=d_G(v)$ we have $D\ge(n-1)/2$ and

$$
f(D)D^2-f(d)d^2\ge f(D)D(D-d),\qquad
f(D)D\ge\frac{(n-1)^2(3n-5)}{16}\ge\frac{3N}{4}.
$$

The first lower bound on $f(D)D$ follows by comparing $f(D)$ with $f((n-1)/2)$ using the polynomial expression for $f$. The difference in the last inequality is $(n-1)((n-2)^2+1)/16$. Summation gives a loss of at least $3N/2$ in the squared-weight bound.

Lean files [Transfer](Turan/Transfer.lean), [Balance](Turan/Balance.lean), [Deficit](Turan/Deficit.lean) and [Comparison](Turan/Comparison.lean) prove the two cases.

## 4. Recover the score with one midpoint

Let $a,b$ be the minimum and maximum degrees of $B$. Every triple weight in $B$ lies between $\sqrt3\,a$ and $\sqrt3\,b$. Since $b-a\le1$, its squared distance from the midpoint $s=\sqrt3(a+b)/2$ is at most $3/4$.

Sum the elementary identity $2sw=w^2+s^2-(w-s)^2$ over the triples of each graph, using the same $s$ for both. The squared distances for $G$ are nonnegative. It follows that

$$
\begin{aligned}
2s(F(B)-F(G))
&\ge Q_B-Q_G+s^2(m_B-m_G)-3m_B/4\\
&\ge 3N/2-3N/4=3N/4.
\end{aligned}
$$

We used $m_B\le N$ in the last step. Since $2\le r\le n$, every vertex of $B$ has a neighbour in a different part. Thus $a\ge1$ and $0<s\le\sqrt3(n-1)$. Division yields

$$
F(B)-F(G)\ge\frac{3N}{8\sqrt3(n-1)}
=\frac{\sqrt3}{48}n(n-2).
$$

This proves strict separation. Isomorphisms preserve the index, which gives the reverse direction of the equality characterization. The empty graph is a competitor for every allowed $n,r$. Finitely many labelled graphs exist, so some competitor realizes the smallest loss. The estimate applies to that graph too.

Lean files [Variance](Turan/Variance.lean), [Examples](Turan/Examples.lean) and [Solution](Solution.lean) complete the proof.

## Evaluating the winning score

Write $n=rq+b$ with $0\le b<r$. The $r-b$ parts of size $q$ have $X=(r-b)q$ vertices altogether, each of degree $n-q$. The $b$ parts of size $q+1$ have $Y=b(q+1)$ vertices of degree $n-q-1$.

A triple is connected exactly when it meets at least two parts. For $j=0,1,2,3$, start with $\binom Xj\binom Y{3-j}$ triples containing $j$ vertices from parts of size $q$. For $j=3$ subtract $(r-b)\binom q3$ and for $j=0$ subtract $b\binom{q+1}3$ to remove triples inside a single part. Calling the remaining counts $c_j$ gives

$$
F(B)=\sum_{j=0}^3 c_j\sqrt{j(n-q)^2+(3-j)(n-q-1)^2}.
$$

When $b=0$ every vertex has the same degree. Only $c_3$ contributes, giving $\sqrt3(n-q)(\binom n3-r\binom q3)$.

## How close is the gap bound?

The [later connected-set theorem](https://github.com/volodimier/connected-sombor-turan/blob/3c13c15bcb92b94d63bbbdac1577a802289aae2d/Challenge.lean) at set size three guarantees a loss of at least $\sqrt3\,n(n-2)t/12$, where $t$ is the edge count of $B$ minus that of $G$. For a nonwinner $t\ge1$, so this improves the earlier lower bound by a factor of at least four.

At $n=r=3$, the triangle scores $2\sqrt3$ and the path scores $\sqrt6$. Every other graph on three vertices scores zero. The exact gap here is $16(2-\sqrt2)\approx9.373$ times the earlier bound, so no larger multiplier can hold at all orders.

The second-place question in the paper asks whether **at least one** runner-up comes from moving one vertex between parts, rebuilding the complete multipartite graph and dropping empty parts. Exclude moves that merely permute the original sizes. For $(n,r)=(3,2)$ the edgeless graph and the graph with one edge tie at zero. Only the edgeless graph comes from this move. Classifying all ties is a separate problem.
