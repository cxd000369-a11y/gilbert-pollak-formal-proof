# Layered distances and shortest connections for even terminal sets

[Article in Chinese](../../paper/even/GP-199.pdf) · [Definitions](../../lean/GPEven/Problem.lean) · [Contact problem](../../lean/GPEven/ContactProblem.lean) · [Proof map](proof-map.md) · [Review](../../audits/even/README.md) · [Verification](../../lean/audit199/README.md)

This guide describes the mathematical content of the Lean statements. Throughout, $q=\sqrt{3}/2$ and the ambient plane is `EuclideanSpace ℝ (Fin 2)` with its Euclidean distance. Declaration names below are in `GP199` unless otherwise qualified. `Problem` imports only mathlib. `ContactProblem` imports `Problem` and mathlib. The [applications in Guard](../../lean/audit199/Guard.lean) check the types against explicit quantifiers.

## E. The result for actual points

Let $X$ be a finite set of $n$ distinct points, where $n\ge 2$ is even. Let $\rho$ be the least distance between two distinct points of $X$. The following definitions allow all straight edges of the Euclidean complete graph.

* `treeLengths X` consists of the sums of edge lengths of all simple undirected trees on the subtype of members of $X$. Each edge is an unordered pair and occurs once. `M X` is the infimum of these sums. The theorem proves that this is a minimum for every finite $Y\supseteq X$.
* `costs X` consists of all $M(Y)$ with finite $Y\supseteq X$. There is no bound on the number of additional points. `S X` is its infimum. The candidate set is nonempty and bounded below. [`costs_minimum`](../../lean/GPEven/OptimalTree.lean) further proves attainment.
* `bottleneck X i j` is the infimum of nonnegative thresholds at which $i,j$ are connected using only points of $X$ and edges of length at most the threshold. The diagonal is zero. For **every** minimizing tree, [`mst_threshold`](../../lean/GPEven/Interfaces.lean) proves the same reachability criterion with only its edges, including ties. `GP.geoUltra_tree_path` supplies the path formulation. The smallest off-diagonal bottleneck equals $\rho$.

Write $d$ for this bottleneck metric and $B_*=B_*(d)$ for the optimization below. [`theoremE`](../../lean/GPEven/Main.lean) proves

$$
4S(X)^2\ \ge\ 4B_*^2+\rho^2\ \ge\ 3M(X)^2+\rho^2 .
$$

| Equality | Necessary and sufficient condition |
| --- | --- |
| Left | After a relabeling and a similarity, the points have the coordinates below for some allowed cut and $t\ge0$. |
| Right | $n=2$ or no internal merge node has exactly two children. |
| Both | The coordinates can be taken with $t=0$. |

The inequality-only result [`lowerE`](../../lean/GPEven/Bounds.lean) can be checked separately. Its proof uses the general contact comparison, with no equality recovery or ordinary Gilbert–Pollak theorem among its premises.

## The merge problem

For any positive ultrametric $d$ on a finite label set $I$, a node $C$ is a non-singleton class of the relation $d(i,j)\le h$ for some $h\ge0$. Its first threshold $h_C$ equals its diameter. Its $m_C$ children are the classes inside $C$ at $d(i,j)< h_C$, including singleton leaves. [`merge_nodes`, `child_clusters` and `distinct_branches`](../../lean/GPEven/Interfaces.lean) prove these descriptions. Different nodes of the same height are disjoint. The variables are **indexed by clusters** and extended by zero off the internal nodes.

For $|I|\ge3$ maximize $\sum_C(m_C-1)\tau_C$ subject to

$$
\tau_C\ge qh_C,\qquad
\tau_C=qh_C\ \text{if }m_C\ge3,\qquad
\frac{\tau_C^2}{h_C^2}+\frac{\tau_D^2}{4h_D^2-h_C^2}\le1
\quad(C\subsetneq D).
$$

The last constraints include **all** strict descendant–ancestor pairs. [`ordinary_admissible`](../../lean/GPEven/Interfaces.lean) gives a feasible point. `optimal_prices` proves compactness and a unique attaining assignment for the independently defined supremum `Bstar`. For actual points, `merge_weight` identifies the objective at the heights themselves with $M(X)$. For two labels we set $B_*=q\rho$ separately.

## A. Prescribed separations

[`theoremA`](../../lean/GPEven/Main.lean) starts from an **arbitrary** positive ultrametric $d$ on an even number $n\ge4$ of labels, and a placement $x$ with $\|x_i-x_j\|\ge d(i,j)$ for every pair. These inequalities force injectivity. Here $\rho=\min_{i\ne j}d(i,j)$, and $X$ is the image of $x$. Every finite connected segment network through $X$ has length at least

$$
b=\sqrt{B_*(d)^2+\rho^2/4}.
$$

The proof also gives $S(X)\ge b$ and an optimizer. [`attainable_iff`](../../lean/GPEven/Multiplicity.lean) characterizes when **some** network has length $b$. This is equivalent to $S(X)=b$. The characterization requires the following coordinates **and** the prescribed distances in the same ordering. [`actual_at_equality`](../../lean/GPEven/Conclusions.lean) proves that at equality every prescribed separation is the actual bottleneck, and $\rho$ is the actual spacing. [`lowerA`](../../lean/GPEven/Bounds.lean) is the separate inequality-only result.

### Coordinates in A and E

Number the points from $0$ to $n-1$. Choose $0\le j\le n-2$ and $t\ge0$. In units of $\rho$, put

$$
P_i=\left(i/2,q(i\bmod 2)\right)+
\mathbf{1}_{i>j}\,t\left(q,(-1)^j/2\right),\qquad L=\sqrt{(q+t)^2+1/4}.
$$

For different indices on the same side of the cut, the normalized prescribed separation is one. Across the cut it is $L$. The diagonal is zero. The case $t=0$ gives unit separation for every distinct pair. For $L>1$ the inverse parameter is $t=\sqrt{L^2-1/4}-q$. The definition `ordered` uses all pairwise distances. `ordered_iff_similarity` gives the ambient similarity, allowing reflections.

[`chain_coordinates` and `chain_values`](../../lean/GPEven/Models.lean) construct actual finite point sets. They check the cardinality and bottlenecks, and for each allowed cut and each even $n\ge4$ prove the formulas at scale one

$$
M=n-2+L,\qquad B_*=q(n-1)+t,\qquad S=\sqrt{(q(n-1)+t)^2+1/4}.
$$

### Attainment and the number of trees

`lengthOn X N r` uses a finite indexed family of **closed segments**. The union $N$ is connected and contains $X$. The sum $r$ counts each index, so repeated segments count with multiplicity. Zero segments, crossings, overlaps and terminals in segment interiors are allowed. `network_infimum` proves agreement of this model with $S$. [`optimal_iff_tree`](../../lean/GPEven/OptimalTree.lean) identifies each optimal image with the geometric drawing of a minimizing tree on a finite superset attaining $S$, in both directions.

`optima X` is a set of subsets of the plane at **fixed coordinates**. Changing the subdivision or adding zero segments at points of the image leaves the same element. A reflection giving a different subset gives a second element. The count at equality in A or the **left** inequality in E is as follows.

| Number of points | Number of distinct optimal images |
| --- | --- |
| $n\ge6$ | One, including the untranslated case |
| $n=4$ | Two if all off-diagonal separations are minimal or if one of the two classes is a singleton. One in the translated two-plus-two case. |
| $n=2$ in E | One, the closed segment. Both $S$ and $M$ equal the distance. |

See [`unique_six` and `four_count`](../../lean/GPEven/Multiplicity.lean) and [`chain_four`](../../lean/GPEven/Models.lean). These counts apply to the specified equality cases. Attainment itself holds more generally.

## P. Contacts and the scope of partial placement

[`theoremP`](../../lean/GPEven/Contact.lean) proves [the independent proposition](../../lean/GPEven/ContactProblem.lean) with the formulas of §§1.4–1.6. The total number of labels is at least four and can be odd. Normalize $\rho=1$, choose any feasible price and place any nonempty subset with the required lower distances. Mark an even number of labels. The partition still covers **all** labels, each group having a contact on a tight segment or at a vertex. Contacts may coincide. The class fees, the first split in the truncation and the objective use all labels.

With $\mathcal B$ the objective and $\ell=4\mathcal B$, any finite connected family through these contacts satisfies

$$
T\ge\sum_i f_{U_i}(Q_i)+\frac{\ell\mathcal B+1}{\sqrt{\ell^2+4}}.
$$

At equality the entire original network lies in the original tight graph together with its critical closed triangles. Its intersection with that graph is finite. The Lean result includes zero total length. The implementation [`GP.Even.every_network`](../../lean/GPEven/EveryNetwork.lean) even allows $\rho\ge1$. A and E use this implementation directly. The [independent review](../../audits/even/README.md) explains the counterexample if one drops the restriction on **total** label count. A support of one, two or three points is allowed.

## Sharpness and what was checked

For each fixed even $n\ge4$ and **every** $c>1$, `sharpness` gives an $n$-point set with

$$
S^2<q^2 M^2+\rho^2/4+c(B_*^2-q^2M^2).
$$

Thus the coefficient one on the extra term is sharp. Separately `spacing_sharp` rules out increasing the coefficient of $\rho^2$ in $4S^2\ge3M^2+\rho^2$ for each even $n\ge2$.

The [source map](proof-map.md) covers Lemmas 1–39 and indicates where the formal argument takes a different route. The verification checks the formal propositions and their dependencies. The review of the mathematical interpretation is separate. Computational examples, literature comparisons and the article's historical remarks supply no proof premises. This project used extensive AI assistance and has not undergone external mathematical peer review.
