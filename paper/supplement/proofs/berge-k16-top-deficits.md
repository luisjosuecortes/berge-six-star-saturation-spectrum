# The top four missing deficits in the 3-uniform Berge-star spectrum for K_{1,6}

**Status:** complete conventional proof drafted and independently reconstructed by Team H. Lean formalization and external review remain pending. The finite lantern certificate is exact and reproducible. No claim of complete spectrum classification is made.

## 1. Definitions and statement

Let $H$ be a simple 3-uniform hypergraph. A Berge-$K_{1,6}$ centred at $v$ consists of six distinct leaves and six distinct hyperedges, each containing $v$ and its assigned leaf. Write $L_H(v)$ for the link graph of $v$, and let $\rho(L)$ be the maximum size of a matching in the incidence bipartite graph between $V(L)$ and $E(L)$. Then the Berge degree of $v$ is exactly $\rho(L_H(v))$.

For $6\mid n$, the extremal number is $10n/3$, attained by a disjoint union of copies of $K_6^{(3)}$. Define the deficit
$$
d(H)=\frac{10n}{3}-|E(H)|.
$$

**Theorem.** If $6\mid n$, $H$ is Berge-$K_{1,6}$-saturated, and $0\le d(H)\le4$, then $d(H)=0$ and $H$ is a disjoint union of copies of $K_6^{(3)}$. In particular, deficits $1,2,3,4$ are absent from the saturation spectrum.

## 2. Link-rank facts

For every finite simple graph $L$ with no isolated vertices,
$$
\rho(L)=|V(L)|-t(L),
$$
where $t(L)$ is the number of tree components of $L$.

On a tree component, root the tree and match every edge to its endpoint farther from the root; this gives rank $|V|-1$, which is optimal. On a component containing a cycle, take a spanning unicyclic subgraph. Match the cycle vertices cyclically, and match each vertex in every attached tree to its edge towards the cycle; this gives rank $|V|$, which is optimal. Ranks add over components.

If $H$ is Berge-$K_{1,6}$-free, every link has incidence rank at most five. A graph with no isolated vertices and incidence rank at most five has at most ten edges, with equality only for $K_5$. Indeed, a tree component contributes as many edges as rank; a cyclic component of rank $s$ has at most $\binom{s}{2}$ edges. The total rank is at most five. Two cyclic components are impossible, and a single cyclic component of order $s\le5$ contributes at most $\binom{s}{2}+5-s$ edges, which is at most ten, with equality only at $s=5$ and the component equal to $K_5$. Thus
$$
d_H(v)\le10,\qquad
d_H(v)=10\Longleftrightarrow L_H(v)\cong K_5,\qquad
d_H(v)=9\Longleftrightarrow L_H(v)\cong K_5-e.
\tag{2.1}
$$

## 3. Every degree-ten vertex lies in an isolated K_6^(3) component at small deficit

The degree sum gives
$$
\sum_{x\in V(H)}(10-d_H(x))=10n-3|E(H)|=3d(H)\le12.
\tag{3.1}
$$

Fix a degree-ten vertex $v$. By (2.1), its link is $K_5$. Let $S=N_{\partial H}(v)$ be its five shadow-neighbours and put $P=\{v\}\cup S$. All ten triples consisting of $v$ and two vertices of $S$ are present.

For any $a\in S$, the link $L_H(a)$ contains the four-edge star with centre $v$ and leaves $S\setminus\{a\}$. Call $a$ *crossing* if some hyperedge through $a$ meets $V(H)\setminus P$.

**Crossing lemma.** If $a\in S$ is crossing, then $d_H(a)\le5$, and no triple contained in $S$ and containing $a$ is present.

*Proof.* The component of $L_H(a)$ containing the four-edge star has at least five vertices and rank at least four. If it contains a cycle, its rank is at least five; a crossing link edge either adds a new vertex to that cyclic component, raising its rank to at least six, or lies in a different component, whose rank is at least one. Both contradict the link-rank bound. Hence the star component is a tree. A crossing edge adds at least one to its rank, so the total rank is already at least five. There can be no second crossing edge, and no edge joining two leaves of the star, since that would create a cycle in the component. The link therefore has at most five edges: the four star edges and one crossing edge. This proves $d_H(a)\le5$. A triple $\{a,b,c\}$ with $b,c\in S\setminus\{a\}$ would add precisely an edge between two star leaves, so it is absent. ∎

Suppose some $a\in S$ is crossing. Its deficit is at least five. For each other $b\in S\setminus\{a\}$, if $b$ is crossing, the same lemma gives deficit at least five. If $b$ is not crossing, all its incident triples lie in $P$; the three possible triples $\{a,b,c\}$ with $c\in S\setminus\{a,b\}$ are absent by the crossing lemma. Hence $d_H(b)\le7$ and its deficit is at least three. Therefore
$$
\sum_{x\in P}(10-d_H(x))\ge5+4\cdot3=17,
$$
contradicting (3.1).

Thus no triple crosses the boundary of $P$. If a triple of $P$ were missing, adding it could not create a Berge six-star: its centre would lie in $P$, all old incident edges would remain inside $P$, and there are only five possible leaves. Saturation forces every triple of $P$. Hence $P$ is an isolated $K_6^{(3)}$ component.

This proves the partition for every degree-ten vertex without assuming it has a degree-ten neighbour.

## 4. Exact structure of a nine-regular Berge-six-star-free 3-graph

**Lemma.** Every finite simple 3-uniform Berge-$K_{1,6}$-free hypergraph whose vertices all have degree nine is a disjoint union of copies of $K_6^{(3)}$ with two complementary triples removed.

*Proof.* Let $G$ be the two-shadow of $H$. Every vertex has five shadow-neighbours, and every link is $K_5-e$. For a shadow edge $uv$, define its **hypergraph codegree**
$$
\lambda(u,v)=|\{w:\{u,v,w\}\in E(H)\}|.
$$
This is the degree of $v$ in $L_H(u)$ and the degree of $u$ in $L_H(v)$, so it is either three or four.

Let $A$ be the graph of shadow edges of codegree three, and $B$ the graph of shadow edges of codegree four. At every vertex, $A$ has degree two and $B$ has degree three. The two $A$-neighbours are exactly the endpoints of the missing edge in its link.

If $uv\in E(A)$, the three vertices $w$ for which $\{u,v,w\}\in E(H)$ are exactly $N_B(u)$, because $v$ is an endpoint of the missing pair in $L_H(u)$. By symmetry, they are also exactly $N_B(v)$. Thus
$$
N_B(u)=N_B(v).
\tag{4.1}
$$

Every component $C$ of $A$ is a cycle, and (4.1) implies that all its vertices have the same three-element $B$-neighbourhood $S$. The sets $C$ and $S$ are disjoint. By symmetry of $B$, each $s\in S$ is $B$-adjacent to every vertex of $C$. Since $B$ has degree three, $|C|\le3$. A simple cycle has at least three vertices, so $C$ is a triangle. For $v\in C$, the three vertices of $S$ are the $B$-neighbours of $v$; the local $K_5-e$ in $L_H(v)$ therefore contains all three pairs within $S$. Thus each $s\in S$ is adjacent in $G$ to the other two vertices of $S$. Those two edges cannot belong to $B$, since $s$ already has its three $B$-neighbours in $C$; hence they belong to $A$. Therefore $S$ is itself an $A$-triangle.

Every triple with two vertices in $C$ and one in $S$, or two in $S$ and one in $C$, is a hyperedge: in the link of any vertex of such a triple, the other two vertices are not both its two $A$-neighbours. The only two triples on $C\cup S$ not forced into $H$ are $C$ and $S$ themselves. No hyperedge can cross $C\cup S$: each vertex already has all five shadow-neighbours inside this six-set, and its link has incidence rank five; a crossing edge would add a sixth link vertex and raise the rank to six. Hence $C\cup S$ is an isolated six-vertex component with exactly two complementary triples missing. Applying the argument to every vertex proves the claimed decomposition. ∎

Adding either missing triple in such a component cannot create a Berge six-star, since the component has only six vertices and no crossing hyperedges. Thus no nonempty nine-regular Berge-six-star-free hypergraph is saturated.

## 5. Completing the deficit theorem

Let $r$ be the number of vertices of degree less than ten. From (3.1), $r\le3d\le12$. Every degree-ten vertex lies in an isolated $K_6^{(3)}$ component, so $6\mid(n-r)$; since $6\mid n$, we have $6\mid r$.

Delete all these complete components and call the remaining hypergraph $F$. It is still saturated: any Berge star created by adding a missing triple has its centre in the retained vertex set, and every old representative contains that centre; no deleted component can supply such a representative. If $r=0$, the hypergraph is a disjoint union of complete six-vertex 3-graphs and $d=0$.

If $r=6$, then $F$ has only six vertices. No 3-graph on six vertices can become a Berge-$K_{1,6}$ after adding one triple, so a saturated six-vertex 3-graph must be complete. This contradicts the fact that every vertex of $F$ has degree less than ten.

If $r=12$, then $d=4$ and every vertex of $F$ has degree exactly nine, by (3.1). The lemma in Section 4 shows that $F$ is a disjoint union of six-vertex components with two triples missing. Adding either missing triple in one such component cannot create a Berge six-star, contradicting saturation.

For $d=1,2,3$, the bound $r\le3d\le9$ and divisibility by six leave only $r=0$ or $r=6$, both already excluded. For $d=4$, the cases $r=0,6,12$ have also all been excluded. Therefore the only possibility with $0\le d\le4$ is $d=0$, and every component is $K_6^{(3)}$. ∎

## 6. Deficit ten is attained by the known 6-lantern

The 6-lantern $L_6$ of Bushaw, English, Heath, Johnston, and Rombach has vertices
$$
u_i,v_i\ (i=1,2,3),\qquad x_{i,j}\ (i=1,2,3,\ 1\le j\le4).
$$

For each $i$, include all triples of $\{u_i,x_{i,1},x_{i,2},x_{i,3},x_{i,4}\}$, all triples $\{v_i,x_{i,j},x_{i,k}\}$ with $j<k$, and the two triples $\{u_1,u_2,u_3\}$ and $\{v_1,v_2,v_3\}$. This gives 18 vertices and $3(10+6)+2=50$ edges. The outer links are $K_4\sqcup K_2$, and the inner links are $K_5-e$, so every vertex has Berge degree five. Bushaw et al. prove that every vertex of $L_6$ is aggressively Berge-$K_{1,6}$-saturated; consequently $L_6$ is saturated and its disjoint union with any number of $K_6^{(3)}$ components remains saturated.

For $n=18+6q$, this construction has $50+20q$ edges, while $10n/3=60+20q$. Its deficit is exactly ten. The independent exact checker experiments/berge_k16_lantern_certificate.py builds the explicit edge set, computes every link incidence-matching rank, and checks all 766 missing triples; the machine-readable certificate is experiments/berge_k16_lantern_certificate.json.

## 7. Remaining gap and formalization boundary

The argument leaves deficits $5,6,7,8,9$ unresolved. A natural next target is a reduced-core inequality of the form $5|V(F)|\le9d(F)$, suggested by the equality ratio of the 6-lantern. The degree-eight link $K_5-2e$ is the main obstruction to transferring the 2026 five-star proof: it has two missing pairs, and local degree-ten neighborhoods can interact with such vertices in ways absent from the five-star case.

No Lean formalization has yet been written for the theorem above. The finite incidence-rank lemmas, degree sum, residual-core reduction, and the local $K_5-e$ shadow contradiction are suitable targets for a separate Lean 4 development. The result must not be called formally complete until the exact theorem compiles and passes a transitive axiom audit.

## References

1. Neal Bushaw, Sean English, Emily Heath, Daniel P. Johnston, and Puck Rombach, *The Saturation Spectrum of Berge Stars*, arXiv:2502.17686v1 (24 February 2025), especially Lemma 2.1, Lemma 2.3, Construction 3.2, and Lemma 3.3. https://arxiv.org/abs/2502.17686
2. XuanYu Cao, Yuan Lai, and Chunxiang Wang, *Saturation in three-uniform Berge hypergraphs: the five-star spectrum and the $K_4$ saturation number*, arXiv:2610.32353v1 (23 October 2026), especially Theorem 1.1, Lemma 2.1, Theorem 2.2, and Subsection 2.4. https://arxiv.org/abs/2610.32353
