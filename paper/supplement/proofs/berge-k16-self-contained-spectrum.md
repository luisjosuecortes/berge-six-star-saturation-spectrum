# A self-contained eventual spectrum theorem with an explicit order threshold

**Status:** new conventional construction and lower-bound proof, independent audit pending. This replaces the *dependency* on the prior saturation-number and bulk-coverage theorems in `berge-k16-eventual-spectrum.md`; the independently reviewed structural exclusions and upper-end gadgets of that proof are retained. Full Lean formalization is not claimed.

## Statement

For every integer q>=86, the saturation spectrum of finite simple 3-uniform Berge-K_{1,6}-saturated hypergraphs on n=6q vertices is

    ([10q-4,20q-9] intersect Z) union {20q-7,20q}.

The threshold 86 is sufficient, not claimed optimal. The proof below constructs the bulk and proves the lower endpoint directly. In particular it does not use an unspecified threshold or gap constant from Bushaw et al.

## 1. Elementary lower bound

Let H be a Berge-six-star-saturated 3-graph, and let A be the set of vertices of ordinary hyperedge degree at most four. If a triple in A were missing, adding it could not create a Berge six-star: a newly created star must use the added hyperedge, so its center is in that triple, and every such center would have degree at most five after insertion. Thus all triples in A are present. Writing a=|A|, if a>=5 each member would already have at least binom(a-1,2)>=6 internal incident hyperedges, impossible. Hence 0<=a<=4.

All vertices outside A have degree at least five. Counting incidences outside A, each hyperedge not entirely in A contributes at most three such incidences, while an edge contained in A contributes none. Therefore

    |E(H)| >= ceil(5(n-a)/3)+binom(a,3).

For n=6q the five possibilities a=0,1,2,3,4 give 10q, 10q-1, 10q-3, 10q-4, 10q-2. This proves |E(H)|>=10q-4 without using the external saturation-number theorem. The upper bound |E(H)|<=20q follows from the earlier degree-ten link lemma. The previously audited structural exclusions remove deficits 1,...,6,8 for every order divisible by six.

## 2. Realizing bounded degrees by a block-avoiding linear triple system

**Switching lemma.** Let U be a finite set partitioned into blocks of size at most five. Assign each vertex v an integer demand d(v) in {0,...,5}. Suppose D=sum d(v) is divisible by three and D/3>225. Then there exists a simple 3-uniform hypergraph J on U with degree d(v), such that no edge contains two vertices of the same block and no unordered pair lies in two edges.

**Proof.** Make d(v) individually distinguishable stubs at v. Partition the finite set of all stubs into triples, possible because 3 divides D. Initially a stub triple may project to a repeated vertex or to two vertices of the same block.

First choose a partition minimizing the total number of within-triple stub pairs whose vertices lie in the same block; this includes repeated-vertex pairs. If one such pair occurs in a stub triple e, choose one of its stubs, say at vertex a. The at most three blocks represented in e contain at most fifteen vertices, hence at most seventy-five stubs. At most seventy-five stub triples touch these blocks. Choose another stub triple f that does not touch them, and swap the chosen stub of e with any stub of f. The new pairs involving a swapped stub all have endpoints in distinct blocks; all other stub pairs remain unchanged. At least one forbidden pair is removed, contradicting minimality. Hence there is a partition with no same-block pair, so every projected triple has three distinct vertices.

Among such partitions choose one minimizing

    P=sum over unordered vertex pairs {u,v} of max(0, multiplicity({u,v})-1).

Suppose P>0. Choose a stub triple e whose projected vertices are a,b,c and in which the pair {a,b} occurs at least twice globally. For each of a,b,c exclude its entire block and all its current distinct shadow-neighbors. A vertex occurs in at most five stub triples, and every occurrence supplies at most two distinct neighbors, so the excluded set has size at most 3(5+10)=45. It accounts for at most 225 stubs and therefore at most 225 stub triples. As D/3>225, choose a stub triple f with projected vertices x,y,z none in the excluded set. Swap the stubs at a and x. The new pairs are {x,b},{x,c},{a,y},{a,z}; they are all allowed by the block partition, pairwise distinct, and absent from the original shadow by the choice of f. Removing the old pairs {a,b},{a,c},{x,y},{x,z} decreases P by at least one because {a,b} had multiplicity at least two; adding the four fresh pairs does not increase P. Contradiction. Thus P=0.

The projected triples are now distinct (otherwise their pairs would repeat), and each vertex occurs in exactly its demand number of triples. This proves the lemma. QED.

## 3. A five-vertex block contributing exactly one extra edge

Define F on a three-vertex core C and two ports p,q, with the core triple and all triples consisting of one port and two core vertices. It has seven edges. The link at a core vertex is K4 minus the port-pair edge; its four supported vertices can be matched to four distinct incident link edges. For example, if the other core vertices are c1,c2, the cycle c1-p-c2-q-c1 supplies such a matching. The link at a port is K3 on the core, and its three vertices can likewise be matched to three distinct edges. Thus the internal incidence matching ranks are four at core vertices and three at ports. The rank upper bounds follow just from their support sizes.

Take b disjoint copies of F and any number of singleton vertices. These are the blocks for the switching lemma. Prescribe external demand one at each core vertex, two at each port, and five at each singleton. The residual incidence demands therefore sum to seven per F block. Apply the switching lemma to obtain external edges; these meet each block in at most one vertex and no pair is repeated among the external edges. Add all internal F edges.

At each vertex v the internal supported link vertices are disjoint from the external link vertices. By linearity, the external link edges are pairwise disjoint (each is a matching edge). If the internal matching rank is r, the external edges number exactly 5-r. Consequently a matching of five distinct leaves and five distinct incident edges is obtained by combining an internal matching with one endpoint of each external edge. There cannot be six representatives: all internal link incidences use only r possible supported vertices, and only 5-r external incident edges are available. This is also an explicit incidence-cover argument, of the kind already verified in Lean.

**Saturation.** A missing triple wholly inside an F block contains both ports; at either port it introduces a new neighbor, extending a five-star matching to six. There is no triple wholly inside a singleton.

For a missing triple spanning different blocks choose a center v in the triple and another vertex u in a different block from v. If u is not an old shadow-neighbor of v, add the new hyperedge with representative leaf u to an existing five-star matching. If u is an old neighbor, its adjacency to v comes from a unique external edge {v,u,w}, and no other old external or internal edge at v contains w or u. In the existing matching of five representatives, choose w rather than u for that external edge; then u is unused. Adding the new hyperedge with representative u creates six distinct representatives. In either case the added edge is distinct from all old edges. This proof avoids any appeal to ordinary graph matching or to a rank formula for graph components.

It follows that the constructed active hypergraph is saturated, and every vertex has a matching of size five.

## 4. Ten consecutive bottom residues

On n=6q vertices, reserve an isolated complete three-vertex 3-graph K3^(3), with one edge. On the remaining N=6q-3 vertices take b in {0,...,9} F blocks (5b vertices) and N-5b singleton vertices.

The number of external stubs is

    D=7b+5(N-5b)=5N-18b=30q-15-18b,

so D/3=10q-5-6b. For q>=29 this exceeds 225 even at b=9, and there are enough vertices for all the blocks. The switching lemma applies. The active edge count is

    7b+D/3 = 10q-5+b.

Adding the isolated K3 contributes one further edge. The union remains saturated: every internal missing triple is handled in its own part (there is none within K3), and any mixed triple contains an active vertex of full rank five and another vertex outside its old shadow. Thus the total edge count is exactly

    10q-4+b,       b=0,...,9, q>=29.

In particular the lower bound in Section 1 is attained for all q>=29.

## 5. Filling the bulk by complete-six padding

Appending c disjoint complete six-vertex 3-graphs preserves saturation by the same full-rank mixed-triple argument. A complete six-block has twenty edges and all vertices have matching rank five (each link is K5).

Fix q>=29. For a target edge count e in

    10q-4 <= e <= 20q-285,

write e-(10q-4)=10c+b with integers c>=0 and 0<=b<=9. The upper bound gives c<=q-29. Thus q'=q-c>=29. Use the construction of Section 4 on 6q' vertices with residue b, and append c complete six-blocks. Its total edge count is

    (10q'-4+b)+20c=10q-4+b+10c=e.

Consequently every edge count in this bulk interval is directly attained, uniformly in q, with no reliance on a previous approximate-spectrum theorem. The remaining positive deficits below 285 are a fixed finite range.

## 6. Upper region and explicit threshold

Use the independently verified constructions of `berge-k16-eventual-spectrum.md` for d=7,9,10,...,19; their base orders are at most thirty (five six-blocks). The deficit-ten gadget has eighteen vertices and all links have rank five. For each integer d in 10,...,284 write d=d0+10k, 10<=d0<=19. Then 0<=k<=27. Appending k full-rank deficit-ten gadgets to the base realizes d on at most

    6*5+18*27=516=6*86

vertices. The two d=7,9 bases use twelve vertices. For every q>=86, append complete six-blocks to reach exactly 6q vertices without changing the deficit. Deficit zero is realized by q complete six-blocks. The bulk interval of Section 5 covers all d>=285 that respect the lower endpoint. Thus no gap remains in the positive construction range.

Combining these constructions with the lower bound of Section 1, the earlier upper degree bound, and the audited exclusions d=1,...,6,8 proves the stated theorem. QED.

## Scope, dependencies and formalization

The direct proof replaces the two most substantial external theorem dependencies of the previous assembly with a finite switching argument, a local seven-edge block and elementary degree counting. It is not a proof of the structural exclusions from scratch: those earlier reviewed proofs are still required. The explicit q>=86 threshold is only an upper bound on the true eventual threshold. The external edges in the switching lemma are proved to exist by finite minimization, not by an unchecked randomized algorithm.

The new formalization targets are the ordinary low-degree counting bound, the finite stub partition and switch operation, the local internal matching, and the general padding theorem. The already checked four concrete twelve-vertex certificates are not repeated. The entire theorem is not yet formalized. The priority audit must distinguish the new direct coverage and threshold from the published approximate-spectrum theorem and from the earlier analogous five-star classification.
