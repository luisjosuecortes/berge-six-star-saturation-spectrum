# Exclusion of deficit six for saturated three-uniform Berge six-stars

**Status:** conventional proof, derived by Team D and checked by the coordinator against the residual-core lemmas. Full Lean formalization and bibliographic novelty audit are pending.

Let H be a finite simple 3-uniform Berge-K_{1,6}-saturated hypergraph on n vertices, with 6 dividing n. Put d=10n/3-|E(H)|. Then d is not six.

## Residual reduction

Assume d=6 and delete isolated complete K_6^(3) components. By Sections 3–5 of `equipos/B-K16-next.md`, the resulting saturated residual F has 12 vertices, total degree defect D=18, and no degree-ten vertex. Put Y={v:deg_F(v)=9}, X={v:deg_F(v)=8}, Z={v:deg_F(v)<=7}, with sizes y,x,z. The link graphs of Y and X are respectively K_5-e and K_5-2e. Thus their shadow degrees are five, and every codegree involving Y is either three or four. Degree accounting gives x+2z<=6 and y=12-x-z>=6+z.

## Shadow-degree lemma

In any such residual with no degree-ten vertex, every vertex v in Y has a shadow-neighbor of shadow degree at least six. For otherwise the closed shadow-neighborhood P of v has six vertices, each of shadow degree at most five. The link at v contains K_5-e, so the induced shadow on P is K_6 or K_6-e. In the first case no shadow edge leaves P. In the second case only the two endpoints of the missing pair can have an external shadow-neighbor, at most one each. A triangle crossing the cut would need two crossing edges with a common endpoint. The only remaining possibility is a common external neighbor of the two missing-pair endpoints, which cannot form a triangle since those endpoints are nonadjacent. Thus no crossing edge could belong to a triangle. Every shadow edge is in a hyperedge, hence in a triangle; no shadow edge leaves P in either case. Then saturation forces the hypergraph on P to be complete, since adding a missing triple within an isolated six-vertex block cannot create a Berge six-star. This contradicts deg_F(v)=9.

Let W be the set of vertices of shadow degree at least six. Then W is contained in Z. Each w in W has at most four neighbors in Y, because each such pair has codegree at least three and the total codegree sum at w is at most 14. The lemma implies y<=4|W|<=4z. Together with y>=6+z and x+2z<=6 this forces z=2 or z=3.

## Degree-seven links with large support

A graph with incidence-matching rank at most five, no isolated vertices, seven edges and at least six vertices is K_4 disjoint union K_2. Indeed the identity rho(L)=|V(L)|-number_of_tree_components forces at least one tree component. The total rank available to cyclic components is then at most four. A rank-four cyclic component has four vertices and at most six edges; a remaining rank-one tree contributes one edge. If the total cyclic rank is at most three, its components contribute at most three edges, and the remaining tree components contribute at most two, or fewer if total rank is smaller. A forest has at most five edges. Therefore seven edges require precisely a complete four-vertex cyclic component and a single-edge tree component. In this link the two endpoints of the single edge have codegree one with the center, and neither can belong to Y or X.

## Two cases

If z=2, then y>=8 and y<=8, so y=8, x=2. The exact defect sum forces both vertices of Z to have degree seven. Both must belong to W, because one vertex covers at most four members of Y. The link classification above forces each of them to have two distinct codegree-one neighbors in Z other than itself. This is impossible when z=2.

If z=3, the inequality x+2z<=6 forces x=0, y=9, and the exact defect sum again forces all members of Z to have degree seven. All three must belong to W, since two vertices cover at most eight members of Y. Their links are K_4 disjoint union K_2, so none has a codegree-four neighbor. Consequently the graph on Y whose edges are the codegree-four pairs is 3-regular on nine vertices, by the K_5-e links at Y. Its degree sum would be 27, contradicting the handshake lemma.

Both cases are impossible. This proves the theorem.

Together with the earlier exclusions, the conventional results now exclude positive deficits one through six. The known lantern construction realizes ten. Deficits seven, eight and nine are still unresolved by this argument. No full-spectrum or Lean-completion claim is made.
