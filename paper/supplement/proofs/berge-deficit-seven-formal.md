# Global deficiency restriction at edge deficit seven

Let E be a simple finite Berge-K_{1,6}-saturated triple system of order
6q and |E|+7=20q. Its total degree defect is exactly 21 by the
degree-sum identity. Then at most two vertices lack a literal
five-witness.

Proof. Suppose the actual deficient set D has at least three vertices.
The certified four-element incidence-cover theorem implies degree at
most six at each of them. The degree-ten isolation theorem for total
defect at most 24 gives an isolated residual Z of order divisible by
six after removing all degree-ten vertices. Every vertex of Z has
degree at most nine; all deficient vertices lie in Z. The residual
cannot have order six, since saturation on an isolated six-set forces
every triple to occur, which gives degree ten. It is nonempty.

Let W,L,F,P be the subsets of Z of degrees at most 8,7,6,5,
respectively. The nested threshold budget
|Z|+|W|+|L|+|F|+|P|<=21 follows by summing pointwise contributions
bounded above by 10-degree. D is contained in W,L,F, so |Z|<=12.
The order condition and exclusion of six force |Z|=12. Equality of
the budget forces |D|=|W|=|L|=|F|=3 and P empty. In particular W=D.
The deficient vertices have degree exactly six and all other residual
vertices degree nine. The former have exactly four shadow neighbors by
the certified deficient-degree equality theorem, and the latter have
exactly five by the high-degree shadow lemma. Choose a degree-nine
vertex in Z\D, which is nonempty. Its required wide neighbor lies in Z
by isolation and must have at least six shadow neighbors, contradiction.

The proof is formalized against literal saturation and incidence
definitions in BergeDeficitSevenDeficiency.lean:
deficit_seven_at_most_two_deficient and
edge_deficit_seven_at_most_two_deficient. No assumption about the
existence or nonexistence of deficit-seven examples is used. The theorem
restricts the existing realized deficit-seven class and does not
modify the spectrum or any witness table.
