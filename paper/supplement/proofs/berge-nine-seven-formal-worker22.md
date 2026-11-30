# Formal maximum-seven obstruction at order nine

Worker 22, Corte10. The earlier conventional argument in
`berge-nine-analytic-maxseven-worker22.md` is now certified in two new
Lean modules. The earlier note is retained unchanged as a historical
record of the argument before formal verification.

## Literal wide branch

`CampaignII/BergeNineSevenWide.lean` proves
`CampaignII.Berge.NineSeven.wide_seven_impossible`: for a saturated
three-uniform Berge-star-free system of order nine and size twenty with
degree cap seven, a wide degree-seven center is impossible.
The proof constructs its five-vertex core F and four-vertex exterior Q.
For W the strong wide members of F and J the weak members of F, the
literal incidence bounds give

    sum_Q degree <= 12 + 2|W| + 4|J| + choose(5-|W|,2),
    sum_Q degree >= 25 + 2|J|.

Here 1<=|W|<=5, |J|<=1 and |W|+|J|<=5. The two inequalities are
incompatible. The crossing triples are counted by injections and
cardinality inequalities, not by hypergraph enumeration.

## Literal narrow branch

`CampaignII/BergeNineSevenNarrow.lean` proves `narrow_cut` and
`tight_weight`. At a narrow degree-seven vertex v, its shadow N has
five vertices and the exterior R has three. The exact inequality is

    13 + sum_R shadow_degree <= sum_N shadow_degree.

Equality implies codegree(v,x)=|shadow(x) intersect N| for every x in N.
For arbitrary nonnegative weights f of total at most three, upper
bounds s(x)<=5+f(x) on N and lower bounds s(x)+f(x)>=5 on R therefore
force all these bounds to be exact.

The theorem `no_weak_impossible` uses the deficit weights 7-degree.
The three degree-six vertices must see every degree-seven vertex.
The codegree-one endpoint of an exceptional link pair then has at
most four shadow neighbors, although its degree seven requires five.

The theorem `weak_impossible` treats the unique vertex of degree
four or five. Replacing its deficit weight by one shows that every
degree-seven vertex sees it. The shadow-size-seven case contradicts
the tightness conditions for any remaining degree-six vertex. In
the shadow-size-eight case, all other shadow sizes must be five.
Tightness then gives codegree four from the weak vertex to each of
at least seven degree-seven vertices, contradicting its total
codegree budget of at most ten.

The final theorem is

    CampaignII.Berge.NineSeven.maxseven_impossible E hs hn hm hmax : False

with hn : Fintype.card V=9, hm : E.card=20, and
hmax : forall x, degree E x<=7. This combines the wide and narrow
branches; it assumes neither a computer-generated exclusion nor a
degree-profile enumeration.

## Verification

Both new modules were compiled with Lean 4.19.0 using CPU0,
one Lean thread and timeout 75 seconds. Wide final successful session
42346; narrow final successful session 28166. Both actual exit codes
are zero. All eight printed axiom lists contain exactly propext,
Classical.choice and Quot.sound. The logs have only harmless
unused-section-variable warnings. The emitted oleans, sources,
logs, exit files and proof notes are covered by the accompanying
hash manifest. No historical module was rebuilt and no root module
was edited.

Together with the separately certified degree-nine obstruction and
the coordinator's degree-eight exclusion, this theorem discharges
the final maximum-degree branch for (9,20). Integration into the
global classification is the coordinator's responsibility.
