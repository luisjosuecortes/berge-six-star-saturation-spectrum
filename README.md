# The exact saturation spectrum of three-uniform Berge six-stars

**Luis Josué Cortés Anzurez**

[Paper (PDF)](paper/main.pdf) · [Lean proof](lean/) · [Verification guide](lean/README.md) · [Paper-to-Lean correspondence](lean/CORRESPONDENCE.md) · [Detailed proofs](paper/supplement/PROOF-INDEX.md)

## Main result

Let $S(n)$ be the set of possible edge counts $m$ in a simple
three-uniform Berge-$K_{1,6}$-saturated hypergraph on $n$ vertices.
For $0\le n\le6$, $S(n)=\{\binom n3\}$.
For $n\ge7$, put $D=10n-3m$. Then $m\in S(n)$ exactly when
$D\ge0$, $5n\le3m+12$, $(n,m)$ is not one of
$(7,8),(7,9),(8,10),(9,11)$, and the following table holds:

| $n\bmod6$ | Allowed $D$ |
|---:|---|
| 0 | 0, 21, or $D\ge27$ |
| 1 | 10, or $D\ge19$ |
| 2 | 20, or $D\ge26$ |
| 3 | 27, or $D\ge33$ |
| 4 | $D\ge28$ |
| 5 | 20, or $D\ge26$ |

The defining equality enforces $D\equiv n\pmod3$. The theorem covers
every finite order, not merely sufficiently large orders.
The constructive direction supplies actual hypergraphs, and the
preferred negative proof is structural. The main paper and its
indexed proof supplement together give the detailed conventional proof.

The declarations `CampaignII.Berge.arbitrary_realized_iff_exact_spectrum_analytic`
and `CampaignII.Berge.arbitrary_realized_iff_exact_spectrum`
have the identical unconditional conclusion. The latter includes
an independently checked finite-refutation route for one local
obstruction. Both routes are bundled in Lean (190 and 305 local modules
respectively, 312 distinct in their union). The 285 required small
nonzero-residue positive realizations are supplied with independent
exact Python checks.

## Formal verification

The project uses Lean **4.19.0** and Mathlib at commit
`c44e0c8ee63ca166450922a373c7409c5d26b00b`.
After installing the pinned dependencies as described in [lean/README.md](lean/README.md):

```sh
cd lean
lake clean campaign_ii
lake build
lake env lean -j 1 Audit.lean
```

The accepted campaign checks of the literal main statements exited zero
with only `propext`, `Classical.choice` and `Quot.sound`.
The source closure is copied byte-for-byte and the historical logs
are preserved. The clean standalone build is a reproduction procedure,
not a claim that it was already run on this disk-constrained host.

## Contents

| Directory | Contents |
|---|---|
| [paper/](paper/) | Article, LaTeX source and bibliography |
| [lean/](lean/) | Complete Lean source project, pinned dependencies and verification instructions |
| [verification/](verification/) | Exact computations, supporting data and recorded Lean verification |

No downloaded dependencies or compiled Lean artifacts are bundled.

## Citation

Luis Josué Cortés Anzurez, *The exact saturation spectrum of three-uniform Berge six-stars*.
Citation metadata: [CITATION.cff](CITATION.cff).
Author profile: [luisjosuecortes](https://github.com/luisjosuecortes).

The manuscript has not been externally refereed. Formal certification
establishes the stated mathematics, not an exhaustive priority claim.

The new packaged root and audit were also checked successfully using the
byte-matched pinned objects (10 standard-axiom reports); these logs are
included in the archived verification directory. This is not a fresh
standalone clean build.
