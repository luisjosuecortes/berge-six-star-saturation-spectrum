# Reproducibility checks

```sh
python3 verification/verify_integrity.py
python3 verification/verify_seeds.py
python3 verification/verify_small_positive.py
```

These standard-library programs check literal triples, all missing triples,
actual link ranks, rank/deficiency compatibility, and exact sizes.
The latter verifies 66 input edge lists and all 285 required small
nonzero-residue realizations. The results are positive constructions,
not negative inferences from an unsuccessful search.

The detailed conventional proof bundle is indexed in
[paper/supplement/PROOF-INDEX.md](../paper/supplement/PROOF-INDEX.md).
Both formal source closures and the original successful checks are
recorded in `lean-2026-11-30/`. The internal source reviews are retained
in `reviews/`. For a clean fresh build, follow the [Lean guide](../lean/README.md).
