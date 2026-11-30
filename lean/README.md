# Lean formalization

The pinned project preserves all local proof sources byte-for-byte.
See [CORRESPONDENCE.md](CORRESPONDENCE.md) for the exact mathematical scope.

Lean **4.19.0**, Mathlib commit
`c44e0c8ee63ca166450922a373c7409c5d26b00b`.
Install the specified toolchain with Elan and preserve `lake-manifest.json`.

## Build and audit

From `lean/`:

```sh
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Sigma Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Fin.VecNotation Mathlib.Data.Finset.Card Mathlib.Data.Finset.Max Mathlib.Data.Finset.Powerset Mathlib.Data.Finset.Sum Mathlib.Data.Fintype.Basic Mathlib.Data.Fintype.Card Mathlib.Data.Fintype.EquivFin Mathlib.Data.Fintype.Powerset Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Sigma Mathlib.Data.Fintype.Sum Mathlib.Data.List.FinRange Mathlib.Data.List.Nodup Mathlib.Data.Nat.Choose.Basic Mathlib.Data.Set.Finite.Basic Mathlib.Logic.Equiv.Fin.Basic Mathlib.Tactic.FinCases Mathlib.Tactic.IntervalCases Mathlib.Tactic.NormNum
lake clean campaign_ii
lake build
lake env lean -j 1 Audit.lean
```

From the repository root, after dependency installation:

```sh
python3 verification/verify_formal.py --output verification/lean-replay
python3 verification/verify_integrity.py
```

The accepted original checks used existing pinned dependency objects.
All reported main-theorem axioms were `propext`, `Classical.choice`,
and `Quot.sound`. The standalone clean rebuild is a reproduction
procedure, not a claim that it was executed here. No dependency
checkout or compiled object is bundled. Archived checks and source
hashes are in [verification/lean-2026-11-30](../verification/lean-2026-11-30/).

The new packaged root and audit were also checked successfully using the
byte-matched pinned objects (10 standard-axiom reports); these logs are
included in the archived verification directory. This is not a fresh
standalone clean build.
