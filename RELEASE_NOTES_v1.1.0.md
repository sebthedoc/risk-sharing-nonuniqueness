# v1.1.0: three agents, existence and uniqueness on finite state spaces

## New
- `lean/AKN3Uniqueness.lean`: for three CARA agents and a finite state space, `det(J_r) > 0`
  (`AKN3Det.akn3_detJr_pos`) and existence and uniqueness of the solution of the equilibrium
  conditions (`AKN3Uniq.akn3_nash_existsUnique`), for all risk tolerances and beliefs.
  Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.
- `scripts/verify_n3_determinant.py`: exact rational check of the determinant certificates printed
  in the paper (standard library only).

## Changed
- README, `CITATION.cff` and `lakefile.toml` updated. The other six Lean files and five scripts are
  unchanged since v1.0.1.

## What this settles
On finite state spaces, multiple equilibria are possible exactly when there are at least four agents
and at least three states. Three agents on general probability spaces remain open.

The equivalence between the equilibrium conditions and Nash equilibrium (Anthropelos and Kardaras
2017, Theorem 4.2) is cited, not formalized.
