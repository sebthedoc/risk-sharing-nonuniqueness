# v1.3.0: equal risk tolerances do not force uniqueness (five to eight agents)

## New
- `lean/AKEqualMulti.lean`: exact rational equilibria with `det(J_r) < 0`, each realised by beliefs that
  satisfy the equilibrium conditions (N1)-(N3):
  - equal risk tolerances `1/n` for `n = 5`, `|Omega| >= 6`; `n = 6`, `|Omega| >= 5`; `n = 7, 8`,
    `|Omega| >= 4` (`AKEqualMulti.equal_tolerance_negative_det`);
  - `(n, |Omega|) = (4, 3)` with every risk tolerance at most `0.5045688`, sum one
    (`AKEqualMulti.low_max_tolerance_negative_det`).
  Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.

With the Brouwer degree theorem (cited, not formalised) a negative determinant gives at least two
equilibria. Three equilibria are not proved.

## Open
Equal risk tolerances for `n >= 9` (with `|Omega| >= 3`), and for `(n, |Omega|)` = (5,3), (5,4), (5,5), (6,3), (6,4), (7,3), (8,3).

## Changed
- README, `CITATION.cff` and `lakefile.toml` updated. The other nine Lean files and six scripts are
  unchanged since v1.2.0.
