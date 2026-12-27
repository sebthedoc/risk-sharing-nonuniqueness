# v1.4.0: equal risk tolerances for all n >= 5; at least three equilibria on an open set

## New
- `lean/AKEqualAll.lean`: for equal risk tolerances `1/n`, with `n >= 7` and `|Omega| >= 4` or
  `n >= 5` and `|Omega| >= 5`, there are beliefs with an equilibrium with `det(J_r) < 0`
  (`AKEqualAll.equal_tolerance_negative_det_all`). With the Brouwer degree theorem (cited, not
  formalised) this gives at least two equilibria.
- `lean/AKThreeEquilibria.lean`: wherever an equilibrium with `det(J_r) < 0` exists, a nonempty open
  set of beliefs has at least three equilibria
  (`three_equilibria_of_negative_witness`, `three_equilibria_equal_tolerances`,
  `three_equilibria_all_n4_m3`). The degree theorem is NOT formalised: it is the explicit hypothesis
  `AKThreeEquilibria.DegreeTheorem` of these theorems. That the equilibrium conditions describe Nash
  equilibrium is the theorem of Anthropelos and Kardaras, also cited.

Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `admit` or `native_decide`.

## Open
Equal risk tolerances for `|Omega| = 3` with `n >= 5`, and for `(n, |Omega|)` = (5,4), (6,4).

## Changed
- README, `CITATION.cff` and `lakefile.toml` updated. The ten earlier Lean files and six scripts are
  unchanged since v1.3.0.
