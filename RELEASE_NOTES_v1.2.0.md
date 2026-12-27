# v1.2.0: unique equilibrium for three agents (any probability space) and four equal agents

## New
- `lean/AKN3UniquenessGeneral.lean`: for three CARA agents on an arbitrary probability space, with
  `exp(C*_i/delta_i)` integrable (true for every Arrow-Debreu allocation), the equilibrium
  conditions (N1)-(N3) of Anthropelos and Kardaras have exactly one solution
  (`AKN3Gen.akn3_nash_existsUnique_general`, `AKN3Paper.paper_existsUnique`).
  Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.
- `lean/AKEqualFour.lean`: existence and uniqueness for four agents with equal risk tolerances on an
  arbitrary probability space (`AKPD.akn4_equal_existsUnique`); the same for any number of agents
  under a state-by-state definiteness condition (`AKPD.nash_existsUnique`), which fails for five equal
  tolerances (`AKPDPaper.not_pd_five`). That is a limit of the method, not non-uniqueness.

## Changed
- README, `CITATION.cff` and `lakefile.toml` updated. The other seven Lean files and six scripts are
  unchanged since v1.1.0.

## What this settles
With three agents the Nash equilibrium is unique. For every number of agents from four on there are
risk tolerances and beliefs with several equilibria (not every choice of them gives several: with
four equal tolerances the equilibrium is unique). Equal tolerances with five or more agents are open.

Existence was already proved by Anthropelos and Kardaras (2017, Theorem 4.7). The equivalence of
(N1)-(N3) with the best-response definition of equilibrium (their Theorem 4.2) is cited, not
formalized.
