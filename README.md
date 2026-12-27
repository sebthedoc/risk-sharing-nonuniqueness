# Multiplicity and Uniqueness of Nash Equilibria in Strategic Risk Sharing

Companion Lean 4.36.0 formalizations and numerical verification scripts for:

> Sebastian Sonntag (2026), *Multiplicity and Uniqueness of Nash Equilibria in Strategic Risk Sharing*.

This repository provides self-contained, verified artifacts addressing the uniqueness question left open in Section 3.4 of Anthropelos and Kardaras (2017, *Finance and Stochastics* 21(3):815-865; arXiv:1412.4208v3) for CARA risk-sharing games.

## Overview

**With three agents the Nash equilibrium is unique on any probability space. For every $n \ge 4$ there are risk tolerances and beliefs with several equilibria.** On finite state spaces, such risk tolerances and beliefs exist exactly when $n \ge 4$ and $|\Omega| \ge 3$ (not every choice of them gives several equilibria). With four agents and equal risk tolerances the equilibrium is again unique (any probability space), but equal tolerances do not force uniqueness in general: for every $n \ge 5$ with equal risk tolerances and enough states there are beliefs with several equilibria, and, given the degree theorem (cited, not formalised), a nonempty open set of beliefs with at least three. Existence of an equilibrium is due to Anthropelos and Kardaras; the equivalence of their equilibrium conditions with the best-response definition is their Theorem 4.2 and is cited, not formalized.

The companion artifacts cover four main components:

1. **Explicit non-uniqueness at $n = 4, |\Omega| = 3$:** An exact rational, $\mathbb{Z}_2$-symmetric 4-agent, 3-state game possessing at least three distinct Nash equilibria satisfying Propositions 3.5 and 3.6 of Anthropelos and Kardaras (2017), certified via elementary $\operatorname{arctanh}$ bounds and the intermediate value theorem.
2. **Lifting to all $n \ge 4, |\Omega| \ge 3$:** State-splitting and dummy-agent lifting of a strictly feasible negative-Jacobian equilibrium ($\det(J_r) < 0$) to every $n \ge 4$ and every finite $|\Omega| \ge 3$, together with a numerical $\delta_{\max}$-threshold script.
3. **Coercivity, properness, and Brouwer degree reduction:** $\delta$-weighted coercivity bounds, boundary separation, linear-growth potential bounds, and the algebraic index-sum reduction to local positivity $\det(J_r) > 0$.
4. **Three agents, finite $\Omega$: existence and uniqueness** for all risk tolerances and beliefs, via $\det(J_r) > 0$ and a continuation argument (`lean/AKN3Uniqueness.lean`), with exact certificates (`scripts/verify_n3_determinant.py`). Further results:
   - Asymptotic corner theorem as $\delta \to (0, 0, 1)$ in both regular and collapse regimes.
   - Global unconditional positivity $\det(J_r) > 0$ at the symmetric point $\delta = (1/3, 1/3, 1/3)$ for all finite $\Omega$.
   - Exact finite-state difference identity for $D(A_r, B_r)$ and unconditional proof of $\det(J_r) \ge \det(A_r) > 0$ for $n = 3, |\Omega| = 2$.

Three agents on general probability spaces: existence and uniqueness for the equilibrium conditions (`lean/AKN3UniquenessGeneral.lean`). Four agents with equal risk tolerances: the same (`lean/AKEqualFour.lean`), through a state-by-state definiteness condition that works for any number of agents when it holds and fails for five equal tolerances. That failure by itself is a limit of the method. Multiplicity with equal tolerances is shown separately (`lean/AKEqualAll.lean`, which extends `lean/AKEqualMulti.lean`): exact equilibria with $\det(J_r) < 0$, each realised by beliefs, hence by the (cited) degree theorem at least two equilibria, for $n \ge 7, |\Omega| \ge 4$ and for $n \ge 5, |\Omega| \ge 5$. `lean/AKEqualMulti.lean` also gives such a point at $(n, |\Omega|) = (4, 3)$ with every risk tolerance at most $0.5045688$ (sum one). Equal tolerances remain open for $|\Omega| = 3$ with $n \ge 5$ and for $(n, |\Omega|) = (5,4), (6,4)$.

`lean/AKThreeEquilibria.lean` proves that wherever such a negative witness exists, a nonempty open set of beliefs has at least three equilibria. **The degree theorem is not formalised: it is an explicit hypothesis (`AKThreeEquilibria.DegreeTheorem`) of these theorems, not an axiom.** Sard's theorem and the inverse function theorem are those of Mathlib. The statement does not say that the beliefs of the witness themselves have three equilibria.

## Repository Structure

```text
.
├── lean/
│   ├── AKDisproofFull.lean   # Full 3-equilibrium non-uniqueness proof (n = 4, |Omega| = 3)
│   ├── AKAllN4.lean          # Negative-Jacobian lifting for all n >= 4, |Omega| >= 3
│   ├── AKN3Degree.lean       # Weighted coercivity, tail bounds, index-sum reduction
│   ├── AKN3Corner.lean       # n = 3 asymptotic corner theorem: delta -> (0, 0, 1)
│   ├── AKN3Sym.lean          # n = 3 symmetric theorem: delta = (1/3, 1/3, 1/3)
│   ├── AKN3DB.lean           # n = 3 general D(A_r, B_r) identity and |Omega| = 2 uniqueness
│   ├── AKN3Uniqueness.lean   # n = 3, finite Omega: det(J_r) > 0, existence and uniqueness
│   ├── AKN3UniquenessGeneral.lean  # n = 3, any probability space: existence and uniqueness
│   ├── AKEqualFour.lean      # equal tolerances, n = 4: existence and uniqueness; general PD condition
│   ├── AKEqualMulti.lean     # equal tolerances, n = 5..8: negative-Jacobian witnesses; (4,3) lower point
│   ├── AKEqualAll.lean       # equal tolerances, all n >= 5: negative-Jacobian witnesses
│   └── AKThreeEquilibria.lean  # at least three equilibria on an open set, given the degree theorem
├── scripts/
│   ├── verify_ak_brackets.py # 60-digit mpmath + Fraction check of disjoint root brackets
│   ├── hunt_ak_n4.py         # Multi-core delta_max threshold sweep for n >= 4
│   ├── check_corner.py       # Numerical checks for the delta -> (0, 0, 1) corner theorem
│   ├── check_n3_sym.py       # Numerical checks for n = 3, delta = (1/3, 1/3, 1/3)
│   ├── probe_db.py           # 80-digit mpmath hunter for D(A_r, B_r) + det(B_r)
│   └── verify_n3_determinant.py  # exact check of the n = 3 determinant certificates
├── CITATION.cff
├── LICENSE
├── lakefile.toml
└── lean-toolchain
```

## Theorem-to-Lean Correspondence

| Paper section / result | Lean file | Key formalized declarations |
|---|---|---|
| Section 3, Theorem `thm:disproof`: at least three distinct Nash equilibria at $n = 4, |\Omega| = 3$ | `lean/AKDisproofFull.lean` | `ak_4agent_3state_nonuniqueness`, `IsNashEq`, `isNashEq_z1`, `log_bounds_of_ge_one` |
| Section 4, Theorem `thm:all_n4`: negative-Jacobian equilibrium for all $n \ge 4, |\Omega| \ge 3$ | `lean/AKAllN4.lean` | `AKAllN4.ak_all_n4_m3_counterexample`, `AKAllN4.JFun_col_sum_eq_zero`, `AKAllN4.SFun_pos` |
| Section 4, Proposition `prop:low`: a lower point at $(n, |\Omega|) = (4, 3)$ | `lean/AKEqualMulti.lean` | `AKEqualMulti.low_max_tolerance_negative_det` |
| Section 6, Remark `rem:unweighted`, Lemma `lem:coercivity`, Theorem `thm:degree`: weighted coercivity and index-sum reduction | `lean/AKN3Degree.lean` | `AKN3Degree.unweighted_inner_prod_neg_counterexample`, `AKN3Degree.weighted_coercivity_linear`, `AKN3Degree.boundary_separation_bound`, `AKN3Degree.potential_linear_growth`, `AKN3Degree.homotopy_ne_zero`, `AKN3Degree.existsUnique_of_index_sum_one` |
| Section 9, Theorem `thm:corner`: $n = 3$ asymptotic corner theorem as $\delta \to (0, 0, 1)$ | `lean/AKN3Corner.lean` | `AKN3Corner.regular_detA_limit_pos`, `AKN3Corner.regular_corner_DB_eq_three_cs`, `AKN3Corner.regular_corner_detJr_ge_detA`, `AKN3Corner.collapse_corner_DB_pos` |
| Section 10, Theorem `thm:sym`: $n = 3$ symmetric theorem $\delta = (1/3, 1/3, 1/3)$ for all finite $\Omega$ | `lean/AKN3Sym.lean` | `AKN3Sym.sym_n3_pointwise_quad_pos`, `AKN3Sym.sym_n3_detJr_pos`, `AKN3Sym.sym_n3_tr_Jr_ge_four_thirds` |
| Section 11 (two-state uniqueness, $n = 3, |\Omega| = 2$) and $D(A_r, B_r)$ identity | `lean/AKN3DB.lean` | `AKN3DB.general_DAB_eq_double_sum_diff`, `AKN3DB.general_DAB_eq_u_double_sum`, `AKN3DB.two_state_DAB_nonneg`, `AKN3DB.two_state_DB_nonneg`, `AKN3DB.two_state_detJr_ge_detA`, `AKN3DB.two_state_detJr_gt_detA_of_nonconst`, `AKN3DB.three_state_detB_eq_u_det` |
| Section 7, Theorems `thm:n3_unique` and `thm:n3_det`: existence and uniqueness for $n = 3$, finite $\Omega$ | `lean/AKN3Uniqueness.lean` | `AKN3Uniq.akn3_nash_existsUnique`, `AKN3Det.akn3_detJr_pos` |
| Section 7, Theorem `thm:n3_general`: $n = 3$, general probability space | `lean/AKN3UniquenessGeneral.lean` | `AKN3Gen.akn3_nash_existsUnique_general`, `AKN3Paper.paper_existsUnique` |
| Section 8, Proposition `prop:pd`, Theorem `thm:equal_four`: four agents, equal risk tolerances | `lean/AKEqualFour.lean` | `AKPD.akn4_equal_existsUnique`, `AKPD.nash_existsUnique`, `AKPDPaper.paper_form`, `AKPDPaper.not_pd_five` |
| Section 8, Theorem `thm:equal_multi`: equal tolerances do not force uniqueness, all $n \ge 5$ | `lean/AKEqualAll.lean` | `AKEqualAll.equal_tolerance_negative_det_all`, `AKEqualAll.exists_equilibrium` |
| Proposition `prop:three`: at least three equilibria on an open set of beliefs (degree theorem as hypothesis) | `lean/AKThreeEquilibria.lean` | `AKThreeEquilibria.three_equilibria_of_negative_witness`, `AKThreeEquilibria.three_equilibria_equal_tolerances`, `AKThreeEquilibria.three_equilibria_all_n4_m3` |

All twelve Lean files target `leanprover/lean4:v4.36.0` with Mathlib `v4.36.0` and use no `sorry`, no `admit`, and no custom axioms.

## Reproduction

### Lean 4 verification

With [elan](https://github.com/leanprover/elan) installed, run one command from the repository root to fetch the pinned Mathlib `v4.36.0` cache and type-check all twelve modules:

```bash
lake exe cache get && lake build
```

To verify a single file directly after fetching the cache:

```bash
lake env lean lean/AKDisproofFull.lean
```

### Python numerical verification scripts

Each script in `scripts/` is standalone. For the high-precision bracket and threshold checks:

```bash
python3 scripts/verify_ak_brackets.py
python3 scripts/hunt_ak_n4.py
python3 scripts/check_corner.py
python3 scripts/check_n3_sym.py
python3 scripts/probe_db.py
python3 scripts/verify_n3_determinant.py   # standard library only; ends with ALL CHECKS PASSED
```

Dependencies vary by script (standard library `fractions` plus `mpmath` and, for optimization sweeps, `numpy`/`scipy`).

## Scope Note

Every algebraic identity, analytic coercivity estimate, corner bound, symmetric positive-definiteness argument, two-state uniqueness inequality, three-agent existence and uniqueness statements, lifting construction, and rational root-bracket enclosure listed in the table above is formally checked in Lean 4.36.0 using standard axioms only.

For three agents, `akn3_nash_existsUnique` (finite state space) and `akn3_nash_existsUnique_general`, `paper_existsUnique` (any probability space) state existence and uniqueness of the solution of the equilibrium conditions; that these conditions characterise Nash equilibrium is Theorem 4.2 of Anthropelos and Kardaras and is cited, not formalized. Some Lean positivity certificates differ from those printed in Section 7 of the paper, which `scripts/verify_n3_determinant.py` checks.

The smooth Brouwer degree / Poincaré-Hopf step invoked in Section 6 to pass from the proper homotopy non-vanishing (`homotopy_ne_zero`) and global non-degeneracy (`det(J_r) > 0` at every equilibrium) to the integer index-sum identity $\sum_{z: F(z)=0} \operatorname{sgn} \det(J_r(z)) = 1$ is cited from the standard differential-topology literature rather than formalized from scratch in Lean:

- John W. Milnor (1965), *Topology from the Differentiable Viewpoint*, University Press of Virginia.
- Victor Guillemin and Alan Pollack (1974), *Differential Topology*, Prentice-Hall.

`lean/AKThreeEquilibria.lean` takes exactly this sum identity, for regular games, as its hypothesis `DegreeTheorem`.

The finite-set combinatorial consequence (`existsUnique_of_index_sum_one`) is formalized in `lean/AKN3Degree.lean`.

## Citation

Version 1.4.0 is archived at [doi:10.5281/zenodo.25693270](https://doi.org/10.5281/zenodo.25693270); all versions: [doi:10.5281/zenodo.25667409](https://doi.org/10.5281/zenodo.25667409).

See [CITATION.cff](CITATION.cff) for structured citation metadata (CFF 1.2.0).

## License

This repository is licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE).
