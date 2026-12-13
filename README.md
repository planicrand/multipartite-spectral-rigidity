# Spectral rigidity of balanced complete multipartite graphs

## Preprint v0.5 and Lean Checkpoint 14

* Teruaki Murakami, *Spectral rigidity and the nearest-neighbour transition of balanced complete multipartite graphs*, revised preprint v0.5 (13 December 2026). [PDF](paper/v0.5/paper.pdf) · [LaTeX](paper/v0.5/paper.tex).
* The verified companion is `import UnifiedSpectralRigidityLean.V05`. Its [final declarations](UnifiedSpectralRigidityLean/V05/Final.lean) include `joint_stability`, `joint_sq_limit`, `joint_phase`, and `exact_threshold`.
* The [build and audit logs](verification/) record a successful Lean 4.19.0 build and 582 audited declarations. All audited dependencies are within `propext`, `Classical.choice`, and `Quot.sound`. This audit is for V05, not a claim that every older numerical certificate or every sentence of the manuscript was formalized.

To reproduce the Checkpoint 14 verification from the repository root:

```sh
lake exe cache get
bash verify_v05.sh --check-open
```

## Previous release (v0.3)

Lean companion to *Unified Spectral Rigidity*, manuscript revision v0.3.
[Read the preprint PDF](paper/paper.pdf) or its [LaTeX source](paper/paper.tex).
The two original development namespaces are preserved so earlier theorem
names stay usable. The public entry point is `import UnifiedSpectralRigidityLean`.

## Paper → Lean
| Manuscript claim | Lean declaration |
| --- | --- |
| Eventual exact cospectrality and uniqueness for every fixed r ≥ 3 | `UnifiedSpectralRigidityLean.eventual_exact_cospectrality`, `MultipartiteRigidityLean.spare_attains_minima` |
| Limits of both distances and four-part specialization | `MultipartiteRigidityLean.cospectrality_limits`, `MultipartiteRigidityLean.four_part_limits` |
| Uniform structural stability | `UnifiedSpectralRigidityLean.uniform_structural_stability` |
| Exact nearest tripartite graph for every n ≥ 3 and both objectives | `UnifiedSpectralRigidityLean.tripartite_exact` |
| Same balanced graph and same candidate in both developments | `UnifiedSpectralRigidityLean.balanced_models_iso`, `UnifiedSpectralRigidityLean.spare_models_iso` |
| Principal submatrix selection, tail interlacing, finite tail optimization | `UnifiedSpectralRigidityLean.principal_selection`, `tailEnergy_induced_le`, `tailMass_induced_le`, `finite_tail_optimization`, `finite_energy_minimum` |
| Limiting spectral formula and finite-template optimization | `MultipartiteRigidityLean.quotient_ordered_spectrum_cluster_limit`, `template_l1_limit`, `template_sqL2_limit`, `finite_template_minimizers_eventually_constant` |
| Unique limiting optimizer | `MultipartiteRigidityLean.reduced_l2_classification`, `limit_two_distance_inequality` |
| Computable cubic formula (eventually) and scope at r = 2 | `MultipartiteRigidityLean.cospectrality_eventually_cubic`, `bipartite_sqrt_euclidean_limit`, `bipartite_sqrt_eventually_no_bounded_template` |

The bridge relabels actual vertices, proves two graph isomorphisms, transports
the characteristic polynomials and ordered spectra, and reconciles distance
argument order. It does not assert that matching names imply matching models.
The second distance is **squared** Euclidean distance. The finite optimization
theorem gives an actual minimizer from the two listed orders and proves
positivity; equality with the infimum follows from the minimum statement.

## New in v0.3
The manuscript and `limitSqL2_even_lattice` prove that
r²(r−1)²Φ₂ is a nonnegative **even** integer. The trace-square
parity lemma covers integer matrices without a symmetry assumption.
The formal lower gap over all fixed nonoptimal templates is 2/[r²(r−1)²], double the v0.2 bound;
`limiting_arithmetic_separation` and both eventual margins use it.

## New in v0.2
* **Arithmetic separation (manuscript label `thm:lattice`):**
  `limitSqL2_lattice` produces a nonnegative integer witness for
  r²(r−1)²Φ₂. `limiting_arithmetic_separation` proves both displayed
  bounds for the same template model used by the optimization theorem.
  `eventually_sqL2_margin_finset` gives an eventual half-gap simultaneously
  for a finite family of nonoptimal templates, without an effective n threshold.
* **Real affine relaxation (label `lem:relax`):**
  `projectedCost_completeSquare` proves the exact completed square;
  `projectedCost_real_minimum` proves attainment and uniqueness;
  `projectedCost_real_endpoint` and `real_endpoint_gt_candidate`
  identify and compare the value at support size r−2.
* **Trace-zero inequality (label `lem:tracezero`):**
  `spectral_distances_trace_zero` proves d₁² ≥ 2d₂ for any two simple
  graphs of the same order. The limit version remains
  `MultipartiteRigidityLean.limit_two_distance_inequality`.
* **Quantitative expansion ingredients (label `thm:formula`):**
  `exp_rotation_cubic_remainder` and `sqrt_part_quartic_remainder`
  prove the scalar/Banach algebra Taylor remainder bounds used in §4.

## What is not yet covered
* Sharp rank-five constants C₅ and √5 − 1, the sharp rank-six constant C*,
  and the resulting rank-five restriction at the C* threshold (Problem 21).
  These are not consequences of the coarser certificate in the exact
  tripartite proof. The original exact rational Python checker is included
  as reference, and is not imported as a Lean axiom or counted as a Lean proof.
  `rank_gap_from_two_orders` is the formal lifting step for the missing
  finite inequalities. The scalar inequality `2/3 < C*` is already checked
  as `two_thirds_lt_sharpRankSixConstant`; it does not prove a gap for graphs.
* The full O(n^(−1/2)) rate for each ordered spectral cluster and for
  both distances: the limits, trace identity, and Taylor ingredients are
  checked, but the quantitative Weyl comparison from end to end is not.
* The auxiliary general observation that isomorphism of any pair of
  fixed templates is eventually constant. The actual finite-template
  distance comparison and minimizing-set conclusions are formalized.

## Reproduce
Requires Lean 4.19.0 (via `lean-toolchain`) and the pinned Mathlib v4.19.0
revision in `lake-manifest.json`. From the project root:

```sh
lake exe cache get
bash verify_lean.sh
```

For a workspace where Lake tries to rebuild cached dependency modules,
`bash verify_lean.sh --source` elaborates every project module directly with
Lean in dependency order using the same Lean and Mathlib, then runs both
axiom audits. This route needs Python 3. It does not substitute a prior
project's build log for verification.

The general multipartite theory and the new tail-selection proof use
only Lean's standard axioms. The exact tripartite theorem inherits
`Lean.ofReduceBool` from the original finite arithmetic certificates
checked with compiled evaluation. This dependency is reported separately
in the logs; it is not an extra axiom declared in this project.


## v0.3 verification record

All 120 source modules in the project import closure were compiled under
Lean 4.19.0. The logs record 172 multipartite and 42 unified axiom checks
(overlapping sets). The v0.3 trace-parity, even-lattice and separation
proofs use only standard axioms; the existing exact tripartite path uses
Lean.ofReduceBool. The exact Python verifiers and the supplementary
even-lattice checks also passed. See [verification logs](verification/).
