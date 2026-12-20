# Adversarial review — 21 December 2026

## Reproduction and verification

- The v6 ZIP was extracted into an empty project directory and every SHA256 entry was validated (Verification/FRESH-CHECKSUMS.txt).
- The exact pinned compiler reported Lake 5.0.0-src+7e01a1b, Lean 4.28.0.
- A fresh network dependency resolution was attempted: `lake update` failed with Git exit code 128. An independent `git ls-remote` showed that github.com could not be resolved. This is not a successful network download.
- A second method populated only the dependency directory from existing local checkouts. Every dependency's Git HEAD matched the manifest, including Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365. Local dependency caches were copied, but **no project compiled artifact** was reused. The original project pinned source was unchanged.
- With LEAN_PATH unset, `lake build` compiled the source-only v6 project and finished successfully (3356 jobs). `lake env lean CheckAll.lean` separately succeeded.
- After adding supplemental checks, `lake build` succeeded again (3362 jobs). The supplied project now defaults to AllDeclarationsAudit. It enumerates all project constants in the kernel environment, rejects any project axiom, traverses all transitive axiom dependencies and rejects any outside the standard three. Observed 1209 constants, including 1079 theorem constants and 130 definitions, across 57 imported project modules (including the non-declaring CheckAll). Union: propext, Quot.sound, Classical.choice.
- The lockfile is included in v7, recording all nine dependency commits. The full build logs and original v6 checksum log are retained.

## Statement-level adversarial review

| Area | Result | Evidence |
|---|---|---|
| Geometry | No mismatch identified. Ordinary semiperimeter is defined with actual segment/ordered edge lengths and actual frontier before asserting equality to the intrinsic integral. | BoundarySeries.IsOrdinarySemiperimeter; BoundaryFrontier.ordinary_semiperimeter_frontier; FiniteHull.noncollinear_hull_cycle |
| iid sample series | Actual product law, no generic-position assumption; first moment sufficient and finite second moment implies it. | HullSeries.samples; BoundarySeries.hull_hasSum; HullSeries.len_integrable |
| Whole-plane optimal transport | The sliced cost integrates real values of the infimum over all one-dimensional couplings, not a hypothesized quantile identity. Common-uniform coupling is proved optimal. | QuantileOptimal.W2sq, W2sq_eq_sync; FullClassification.sliced_eq_cost |
| Universal theorem 5.1 | Both directions with arbitrary planar probability source, arbitrary nontrivial target with finite second moment, fixed complex z,b. The necessity proof derives rotation invariance and the monotone analytic target profile. Nontriviality and scale positivity are explicit. | BoundarySeries.theorem_5_1; UniversalEquivalence.universal_equivalence |
| Target realizability | Both real signs, both imaginary signs, both endpoints; actual probability witnesses, unique law and parameters; explicit density theorem uses positive sign representatives, negative signs are obtained from verified profile symmetry and evenness of the density parameters. | UniversalExistence, UniversalTargets, ExplicitTargets, ProfileUniqueness, CircleEndpoint |
| Smooth tests | Exactly finite-second-moment, centered, unit-moment, everywhere positive infinitely smooth planar density. No weakening of theorem. | SmoothReduction.SmoothTest; BoundarySeries.smooth_paper_iff |
| Energy | Previous direct PaperResults.paper_squares wrapper unnecessarily required unit moment. Its proof never used this assumption. New unrestricted wrapper proves the exact manuscript statement. Actual W2 pairwise dispersion and ordinary EGF harmonic evaluations are now direct equalities. | AdversarialChecks.squares_all_sources, pairD_eq_W2sq, angularD_eq_W2sq, oddH_boundary_eval |
| Entirety | Previously followed from the checked everywhere-convergent power series; now explicitly differentiable on the entire complex plane for every finite-first-moment probability law. | AdversarialChecks.entire_boundary |
| Circle coefficients | Now directly stated for the ordinary boundary series. | AdversarialChecks.ordinary_circle_coefficient |

The audit found no substantive mathematical defect or counterexample. It is not a claim that every conceivable equivalent formulation has been checked, or that all independent mathematics in the literature has been formally reproduced. The dedicated negative-sign density corollary is a consequence of separately checked sign and parameter identities, not a separate declaration in this archive. Formal verification certifies the formal statements relative to the kernel's axioms; the manuscript correspondence was reviewed separately.

## Originality

See Prior-Art.md and paper Section 8. This audit identified exact older mathematical forms for the real transform and the interior target distribution, not merely superficially similar results. The proposed contribution has been narrowed accordingly. The universal classification and sharp frequency restriction were not found in the retrieved literature; this is not a proof of priority.
