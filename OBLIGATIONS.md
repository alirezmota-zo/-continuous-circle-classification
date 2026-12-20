# Formal verification register — 21 December 2026

All entries marked checked are actual local Lean 4.28.0 kernel results.
The ordinary boundary semiperimeter is proved equal to the intrinsic-volume quantity π/2 times mean projected width of every nonempty finite convex hull. BoundarySeries.lean uses the ordinary geometric definition, including the actual frontier in the polygon case.

| Paper claim | Status | Key declaration |
|---|---|---|
| Theorem 2.1 coefficient, entire transform, circle identity | Checked, ordinary boundary semiperimeter | BoundarySeries.circle_identity_actual, circle_entire; PaperResults.circle_expected_coeff, circle_transform, circle_entire, circle_identity_actual |
| Lemma 3.1 actual iid sample generating series, finite first moment | Checked, ordinary boundary semiperimeter | BoundarySeries.hull_hasSum, F_eq_evaluation; HullSeriesFirst.hull_hasSum, F_eq; HullSeries.sample_projection |
| Finite convex hull projection interval and width | Checked | HullGeometry.projected_convex_hull, projectedWidth_measurable, projectedWidth_bound |
| Segment/point and exact cyclic Euclidean edge length formula | Checked | HullGeometry.semiperimeter_segment, semiperimeter_point; StrictCauchy.exact_semiperimeter_of_strict_convex_cycle; BoundaryFrontier.ordinary_semiperimeter_frontier; BoundarySeries.ordinary_exists_unique |
| Every arbitrary finite noncollinear hull admits a strictly convex supporting cycle | **Checked** | FiniteHull.noncollinear_hull_cycle; BoundaryFrontier.noncollinear_frontier; ExtremeFinite.minimal_generators_unique; CycleEdges.supporting_edges_intersection |
| Minimum quadratic coupling over all couplings | Checked | QuantileOptimal.sync_minimizes, W2sq_eq_sync, quantile_cost |
| Sliced Wasserstein infimum and quantile integral | Checked | FullClassification.sliced_eq_cost |
| Theorem 3.2 exact transport deficit | Checked, ordinary boundary semiperimeter | BoundarySeries.exact_deficit; PaperResults.exact_deficit, FullClassification.theorem_3_2 |
| Theorem 4.1 all-source and smooth-source universal iff | Checked, ordinary boundary semiperimeter | BoundarySeries.all_source_paper_iff, smooth_paper_iff; SmoothPaper.all_source_paper_iff, smooth_paper_iff |
| Theorem 5.1 universal iff for every nontrivial planar target and all planar sources | **Checked, ordinary boundary semiperimeter** | BoundarySeries.theorem_5_1; FullClassification.theorem_5_1 |
| Target exists uniquely for all admissible z,L | Checked | UniversalExistence.exists_unique_radial_profile; BoundarySeries.universal_target_exists_unique; UniversalTargets.universal_target_exists_unique |
| Explicit disk density, singular integrals, probability, projections and finite second moment | Checked | PlanarTarget.disk_fst_map, disk_probability, profile_map_density; ExplicitTargets.real_target_density, imaginary_target_density |
| Both signed circle endpoints | Checked | CircleEndpoint.endpoint_exists_unique, endpoint_negative_exists_unique; CircleTransport.circle_profile |
| Target fixes L and z² | Checked | ProfileUniqueness.target_parameters |
| Limiting disk and pointwise convergence of quantile and density | Checked | LimitDisk.marginal_quantile; LimitConvergence.real_profile_limit, imag_profile_limit, real_density_limit, imag_density_limit |
| Theorem 6.1 full energy and angular dispersion decomposition | Checked | AngularMoments.angular_odd_parseval, angularD_zero_iff_radial, oddH_eval; PaperResults.paper_squares; AdversarialChecks.squares_all_sources, angularD_eq_W2sq, oddH_boundary_eval |
| Circle/disk examples and exact odd fourth-power sum | Checked | AngularMoments.scaled_circle_cost, circle_H1, circle_higher_H; DiskParseval.disk_H, disk_Evaluation, disk_second, odd_zeta_four |

All identified mathematical obligations in this register are checked. In particular the final geometric representation is proved rather than assumed. No historical priority claim is made. A fresh network dependency resolution failed because github.com could not be resolved; a source-only Lake build with pinned cached dependencies succeeded.

Version 7 direct additions: AdversarialChecks.entire_boundary proves entire complex differentiability of the actual series under a finite first moment; ordinary_circle_coefficient applies the coefficient formula to the actual boundary semiperimeter. AllDeclarationsAudit checks every project constant. Fresh source-only Lake build with pinned cached dependencies succeeded; network dependency clone failed DNS.
