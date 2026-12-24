# Verification scope — dimensional revision (25 December 2026)

This is an unrefereed preprint. Historical priority is unverified. The
latest exact PDF and reproducibility archive include the original v7
proof sources and logs unchanged (58 original Lean files). The historic
v6/v7 clean Lake build and all-declarations audit are retained, not
represented as fresh recompilation of every original module.

Five new strict/native Lean modules: DimensionTail, SphereKernelTail,
RadialTailMixture, RadialInverse3, RadialRealNormalization. They check
actual Lebesgue pushforward quantile tails and Lipschitz endpoint bound,
semicircle-coordinate density and scaled radius-product upper bound,
the concrete unit-supported radial contradiction, differentiable
inverse radial mass/projection, explicit profile derivative and
actual positive real-argument radial normalization. The checked
semicircle tail has distance t² and upper mass 2At³ (equivalent to
distance-to-the-power 3/2). The isolated fresh source-only closure
rechecked all five plus four unchanged original dependencies
(CanonicalQuantile, Targets, AngularMoments, Existence): 9/9
strict/native checks passed. The original unnecessarySeqFocus cosmetic
linter was disabled only for the four original dependency sources.
The printed principal declarations use only propext, Classical.choice
and Quot.sound. No new toolchain or dependencies were installed.

The higher-dimensional spherical coordinate and mixture identification,
functional-analytic compact-open obstruction, general quantile
extraction and singular-center inverse-law arguments, and Section 7.1
all-dimensional Parseval assembly are written proofs/classical cited
inputs, not an assertion of end-to-end Lean verification.

Review archive replay instructions: REVISION-README.md and
AdditiveLean/replay.py. Original v7 files and manifest remain available.
SHA256SUMS records the current repository files, excluding itself.
