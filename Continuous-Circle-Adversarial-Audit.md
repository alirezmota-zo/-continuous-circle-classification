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

---

# Literature search for the continuous identity

21 December 2026

## Assessment

I found no exact statement of the universal single-evaluation theorem or the classification of its targets in the material reviewed. I cannot verify historical priority. The scalar evaluation at iπ is an immediate consequence of known formulas. Its concise geometric form and the mathematical uniqueness of the argument are distinct from a first-publication claim.

## Closest precedents

1. [Kabluchko, Temesvari and Thäle, Corollary 3.12](https://arxiv.org/pdf/1707.02253#page=12), published in [Mathematische Nachrichten](https://doi.org/10.1002/mana.201700255). Substitution of u = 1/2 + h/π and division by two give exactly the expected semiperimeter coefficient in equation (4). The m = 2 convention also follows directly by counting the chord twice.
2. [Siegrist, The Sine Distribution, Moments](https://www.randomservices.org/random/special/Sine.html). The moment generating function of the density (π/2) sin(πu) gives the same real transform after multiplication by 2z²/π. Its analytic extension and evaluation at the removable singularity are elementary. This limits the case for originality of equation (1) alone.
3. [Molchanov and Turin, Example 6.7](https://arxiv.org/pdf/2006.02186#page=23) connect expected hull support functions and maxima of projections. [Papadatos, Section 4](https://arxiv.org/pdf/1610.06835) treats expected ranges. These give context for the projection argument.
4. [Amir and Dym, Definition 3.1](https://arxiv.org/pdf/2405.16519#page=7) use cosine coefficients of projected quantiles. Their frequency 1/2 corresponds to cos(πu). This is a close predecessor of the transform in Section 6. The question here concerns the angular mean, its identification with the expected hull series and the fixed-target identity.
5. [Perlman and Wellner](https://doi.org/10.3390/sym3030574) give the unique circular copula with uniform projections. It is the zero-frequency limiting disk in this paper. The multiplier of a direct evaluation is singular there.
6. [OpenAI, Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md) gives the shared-index interpretation of the statistic. The proofs of the analytic formulas do not assume its comparison theorem.

## Search scope

The search used web indexing, arXiv full-text retrieval, journal records and direct inspection of formulas. Search families included expected perimeter of random cyclic polygons, Poisson sampling and generating functions, the sine distribution transform, expected convex hull and sliced Wasserstein distance, Fourier quantiles, spherical symmetry, circular copulas, radial projection laws and hyperbolic sine quantiles.

The decisive checks were mathematical equivalence under a change of variables, frequency and multiplier conventions, and whether the source covered every planar law or only one. A result can be implicit in earlier work even if none of its keywords match. Unindexed sources, equivalent forms under other names and unpublished work remain possible. No exhaustive MathSciNet or zbMATH search is claimed.

## Follow-up audit (version 2)

Additional focused web queries: `"sliced Wasserstein" "convex hull" "generating function" quantile`; `"sinh" "quantile" circular copula radial projection Wasserstein`; `site:zbmath.org "sliced Wasserstein" "convex hull"`. The results included unrelated sinh-arcsinh distribution modelling, but no exact universal classification. This is not an exhaustive database search.

Direct access attempts:

- [MathSciNet publications search](https://mathscinet.ams.org/mathscinet/publications-search): retrieval displayed a JavaScript requirement; no searchable records obtained.
- [zbMATH portal](https://zbmath.org/?q=ti%3A%22sliced%20Wasserstein%22) and [document REST endpoint](https://api.zbmath.org/v1/document/_search?search_string=ti%3A%22sliced%20Wasserstein%22): inaccessible to the retrieval interface.

These failures are not zero-result searches. Neither specialist database can be counted as exhaustively screened. The strongest candidate for originality remains Theorem 5.1 (the if-and-only-if classification, including the sharp frequency cutoff and explicit radial target family), rather than the older constituent integral formulas. Historical priority is not verified.

## Version 7 adversarial originality search

The following are important **exact antecedents**, independently checked against primary sources.

### Exponential spectral risk measure

[Dowd and Cotter, Exponential Spectral Risk Measures, manuscript dated 2007, arXiv 1103.5409](https://arxiv.org/pdf/1103.5409), equations (8)–(9), uses the quantile weighting z exp(zu)/(exp(z)−1) for z>0. With S_z denoting the resulting functional and Q̄ the angular mean quantile (antisymmetric), the paper's transform is exactly F_μ(z)=π(exp(z)−1) S_z(Q̄). Thus positive-real evaluations are established quantile functionals with an explicit geometric normalization. The complex evaluations and universal sliced-transport representer classification are separate claims.

### Bivariate Gauss hypergeometric family

[Nagar, Bedoya-Valencia and Gupta (2015), Bivariate Generalization of the Gauss Hypergeometric Distribution](https://www.m-hikari.com/ams/ams-2015/ams-49-52-2015/nagarAMS49-52-2015.pdf), DOI 10.12988/ams.2015.52111, equation (1), Theorems 2.1 and 4.1. Set ξ=z²L²/C=sinh²(z/2) (real for admissible z, with −1<ξ<∞ in the interior). For X,Y distributed according to the paper's disk density, transform U=X²/L², V=Y²/L². The four Jacobian branches give a joint density proportional to

    [u v (1−u−v)]^(−1/2) [1+ξ(u+v)]^(−1),

on the open simplex. This is precisely the BGH law with parameters (1/2,1/2,1/2,1,ξ,ξ). Theorem 2.1 gives the marginal, simplifying the hypergeometric factor by ₂F₁(1,1/2;1;w)=(1−w)^(−1/2), hence signed square-root marginal ∝(1+ξx²/L²)^(-1/2). Theorem 4.1 identifies the sum U+V as a univariate Gauss hypergeometric law. The zero limit gives the untilted Dirichlet case, while the circular endpoint is a boundary case ξ=−1. This rules out claiming that the interior target family or marginal density itself is novel.

### Other close work

[Majumdar, Comtet and Randon-Furling, Random convex hulls and extreme value statistics (2009 preprint)](https://arxiv.org/pdf/0912.0631), equations (40), (42), (51): exact expected perimeter via directional maxima, including independent and correlated random points. [Amir and Dym (2025)](https://proceedings.iclr.cc/paper_files/paper/2025/hash/3dbb8b6b5576b85afb3037e9630812dc-Abstract-Conference.html): cosine transform representation of directional quantiles and sliced Wasserstein embeddings. [Molchanov and Turin (2021)](https://arxiv.org/pdf/2006.02186): expected convex hulls, spectral/sublinear expectation generated bodies and quantile representations. Earlier [Multivariate risks and depth-trimmed regions](https://arxiv.org/abs/math/0606520), Example 8.3, relates expected-hull regions to spectral expected minimum. These do not state the universal fixed-target iff identified here.

### Search families

Generic keywords were used, without transmitting the private manuscript. Multiple web searches, arXiv full-text searches and primary-source follow-up examined:
- sliced Wasserstein + convex hull + expected perimeter/range + generating functions;
- expected mean width, Cauchy support formula, order-statistic expectations, exponential generating functions, cyclic polygons;
- exponential spectral risk, quantile transforms, multivariate risks and depth, expected-hull sublinear expectations;
- radial projections, inverse Abel transform, bounded hyperbolic sine quantiles, circular copulas, Gauss hypergeometric distributions;
- Fourier sliced Wasserstein, angular cosine quantiles, radial transport and quantile barycenters;
- negative and endpoint frequencies, universal fixed-target identity and equivalent real/complex normalizations.

No exact earlier universal classification was located. Access to direct MathSciNet, zbMATH portal and REST, Google Scholar, Crossref REST, OpenAlex and Semantic Scholar APIs was unsuccessful in the available retrieval interface; indexed and arXiv searches were not a substitute for fully querying those indexes. This is an extensive targeted search, not exhaustive proof of uniqueness or historical priority. Unindexed and unpublished predecessors and different mathematical formulations remain possible.

**Revised originality assessment:** The cyclic scalar identity is a direct consequence of classical coefficients; the real transform and interior distributions have exact antecedents. The strongest candidate is the universal transport representability if-and-only-if theorem connecting these ingredients, including the sharp |Im z|≤π cutoff, necessity of rotational symmetry and sufficiency for every source. No numerical probability of originality is justified by a literature search.
