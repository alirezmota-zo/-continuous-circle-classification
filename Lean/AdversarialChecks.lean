import BoundarySeries
import AngularParseval
import Mathlib.Analysis.Complex.LocallyUniformLimit
open MeasureTheory Set
open AngularMoments CanonicalQuantile UniversalCore FullClassification
noncomputable section
namespace AdversarialChecks

/-- Actual pairwise projected transport cost as in paper Section 6. -/
theorem pairD_eq_W2sq (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hμ : Integrable sqNorm μ) (θ φ : Angle) :
    pairD μ (θ,φ) = (QuantileOptimal.W2sq (projected μ θ) (projected μ φ)).toReal := by
  letI := projected_prob μ θ
  letI := projected_prob μ φ
  rw [QuantileOptimal.quantile_cost]
  change _ = (∫⁻ u, ENNReal.ofReal ((Q μ θ u-Q μ φ u)^2) ∂uniform).toReal
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => sq_nonneg _)
    (pairD_integrand μ hμ θ φ).aestronglyMeasurable

theorem angularD_eq_W2sq (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hμ : Integrable sqNorm μ) :
    angularD μ = ∫ θ, ∫ φ, (QuantileOptimal.W2sq (projected μ θ) (projected μ φ)).toReal ∂angleLaw ∂angleLaw := by
  unfold angularD
  apply integral_congr_ae
  exact ae_of_all _ fun θ => by
    apply integral_congr_ae
    exact ae_of_all _ fun φ => pairD_eq_W2sq μ hμ θ φ

/-- The squares formula without any normalisation of the source. -/
theorem squares_all_sources (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hμ : Integrable sqNorm μ) :
    2*slicedW2sq μ PaperResults.σ =
      angularD μ+(1-oddH μ 0)^2+∑' j : ℕ, oddH μ (j+1)^2 := by
  letI := CircleEndpoint.circle_probability 1
  rw [sliced_eq_cost μ PaperResults.σ hμ (CircleEndpoint.circle_moment 1)]
  exact circle_squares μ hμ

theorem oddH_boundary_eval (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hμ : Integrable sqNorm μ) (j : ℕ) :
    (oddH μ j : ℂ) = (2*Complex.I/((2*(j:ℤ)+1:ℤ):ℂ)/((Real.pi:ℂ)^2)) *
      BoundarySeries.F μ (((2*(j:ℤ)+1:ℤ):ℂ)*(Real.pi:ℂ)*Complex.I) := by
  have hi : Integrable HullGeometry.euclidLen μ := HullSeries.len_integrable μ hμ
  rw [BoundarySeries.F_eq_evaluation μ hi]
  exact oddH_eval μ j

theorem ordinary_circle_coefficient (n : ℕ) :
    BoundarySeries.expected PaperResults.σ (n+1) = CircleEGF.meanPrice n := by
  rw [BoundarySeries.expected_eq]
  exact PaperResults.circle_expected_coeff n

theorem expected_nonneg (μ : Measure Plane) (m : ℕ) :
    0 ≤ BoundarySeries.expected μ m := by
  rw [BoundarySeries.expected_eq]
  exact integral_nonneg (HullGeometry.intrinsicSemiperimeter_nonneg m)

/-- Entirety of the actual geometric EGF under just a finite first moment. -/
theorem entire_boundary (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hμ : Integrable HullGeometry.euclidLen μ) :
    Differentiable ℂ (BoundarySeries.F μ) := by
  intro z
  let R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let u : ℕ → ℝ := fun n => BoundarySeries.expected μ (n+1)*R^(n+2)/((n+2).factorial:ℝ)
  have hsum := (BoundarySeries.hull_hasSum μ hμ (R:ℂ)).summable
  have hu : Summable u := by
    have hr := Complex.reCLM.summable hsum
    convert hr using 1
    funext n
    simp [u, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  let G : ℕ → ℂ → ℂ := fun n w => (BoundarySeries.expected μ (n+1):ℂ)*w^(n+2)/((n+2).factorial:ℂ)
  have hd : DifferentiableOn ℂ (fun w => ∑' n, G n w) (Metric.ball 0 R) := by
    apply Complex.differentiableOn_tsum_of_summable_norm hu
    · intro n
      dsimp [G]
      fun_prop
    · exact Metric.isOpen_ball
    · intro n w hw
      have hw' : ‖w‖ ≤ R := by simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hw).le
      have hn := expected_nonneg μ (n+1)
      simp only [G,u,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hn,Complex.norm_natCast]
      gcongr
  have hz : z ∈ Metric.ball (0:ℂ) R := by
    rw [Metric.mem_ball,dist_zero_right]
    dsimp [R]
    linarith
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds hz)

#print axioms entire_boundary
#print axioms pairD_eq_W2sq
#print axioms angularD_eq_W2sq
#print axioms squares_all_sources
#print axioms oddH_boundary_eval
#print axioms ordinary_circle_coefficient
end AdversarialChecks
