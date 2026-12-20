import HullSeries
import Optimal
import CircleTransport
import ProfileUniqueness
open MeasureTheory Set
open AngularMoments CanonicalQuantile UniversalCore UniversalEquivalence QuantileBridge
noncomputable section
namespace FullClassification
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 1000000

def slicedW2sq (μ ν : Measure Plane) : ℝ :=
  ∫ θ, (QuantileOptimal.W2sq (projected μ θ) (projected ν θ)).toReal ∂angleLaw

theorem sliced_eq_cost (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable sqNorm μ) (hν : Integrable sqNorm ν) :
    slicedW2sq μ ν = cost μ ν := by
  letI := uniform_prob
  unfold slicedW2sq cost
  apply integral_congr_ae
  exact ae_of_all _ fun θ => by
    letI := projected_prob μ θ
    letI := projected_prob ν θ
    dsimp only
    rw [QuantileOptimal.quantile_cost]
    have hi : Integrable (fun u => (Q μ θ u-Q ν θ u)^2) uniform :=
      (memLp_two_iff_integrable_sq (((Q_joint μ).comp (measurable_const.prodMk measurable_id)).sub ((Q_joint ν).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable).mp
        (((memLp_two_iff_integrable_sq ((Q_joint μ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr (Q_second_integrable μ hμ θ)).sub
          ((memLp_two_iff_integrable_sq ((Q_joint ν).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr (Q_second_integrable ν hν θ)))
    change (∫⁻ u, ENNReal.ofReal ((Q μ θ u-Q ν θ u)^2) ∂uniform).toReal = _
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => sq_nonneg _) hi.aestronglyMeasurable).symm

theorem theorem_5_1 (ν : Measure Plane) [IsProbabilityMeasure ν] (hν : Integrable sqNorm ν)
    (hne : ν ≠ Measure.dirac (0,0)) (z b : ℂ) :
    (∀ μ : Measure Plane, ∀ [IsProbabilityMeasure μ], Integrable sqNorm μ →
      (↑((moment μ+moment ν)/2-slicedW2sq μ ν) : ℂ)=b*HullSeries.F μ z) ↔
    (radial ν ∧ UniversalScalar.admissible z ∧ ∃ L : ℝ, 0<L ∧ b=multiplier z L ∧
      ∀ u ∈ Ioo (0:ℝ) 1, (q ν u:ℂ)=normalizedProfile z L u) := by
  rw [← universal_equivalence ν hν hne z b]
  constructor <;> intro H μ _ hμ
  · rw [← sliced_eq_cost μ ν hμ hν,← HullSeries.F_eq μ hμ z]
    exact H μ hμ
  · rw [sliced_eq_cost μ ν hμ hν,HullSeries.F_eq μ hμ z]
    exact H μ hμ

theorem theorem_3_2 (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : Integrable sqNorm μ) :
    (↑((moment μ+moment (CircleEndpoint.circleLaw 1))/2-slicedW2sq μ (CircleEndpoint.circleLaw 1)):ℂ) =
      multiplier ((Real.pi:ℂ)*Complex.I) 1 * HullSeries.F μ ((Real.pi:ℂ)*Complex.I) := by
  letI := CircleEndpoint.circle_probability 1
  rw [sliced_eq_cost μ _ hμ (CircleEndpoint.circle_moment 1),HullSeries.F_eq μ hμ]
  exact CircleTransport.circle_transport μ hμ
#print axioms sliced_eq_cost
#print axioms theorem_5_1
#print axioms theorem_3_2
end FullClassification
