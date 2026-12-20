import UniversalExistence
import Circle
open MeasureTheory Set
open AngularMoments CanonicalQuantile UniversalCore UniversalEquivalence UniversalExistence QuantileBridge TargetExistence
noncomputable section
namespace CircleTransport
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 1000000

theorem circle_profile (L : ℝ) (hL : 0<L) :
    letI := CircleEndpoint.circle_probability L
    ∀ u ∈ Ioo (0:ℝ) 1, (q (CircleEndpoint.circleLaw L) u:ℂ) =
      normalizedProfile ((Real.pi:ℂ)*Complex.I) L u := by
  letI := CircleEndpoint.circle_probability L
  apply (profile_iff _ _ _ (qI L Real.pi) (CircleEndpoint.endpoint_cont L)
    ((CircleEndpoint.endpoint_strict L hL).monotoneOn.mono Ioo_subset_Icc_self)
    (fun u => profile_imaginary L Real.pi u (by rw [Real.sin_pi_div_two]; norm_num))).mpr
  exact CircleEndpoint.circle_endpoint_map L hL

theorem circle_transport (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : Integrable sqNorm μ) :
    (↑((moment μ+moment (CircleEndpoint.circleLaw 1))/2-cost μ (CircleEndpoint.circleLaw 1)):ℂ) =
      multiplier ((Real.pi:ℂ)*Complex.I) 1 * Evaluation μ ((Real.pi:ℂ)*Complex.I) := by
  letI := CircleEndpoint.circle_probability 1
  apply sufficiency _ (CircleEndpoint.circle_moment 1)
    ((radial_iff _).mpr (CircleEndpoint.circle_rotation 1)) _ _
  · right
    simp [abs_of_pos Real.pi_pos,Real.pi_pos]
  · rfl
  · exact circle_profile 1 (by norm_num)
  · exact hμ

#print axioms circle_profile
#print axioms circle_transport
end CircleTransport
