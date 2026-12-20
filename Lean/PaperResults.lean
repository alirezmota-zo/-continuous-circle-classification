import FullClassification
import CircleCoefficient
import AngularParseval
open MeasureTheory Set
open AngularMoments CanonicalQuantile UniversalCore UniversalEquivalence
noncomputable section
namespace PaperResults
set_option maxHeartbeats 1000000
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
abbrev σ := CircleEndpoint.circleLaw 1

theorem circle_eval (μ : Measure Plane) :
    (oddH μ 0:ℂ) = (2*Complex.I/(Real.pi:ℂ)^2) * Evaluation μ ((Real.pi:ℂ)*Complex.I) := by
  simpa using oddH_eval μ 0

theorem exact_deficit (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : Integrable sqNorm μ) :
    (FullClassification.slicedW2sq μ σ:ℂ) + (2*Complex.I/(Real.pi:ℂ)^2)*HullSeries.F μ ((Real.pi:ℂ)*Complex.I)
      = ((moment μ+1)/2:ℝ) := by
  letI := CircleEndpoint.circle_probability 1
  rw [FullClassification.sliced_eq_cost μ σ hμ (CircleEndpoint.circle_moment 1),HullSeries.F_eq μ hμ,← circle_eval]
  have hc := cross_deficit μ σ hμ (CircleEndpoint.circle_moment 1)
  rw [circle_moment_value,one_pow,circle_cross_H1 μ hμ] at hc
  exact_mod_cast (by linarith : cost μ σ+oddH μ 0 = (moment μ+1)/2)

theorem circle_expected_coeff (n : ℕ) : HullSeries.expected σ (n+1) = CircleEGF.meanPrice n := by
  letI := CircleEndpoint.circle_probability 1
  letI := angle_probability
  have h : UniversalCore.meanQ σ =ᵐ[uniform] fun u => -Real.cos (Real.pi*u) := by
    filter_upwards [circle_quantile_ae 1 (by norm_num)] with u hu
    unfold UniversalCore.meanQ
    simp_rw [radial_Q _ (circle_radial 1),q,hu,integral_const]
    simp
  rw [HullSeries.expected_profile σ (CircleEndpoint.circle_moment 1)]
  have hf : (fun u => ((((n+1:ℕ):ℝ)+1)*u^(n+1)-(((n+1:ℕ):ℝ)+1)*(1-u)^(n+1)) * UniversalCore.meanQ σ u) =ᵐ[uniform]
    fun u => (n+2:ℝ)*(-Real.cos (Real.pi*u)*(u^(n+1)-(1-u)^(n+1))) := by
      filter_upwards [h] with u hu
      simp only [hu,Nat.cast_add,Nat.cast_one]
      ring
  rw [integral_congr_ae hf,integral_const_mul,integral_uniform_interval]
  unfold CircleEGF.meanPrice
  calc
    _ = Real.pi/2*(n+2:ℝ)*(∫ u in (0:ℝ)..1, -Real.cos (Real.pi*u)*(u^(n+1)-(1-u)^(n+1))) := by ring
    _ = _ := CircleCoefficient.coefficient_from_quantile n

theorem circle_identity_actual :
    HasSum (fun n : ℕ => 2*Complex.I*((HullSeries.expected σ (n+1):ℂ)*((Real.pi:ℂ)*Complex.I)^(n+2)/((n+2).factorial:ℂ))) ((Real.pi:ℂ)^2) := by
  simp_rw [circle_expected_coeff]
  exact CircleEGF.circle_identity

theorem circle_transform (z : ℂ) : HullSeries.F σ z = CircleEGF.circleF z := by
  unfold HullSeries.F
  have h := CircleEGF.circle_series z
  have h' : HasSum (fun n : ℕ => (HullSeries.expected σ (n+1):ℂ)*z^(n+2)/((n+2).factorial:ℂ)) (CircleEGF.circleF z) := by
    apply h.congr_fun
    intro n
    rw [circle_expected_coeff,CircleEGF.price_eq]
    unfold CircleEGF.price
    rw [Nat.factorial_succ (n+1),Nat.factorial_succ n]
    push_cast
    have h1 : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h2 : (n:ℂ)+1+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
    have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp [h1,h2,hn]
    ring
  exact h'.tsum_eq

theorem circle_entire (z : ℂ) : (z^2+(Real.pi:ℂ)^2)*HullSeries.F σ z =
    (Real.pi:ℂ)*z^2*(Complex.exp z+1) := by rw [circle_transform]; exact CircleEGF.entire_circle z

theorem paper_squares (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : Integrable sqNorm μ) (hM : moment μ=1) :
    2*FullClassification.slicedW2sq μ σ =
      angularD μ + (1-oddH μ 0)^2 + ∑' j : ℕ, oddH μ (j+1)^2 := by
  letI := CircleEndpoint.circle_probability 1
  rw [FullClassification.sliced_eq_cost μ σ hμ (CircleEndpoint.circle_moment 1)]
  exact circle_squares μ hμ

#print axioms exact_deficit
#print axioms circle_expected_coeff
#print axioms circle_identity_actual
#print axioms paper_squares
#print axioms circle_transform
#print axioms circle_entire
end PaperResults
