import SmoothFinal
import FullClassification
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace SmoothPaper
open CanonicalQuantile AngularMoments AffineSource SmoothReduction SmoothFinal UniversalCore FullClassification
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem circle_moment_one : moment (CircleEndpoint.circleLaw 1) = 1 := by
  letI := CircleEndpoint.circle_probability 1
  unfold UniversalCore.moment
  change (∫ p, PlanarTarget.sqNorm p ∂CircleEndpoint.circleLaw 1) = 1
  rw [integral_congr_ae (CircleEndpoint.circle_norm 1)]
  simp

theorem multiplier_half_turn :
    QuantileBridge.multiplier ((Real.pi:ℂ)*Complex.I) 1 = 2*Complex.I/(Real.pi:ℂ)^2 := by
  unfold QuantileBridge.multiplier
  rw [show (Real.pi:ℂ)*Complex.I/2=(Real.pi:ℂ)/2*Complex.I by ring,
    Complex.exp_pi_div_two_mul_I,Complex.sinh_mul_I]
  have hs : Complex.sin ((Real.pi:ℂ)/2)=1 := Complex.sin_pi_div_two
  rw [hs]
  simp only [Complex.ofReal_one,one_mul,mul_one]
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (Real.pi:ℂ)*(↑Real.pi*Complex.I)*Complex.I*Complex.I =
      -(Real.pi:ℂ)^2*Complex.I by
      calc _ = (Real.pi:ℂ)^2*Complex.I^2*Complex.I := by ring
           _ = _ := by rw [Complex.I_sq]; ring]
  field_simp [hπ]
  rw [Complex.I_sq]

theorem exact_transport (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : Integrable sqNorm μ) :
    (↑((moment μ+1)/2-slicedW2sq μ (CircleEndpoint.circleLaw 1)):ℂ) =
       (2*Complex.I/(Real.pi:ℂ)^2)*HullSeries.F μ ((Real.pi:ℂ)*Complex.I) := by
  simpa only [circle_moment_one,multiplier_half_turn] using FullClassification.theorem_3_2 μ hμ

theorem smooth_paper_iff (z b : ℂ) :
    (∀ μ : Measure Plane, ∀ [IsProbabilityMeasure μ], SmoothTest μ →
      b*HullSeries.F μ z=(↑((moment μ+1)/2-slicedW2sq μ (CircleEndpoint.circleLaw 1)):ℂ)) ↔
    (z=(Real.pi:ℂ)*Complex.I ∧ b=2*Complex.I/(Real.pi:ℂ)^2) ∨
      (z=-((Real.pi:ℂ)*Complex.I) ∧ b=-(2*Complex.I/(Real.pi:ℂ)^2)) := by
  rw [← smooth_test_iff z b]
  constructor <;> intro H μ _ hμ
  · have h := H μ hμ
    rw [exact_transport μ hμ.1,HullSeries.F_eq μ hμ.1,HullSeries.F_eq μ hμ.1] at h
    exact h
  · have h := H μ hμ
    rw [exact_transport μ hμ.1,HullSeries.F_eq μ hμ.1,HullSeries.F_eq μ hμ.1]
    exact h

theorem all_source_paper_iff (z b : ℂ) :
    (∀ μ : Measure Plane, ∀ [IsProbabilityMeasure μ], Integrable sqNorm μ →
      b*HullSeries.F μ z=(↑((moment μ+1)/2-slicedW2sq μ (CircleEndpoint.circleLaw 1)):ℂ)) ↔
    (z=(Real.pi:ℂ)*Complex.I ∧ b=2*Complex.I/(Real.pi:ℂ)^2) ∨
      (z=-((Real.pi:ℂ)*Complex.I) ∧ b=-(2*Complex.I/(Real.pi:ℂ)^2)) := by
  constructor
  · intro H
    apply (smooth_paper_iff z b).mp
    exact fun μ _ hμ => H μ hμ.1
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · intro μ _ hμ
      exact (exact_transport μ hμ).symm
    · intro μ _ hμ
      rw [exact_transport μ hμ,HullSeries.F_eq μ hμ,HullSeries.F_eq μ hμ]
      change -(2*Complex.I/(Real.pi:ℂ)^2)*eval μ (-((Real.pi:ℂ)*Complex.I)) =
        (2*Complex.I/(Real.pi:ℂ)^2)*eval μ ((Real.pi:ℂ)*Complex.I)
      have he : eval μ (-((Real.pi:ℂ)*Complex.I)) = -eval μ ((Real.pi:ℂ)*Complex.I) := by
        unfold AffineSource.eval
        have h (u : ℝ) :
          Complex.exp (-(↑Real.pi * Complex.I) * (u:ℂ)) -
            Complex.exp (-(↑Real.pi * Complex.I) * (1-(u:ℂ))) =
          Complex.exp ((↑Real.pi * Complex.I) * (u:ℂ)) -
            Complex.exp ((↑Real.pi * Complex.I) * (1-(u:ℂ))) := by
          let a : ℂ := (Real.pi:ℂ)*Complex.I
          change Complex.exp (-a*(u:ℂ))-Complex.exp (-a*(1-(u:ℂ))) =
            Complex.exp (a*(u:ℂ))-Complex.exp (a*(1-(u:ℂ)))
          have ha : Complex.exp a = -1 := Complex.exp_pi_mul_I
          rw [show -a*(u:ℂ)=a*(1-(u:ℂ))-a by ring,
            show -a*(1-(u:ℂ))=a*(u:ℂ)-a by ring,Complex.exp_sub,Complex.exp_sub,ha]
          ring
        simp_rw [h]
        ring
      rw [he]
      ring

#print axioms circle_moment_one
#print axioms multiplier_half_turn
#print axioms smooth_paper_iff
#print axioms all_source_paper_iff
end SmoothPaper
