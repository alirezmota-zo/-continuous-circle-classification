import SmoothClassification
import Optimal
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace SmoothFinal
open CanonicalQuantile AngularMoments AffineSource SmoothCoupling SmoothReduction SmoothClassification
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem quantile_optimality : QuantileOptimality := by
  intro μ ν _ _ γ hμ hν
  rw [← QuantileOptimal.quantile_cost,QuantileOptimal.W2sq_eq_sync]
  exact QuantileOptimal.sync_minimizes μ ν γ ⟨hμ,hν⟩

theorem smooth_only_uniqueness (z b : ℂ)
    (H : ∀ μ : Measure Plane, ∀ [IsProbabilityMeasure μ], SmoothTest μ →
      b*eval μ z=(2*Complex.I/(Real.pi:ℂ)^2)*eval μ ((Real.pi:ℂ)*Complex.I)) :
    (z=(Real.pi:ℂ)*Complex.I ∧ b=2*Complex.I/(Real.pi:ℂ)^2) ∨
      (z=-((Real.pi:ℂ)*Complex.I) ∧ b=-(2*Complex.I/(Real.pi:ℂ)^2)) :=
  smooth_unique quantile_optimality z b H

theorem smooth_test_iff (z b : ℂ) :
    (∀ μ : Measure Plane, ∀ [IsProbabilityMeasure μ], SmoothTest μ →
      b*eval μ z=(2*Complex.I/(Real.pi:ℂ)^2)*eval μ ((Real.pi:ℂ)*Complex.I)) ↔
    (z=(Real.pi:ℂ)*Complex.I ∧ b=2*Complex.I/(Real.pi:ℂ)^2) ∨
      (z=-((Real.pi:ℂ)*Complex.I) ∧ b=-(2*Complex.I/(Real.pi:ℂ)^2)) := by
  constructor
  · exact smooth_only_uniqueness z b
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · intros; rfl
    · intro μ _ _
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

#print axioms quantile_optimality
#print axioms smooth_only_uniqueness
#print axioms smooth_test_iff
end SmoothFinal
