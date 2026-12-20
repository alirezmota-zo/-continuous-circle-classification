import SmoothReduction
import Circle
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace SmoothClassification
open CanonicalQuantile AngularMoments TwoPoint AffineSource SmoothCoupling SmoothReduction
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem full_kernel (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (z : ℂ) :
    eval (source p) z = 1+Complex.exp z-Complex.exp (z*(p:ℂ))-Complex.exp (z*(1-(p:ℂ))) := by
  by_cases hz : z=0
  · simp [hz,AffineSource.eval]
  · have h := evaluation_kernel p hp z hz
    change eval (source p) z = _ at h
    linear_combination h

theorem smooth_unique (Hopt : QuantileOptimality) (z b : ℂ)
    (H : ∀ μ : Measure Plane, ∀ [IsProbabilityMeasure μ], SmoothTest μ →
      b*eval μ z=(2*Complex.I/(Real.pi:ℂ)^2)*eval μ ((Real.pi:ℂ)*Complex.I)) :
    (z=(Real.pi:ℂ)*Complex.I ∧ b=2*Complex.I/(Real.pi:ℂ)^2) ∨
      (z=-((Real.pi:ℂ)*Complex.I) ∧ b=-(2*Complex.I/(Real.pi:ℂ)^2)) := by
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : Set.EqOn (CircleEGF.kernel ((Real.pi:ℂ)^2*b/4) z) CircleEGF.wave (Ioo 0 1) := by
    intro p hp
    have h := twoPoint_equality Hopt b z _ _ H p hp
    rw [← CircleEGF.wave_kernel p]
    unfold CircleEGF.kernel
    rw [← full_kernel p hp z,← full_kernel p hp ((Real.pi:ℂ)*Complex.I)]
    calc
      _ = (Real.pi:ℂ)^2/4*(b*eval (source p) z) := by ring
      _ = _ := by rw [h]; field_simp [hπ]; ring
  rcases (CircleEGF.classification _ _).mp he with ⟨hz,hb⟩|⟨hz,hb⟩
  · refine Or.inl ⟨hz,?_⟩
    apply (eq_div_iff (pow_ne_zero 2 hπ)).mpr
    field_simp at hb
    linear_combination hb/2
  · refine Or.inr ⟨hz,?_⟩
    rw [← neg_div]
    apply (eq_div_iff (pow_ne_zero 2 hπ)).mpr
    field_simp at hb
    linear_combination hb/2

#print axioms full_kernel
#print axioms smooth_unique
end SmoothClassification
