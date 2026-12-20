import SmoothCoupling
import EvalContinuity

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace SmoothReduction
open CanonicalQuantile AngularMoments TwoPoint AffineSource GaussianApprox EvalContinuity SmoothCoupling
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def SmoothTest (μ : Measure Plane) : Prop :=
    Integrable sqNorm μ ∧ (∫ x, x.1 ∂μ) = 0 ∧ (∫ x, x.2 ∂μ) = 0 ∧
      (∫ x, sqNorm x ∂μ) = 1 ∧
      ∃ d : Plane → ℝ, ContDiff ℝ ⊤ d ∧ (∀ x, 0 < d x) ∧
        μ = ((volume : Measure ℝ).prod volume).withDensity (fun x => ENNReal.ofReal (d x))

theorem smooth_test_standardized (p e : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (he : 0 < e) :
    SmoothTest (standardized p e) := by
  obtain ⟨h₁,h₂⟩ := standardized_centered p e hp
  exact ⟨standardized_sq_integrable _ _,h₁,h₂,standardized_unit _ _ hp,
      standardized_smooth_positive _ _ hp he⟩

theorem raw_equality (b z c w : ℂ)
    (H : ∀ μ : Measure Plane, ∀ [IsProbabilityMeasure μ], SmoothTest μ → b*eval μ z=c*eval μ w)
    (p e : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (he : 0 < e) :
    b*eval (raw p e) z=c*eval (raw p e) w := by
  letI := standardized_prob p e hp
  have h := H (standardized p e) (smooth_test_standardized _ _ hp he)
  rw [standardized_eval p e hp z,standardized_eval p e hp w] at h
  have hs : (scale p e:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos p e hp).ne'
  apply mul_left_cancel₀ hs
  rw [mul_left_comm (scale p e:ℂ) b,mul_left_comm (scale p e:ℂ) c]
  exact h

theorem twoPoint_equality (Hopt : QuantileOptimality) (b z c w : ℂ)
    (H : ∀ μ : Measure Plane, ∀ [IsProbabilityMeasure μ], SmoothTest μ → b*eval μ z=c*eval μ w)
    (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    b*eval (source p) z=c*eval (source p) w := by
  letI := source_prob p
  obtain ⟨B,hB,hbz⟩ := evaluation_bound z
  obtain ⟨C,hC,hcw⟩ := evaluation_bound w
  let d := ‖b*eval (source p) z-c*eval (source p) w‖
  let A := ‖b‖*B+‖c‖*C
  have hA : 0 ≤ A := by unfold A; positivity
  by_contra hne
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let e := d/(2*(1+A))
  have he : 0 < e := by positivity
  letI := raw_prob p e
  have hcost : (∫ x, D (raw p e) (source p) x ^ 2 ∂(angleLaw.prod uniform)) ≤ 2*e^2 :=
    joint_sq_bound Hopt p e hp
  have hz := hbz _ _ (raw_sq_integrable p e hp) (source_moment p) e he hcost
  have hw := hcw _ _ (raw_sq_integrable p e hp) (source_moment p) e he hcost
  have hraw := raw_equality b z c w H p e hp he
  have heq : b*eval (source p) z-c*eval (source p) w =
      -(b*(eval (raw p e) z-eval (source p) z))+c*(eval (raw p e) w-eval (source p) w) := by
    linear_combination hraw
  have hbound : d ≤ A*e := by
    calc
      d = _ := congrArg norm heq
      _ ≤ ‖-(b*(eval (raw p e) z-eval (source p) z))‖+‖c*(eval (raw p e) w-eval (source p) w)‖ :=
        norm_add_le _ _
      _ ≤ ‖b‖*(B*e)+‖c‖*(C*e) := by
        rw [norm_neg,norm_mul,norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hz (norm_nonneg _)) (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
      _ = A*e := by unfold A; ring
  have hpos : 0 < 2*(1+A) := by positivity
  change d ≤ A*(d/(2*(1+A))) at hbound
  rw [← mul_div_assoc,le_div_iff₀ hpos] at hbound
  nlinarith [mul_nonneg hd.le hA]

#print axioms smooth_test_standardized
#print axioms raw_equality
#print axioms twoPoint_equality
end SmoothReduction
