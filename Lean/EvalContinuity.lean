import TwoPoint
import Affine
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology
noncomputable section
namespace EvalContinuity
open CanonicalQuantile AngularMoments TwoPoint AffineSource
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def D (μ ν : Measure Plane) (x : Angle × ℝ) :=
    Q μ x.1 x.2-Q ν x.1 x.2

theorem kernel_bound (z : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Ioo (0:ℝ) 1, ‖expDiff z u‖ ≤ C := by
  have hc : Continuous (expDiff z) := by unfold expDiff; fun_prop
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) hc.continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro u hu
  exact le_trans (hB u (Ioo_subset_Icc_self hu)) (le_max_left _ _)

theorem prod_support : ∀ᵐ x : Angle × ℝ ∂(angleLaw.prod uniform), x.2 ∈ Ioo (0:ℝ) 1 := by
  letI := angle_probability
  letI := uniform_prob
  rw [Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioo)]
  exact ae_of_all _ fun θ => ae_restrict_mem (μ := volume) (s := Ioo (0:ℝ) 1) measurableSet_Ioo

theorem weighted_integrable (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : Integrable sqNorm μ) (z : ℂ) :
    Integrable (fun p : Angle × ℝ => (Q μ p.1 p.2 : ℂ)*expDiff z p.2) (angleLaw.prod uniform) := by
  obtain ⟨C,hC,hB⟩ := kernel_bound z
  have hm : Measurable (fun p : Angle × ℝ => (Q μ p.1 p.2 : ℂ)*expDiff z p.2) := by
    have hm₁ := (Q_joint μ).complex_ofReal
    have hc : Continuous (expDiff z) := by unfold expDiff; fun_prop
    exact hm₁.mul (hc.measurable.comp measurable_snd)
  apply ((Q_integrable_joint μ hμ).norm.const_mul C).mono' hm.aestronglyMeasurable
  filter_upwards [prod_support] with x hx
  rw [norm_mul,Complex.norm_real]
  exact (mul_le_mul_of_nonneg_left (hB _ hx) (norm_nonneg _)).trans_eq (mul_comm _ _)

theorem eval_prod (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : Integrable sqNorm μ) (z : ℂ) :
    eval μ z = (Real.pi:ℂ)*z/2 * (∫ p : Angle × ℝ, (Q μ p.1 p.2 : ℂ)*expDiff z p.2 ∂(angleLaw.prod uniform)) := by
  letI := angle_probability
  letI := uniform_prob
  unfold AffineSource.eval
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo,
    integral_prod_symm _ (weighted_integrable μ hμ z)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun u => by
    change (↑(∫ θ : Angle, Q μ θ u ∂angleLaw) : ℂ)*expDiff z u =
      ∫ θ : Angle, (Q μ θ u : ℂ)*expDiff z u ∂angleLaw
    rw [integral_mul_const,integral_complex_ofReal]

theorem diff_sq_integrable (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable sqNorm μ) (hν : Integrable sqNorm ν) :
    Integrable (fun x => D μ ν x ^ 2) (angleLaw.prod uniform) := by
  have hQμ := (memLp_two_iff_integrable_sq (Q_joint μ).aestronglyMeasurable).mpr (Q_joint_second_integrable μ hμ)
  have hQν := (memLp_two_iff_integrable_sq (Q_joint ν).aestronglyMeasurable).mpr (Q_joint_second_integrable ν hν)
  exact (hQμ.sub hQν).integrable_sq

theorem D_integrable (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable sqNorm μ) (hν : Integrable sqNorm ν) :
    Integrable (D μ ν) (angleLaw.prod uniform) :=
  (Q_integrable_joint μ hμ).sub (Q_integrable_joint ν hν)

theorem L1_bound (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable sqNorm μ) (hν : Integrable sqNorm ν) (e : ℝ) (he : 0 < e)
    (hD : (∫ x, D μ ν x ^ 2 ∂(angleLaw.prod uniform)) ≤ 2*e^2) :
    (∫ x, ‖D μ ν x‖ ∂(angleLaw.prod uniform)) ≤ 3/2*e := by
  letI := angle_probability
  letI := uniform_prob
  have hI₁ := (D_integrable μ ν hμ hν).norm
  have hI₂ := ((diff_sq_integrable μ ν hμ hν).add (integrable_const (e^2))).const_mul (1/(2*e))
  have hm := integral_mono hI₁ hI₂ (fun x => by
    change ‖D μ ν x‖ ≤ (1/(2*e))*(D μ ν x^2+e^2)
    rw [Real.norm_eq_abs,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    rcases le_total 0 (D μ ν x) with h|h
    · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (D μ ν x-e)]
    · rw [abs_of_nonpos h]; nlinarith [sq_nonneg (D μ ν x+e)])
  simp only [Pi.add_apply] at hm
  rw [integral_const_mul,integral_add (diff_sq_integrable μ ν hμ hν) (integrable_const _),integral_const] at hm
  simp only [measureReal_univ_eq_one,one_smul] at hm
  refine le_trans hm ?_
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  nlinarith

theorem evaluation_bound (z : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ ν : Measure Plane, ∀ [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      Integrable sqNorm μ → Integrable sqNorm ν → ∀ e : ℝ, 0 < e →
      (∫ x, D μ ν x^2 ∂(angleLaw.prod uniform)) ≤ 2*e^2 →
      ‖eval μ z-eval ν z‖ ≤ C*e := by
  obtain ⟨B,hB,hbound⟩ := kernel_bound z
  refine ⟨‖(Real.pi:ℂ)*z/2‖*B*(3/2),by positivity,?_⟩
  intro μ ν _ _ hμ hν e he hD
  rw [eval_prod μ hμ z,eval_prod ν hν z,← mul_sub,← integral_sub (weighted_integrable μ hμ z) (weighted_integrable ν hν z),norm_mul]
  have hb : ‖∫ x : Angle × ℝ,
      (Q μ x.1 x.2 : ℂ)*expDiff z x.2-(Q ν x.1 x.2 : ℂ)*expDiff z x.2 ∂(angleLaw.prod uniform)‖ ≤ B*(3/2*e) := by
    calc
      _ ≤ ∫ x : Angle × ℝ, ‖(Q μ x.1 x.2 : ℂ)*expDiff z x.2-(Q ν x.1 x.2 : ℂ)*expDiff z x.2‖ ∂(angleLaw.prod uniform) :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x : Angle × ℝ, B*‖D μ ν x‖ ∂(angleLaw.prod uniform) := by
        apply integral_mono_ae ((weighted_integrable μ hμ z).sub (weighted_integrable ν hν z)).norm ((D_integrable μ ν hμ hν).norm.const_mul B)
        filter_upwards [prod_support] with x hx
        change ‖(Q μ x.1 x.2 : ℂ)*expDiff z x.2-(Q ν x.1 x.2 : ℂ)*expDiff z x.2‖ ≤ _
        rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real]
        change ‖D μ ν x‖ * ‖expDiff z x.2‖ ≤ B * ‖D μ ν x‖
        exact (mul_le_mul_of_nonneg_left (hbound _ hx) (norm_nonneg _)).trans_eq (mul_comm _ _)
      _ = B*(∫ x, ‖D μ ν x‖ ∂(angleLaw.prod uniform)) := integral_const_mul _ _
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (L1_bound μ ν hμ hν e he hD) hB
  calc
    _ ≤ ‖(Real.pi:ℂ)*z/2‖*(B*(3/2*e)) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = _ := by ring
#print axioms eval_prod
#print axioms L1_bound
#print axioms evaluation_bound
end EvalContinuity
