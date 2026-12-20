import CanonicalQuantile
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.LinearCombination
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology
noncomputable section
namespace AngularMoments
open MeasureTheory ProbabilityTheory Set Filter Function CanonicalQuantile
open scoped Topology

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
abbrev Angle := AddCircle (2*Real.pi)
abbrev Plane := ℝ × ℝ

def angleLaw : Measure Angle := ENNReal.ofReal (1/(2*Real.pi)) • volume

theorem angle_probability : IsProbabilityMeasure angleLaw := by
  have hmap : Measure.map (fun x : ℝ => (x : Angle)) (volume.restrict (Ioc 0 (2*Real.pi))) = volume := by
    simpa using (AddCircle.measurePreserving_mk (2*Real.pi) 0).map_eq
  have hv : (volume : Measure Angle) univ = ENNReal.ofReal (2*Real.pi) := by
    rw [← hmap, Measure.map_apply (AddCircle.measurePreserving_mk (2*Real.pi) 0).measurable MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero]
  constructor
  rw [angleLaw,Measure.smul_apply,smul_eq_mul,hv,← ENNReal.ofReal_mul (by positivity)]
  have h : 1/(2*Real.pi)*(2*Real.pi)=1 := by field_simp [Real.pi_ne_zero]
  rw [h,ENNReal.ofReal_one]

theorem angle_translation (φ : Angle) : Measure.map (fun θ : Angle => θ+φ) angleLaw = angleLaw := by
  unfold angleLaw
  ext s hs
  have hm : Measurable (fun θ : Angle => θ+φ) := by fun_prop
  rw [Measure.map_apply hm hs,Measure.smul_apply,Measure.smul_apply]
  have he := (measurePreserving_add_right (volume : Measure Angle) φ).map_eq
  rw [← Measure.map_apply hm hs,he]

def proj (θ : Angle) (p : Plane) : ℝ := Real.Angle.cos θ*p.1+Real.Angle.sin θ*p.2

def sqNorm (p : Plane) : ℝ := p.1^2+p.2^2

theorem proj_joint : Continuous (fun p : Angle × Plane => proj p.1 p.2) := by
  have hc : Continuous (fun θ : Angle => Real.Angle.cos θ) := Real.Angle.continuous_cos
  have hs : Continuous (fun θ : Angle => Real.Angle.sin θ) := Real.Angle.continuous_sin
  unfold proj
  fun_prop

theorem proj_meas (θ : Angle) : Measurable (proj θ) := by
  exact proj_joint.measurable.comp measurable_prodMk_left

theorem trig_norm (θ : Angle) : Real.Angle.cos θ ^ 2 + Real.Angle.sin θ ^ 2 = 1 := by
  induction θ using Real.Angle.induction_on
  rename_i x
  rw [Real.Angle.cos_coe, Real.Angle.sin_coe]
  linarith [Real.sin_sq_add_cos_sq x]

theorem proj_sq_le (p : Plane) (θ : Angle) : proj θ p ^ 2 ≤ sqNorm p := by
  unfold proj sqNorm
  have h : (Real.Angle.cos θ*p.1+Real.Angle.sin θ*p.2)^2+(Real.Angle.sin θ*p.1-Real.Angle.cos θ*p.2)^2 = p.1^2+p.2^2 := by
    linear_combination (p.1^2+p.2^2)*trig_norm θ
  nlinarith [sq_nonneg (Real.Angle.sin θ*p.1-Real.Angle.cos θ*p.2)]

theorem quarter_proj (θ : Angle) (p : Plane) : proj θ p ^ 2 + proj (θ+((Real.pi/2 : ℝ) : Angle)) p ^ 2 = sqNorm p := by
  unfold proj sqNorm
  change (Real.Angle.cos θ*p.1+Real.Angle.sin θ*p.2)^2+(Real.Angle.cos ((show Real.Angle from θ)+((Real.pi/2 : ℝ) : Real.Angle))*p.1+Real.Angle.sin ((show Real.Angle from θ)+((Real.pi/2 : ℝ) : Real.Angle))*p.2)^2=p.1^2+p.2^2
  rw [Real.Angle.cos_add,Real.Angle.sin_add,Real.Angle.cos_coe,Real.Angle.sin_coe,Real.cos_pi_div_two,Real.sin_pi_div_two]
  linear_combination (p.1^2+p.2^2)*trig_norm θ

theorem proj_angular_integrable (p : Plane) : Integrable (fun θ => proj θ p ^ 2) angleLaw := by
  letI := angle_probability
  have hm : Measurable (fun θ : Angle => proj θ p ^ 2) := (proj_joint.measurable.comp measurable_prodMk_right).pow_const _
  apply (integrable_const (sqNorm p)).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun θ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact proj_sq_le p θ

theorem angular_second (p : Plane) : (∫ θ, proj θ p ^ 2 ∂angleLaw) = sqNorm p/2 := by
  letI := angle_probability
  let φ : Angle := ((Real.pi/2 : ℝ) : Angle)
  have hm : Measurable (fun θ : Angle => proj θ p ^ 2) := (proj_joint.measurable.comp measurable_prodMk_right).pow_const _
  have he : (∫ θ, proj (θ+φ) p ^ 2 ∂angleLaw) = ∫ θ, proj θ p ^ 2 ∂angleLaw := by
    rw [← integral_map (by fun_prop : Measurable (fun θ : Angle => θ+φ)).aemeasurable hm.aestronglyMeasurable,angle_translation]
  have hi := (proj_angular_integrable p)
  have hshift : Integrable (fun θ => proj (θ+φ) p ^ 2) angleLaw := by
    apply (integrable_const (sqNorm p)).mono' (hm.comp (by fun_prop : Measurable (fun θ : Angle => θ+φ))).aestronglyMeasurable
    exact ae_of_all _ fun θ => by change ‖proj (θ+φ) p ^ 2‖ ≤ sqNorm p; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact proj_sq_le p _
  have hsum : (∫ θ, proj θ p ^ 2 ∂angleLaw) + (∫ θ, proj (θ+φ) p ^ 2 ∂angleLaw) = sqNorm p := by
    rw [← integral_add hi hshift]
    calc _ = ∫ _ : Angle, sqNorm p ∂angleLaw := integral_congr_ae (ae_of_all _ (fun θ => quarter_proj θ p))
         _ = sqNorm p := by simp
  rw [he] at hsum
  linarith

def projected (μ : Measure Plane) (θ : Angle) : Measure ℝ := Measure.map (proj θ) μ

def Q (μ : Measure Plane) (θ : Angle) (u : ℝ) : ℝ := quantile (projected μ θ) u

theorem projected_prob (μ : Measure Plane) [IsProbabilityMeasure μ] (θ : Angle) : IsProbabilityMeasure (projected μ θ) := by
  constructor
  rw [projected,Measure.map_apply (proj_meas θ) MeasurableSet.univ,preimage_univ,measure_univ]

theorem Q_joint (μ : Measure Plane) [IsProbabilityMeasure μ] : Measurable (fun p : Angle × ℝ => Q μ p.1 p.2) := by
  apply quantile_joint_measurable _ (parameter_map_measurable μ _ proj_joint.measurable) (projected_prob μ)

theorem Q_push (μ : Measure Plane) [IsProbabilityMeasure μ] (θ : Angle) : Measure.map (Q μ θ) uniform = projected μ θ := by
  letI := projected_prob μ θ
  exact quantile_pushforward _

theorem proj_second_integrable (μ : Measure Plane) (hi : Integrable sqNorm μ) (θ : Angle) : Integrable (fun p => proj θ p ^ 2) μ := by
  apply hi.mono' ((proj_meas θ).pow_const 2).aestronglyMeasurable
  exact ae_of_all _ fun p => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact proj_sq_le p θ

theorem Q_second_integrable (μ : Measure Plane) [IsProbabilityMeasure μ] (hi : Integrable sqNorm μ) (θ : Angle) : Integrable (fun u => Q μ θ u ^ 2) uniform := by
  letI := projected_prob μ θ
  have hm : Measurable (fun x : ℝ => x^2) := by fun_prop
  have he := (integrable_map_measure (μ := μ) (f := proj θ) hm.aestronglyMeasurable (proj_meas θ).aemeasurable).mpr (proj_second_integrable μ hi θ)
  have hq := (integrable_map_measure (μ := uniform) (f := Q μ θ) hm.aestronglyMeasurable (quantile_measurable (projected μ θ)).aemeasurable)
  rw [Q_push] at hq
  exact hq.mp he

theorem Q_second_eq (μ : Measure Plane) [IsProbabilityMeasure μ] (θ : Angle) :
    (∫ u, Q μ θ u ^ 2 ∂uniform) = ∫ p, proj θ p ^ 2 ∂μ := by
  letI := projected_prob μ θ
  have he := quantile_moment (projected μ θ) (fun x => x^2) (by fun_prop)
  rw [projected,integral_map (proj_meas θ).aemeasurable (by fun_prop : StronglyMeasurable (fun x : ℝ => x^2)).aestronglyMeasurable] at he
  exact he

theorem Q_joint_second_integrable (μ : Measure Plane) [IsProbabilityMeasure μ] (hi : Integrable sqNorm μ) : Integrable (fun p : Angle × ℝ => Q μ p.1 p.2 ^ 2) (angleLaw.prod uniform) := by
  letI := angle_probability
  letI := uniform_prob
  apply (integrable_prod_iff ((Q_joint μ).pow_const 2).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (Q_second_integrable μ hi),?_⟩
  have hm : AEStronglyMeasurable (fun θ => ∫ u, ‖Q μ θ u ^ 2‖ ∂uniform) angleLaw := by
    exact ((Q_joint μ).pow_const 2).norm.aestronglyMeasurable.integral_prod_right'
  apply (integrable_const (∫ p, sqNorm p ∂μ)).mono' hm
  exact ae_of_all _ fun θ => by
    rw [show (∫ u, ‖Q μ θ u ^ 2‖ ∂uniform) = ∫ u, Q μ θ u ^ 2 ∂uniform by apply integral_congr_ae; exact ae_of_all _ fun u => Real.norm_of_nonneg (sq_nonneg _),Q_second_eq]
    rw [Real.norm_of_nonneg (integral_nonneg (fun p => sq_nonneg (proj θ p)))]
    exact integral_mono (proj_second_integrable μ hi θ) hi (fun p => proj_sq_le p θ)

theorem projected_second_integrable (μ : Measure Plane) [IsProbabilityMeasure μ] (hi : Integrable sqNorm μ) : Integrable (fun p : Angle × Plane => proj p.1 p.2 ^ 2) (angleLaw.prod μ) := by
  letI := angle_probability
  apply (integrable_prod_iff' (proj_joint.measurable.pow_const 2).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ proj_angular_integrable,?_⟩
  have he : (fun p : Plane => ∫ θ, ‖proj θ p ^ 2‖ ∂angleLaw) = fun p => sqNorm p/2 := by
    funext p
    rw [show (∫ θ, ‖proj θ p ^ 2‖ ∂angleLaw) = ∫ θ, proj θ p ^ 2 ∂angleLaw by apply integral_congr_ae; exact ae_of_all _ fun θ => Real.norm_of_nonneg (sq_nonneg _),angular_second]
  rw [he]
  exact hi.div_const 2

theorem integrated_second_moment (μ : Measure Plane) [IsProbabilityMeasure μ] (hi : Integrable sqNorm μ) :
    (∫ θ, ∫ u, Q μ θ u ^ 2 ∂uniform ∂angleLaw) = (∫ p, sqNorm p ∂μ)/2 := by
  letI := angle_probability
  have h := projected_second_integrable μ hi
  calc _ = ∫ θ, ∫ p, proj θ p ^ 2 ∂μ ∂angleLaw := integral_congr_ae (ae_of_all _ (Q_second_eq μ))
       _ = ∫ p : Angle × Plane, proj p.1 p.2 ^ 2 ∂(angleLaw.prod μ) := (integral_prod _ h).symm
       _ = ∫ p, ∫ θ, proj θ p ^ 2 ∂angleLaw ∂μ := integral_prod_symm _ h
       _ = ∫ p, sqNorm p/2 ∂μ := integral_congr_ae (ae_of_all _ angular_second)
       _ = _ := by rw [integral_div]

#print axioms angular_second
#print axioms Q_joint
#print axioms Q_push
#print axioms Q_joint_second_integrable
#print axioms integrated_second_moment
end AngularMoments
