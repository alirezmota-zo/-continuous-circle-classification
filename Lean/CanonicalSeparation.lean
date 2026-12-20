import AngularMoments
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Function
noncomputable section
namespace CanonicalSeparation
open AngularMoments CanonicalQuantile
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def cf (μ : Measure Plane) (r : ℝ) (θ : Angle) : ℂ :=
  ∫ p, Complex.exp (((r*proj θ p : ℝ) : ℂ)*Complex.I) ∂μ

theorem cf_continuous (μ : Measure Plane) [IsFiniteMeasure μ] (r : ℝ) : Continuous (cf μ r) := by
  unfold cf
  apply continuous_of_dominated (bound := fun _ => 1)
  · intro θ
    exact (show Continuous (fun p : Plane => Complex.exp (((r*proj θ p : ℝ) : ℂ)*Complex.I)) by unfold proj; fun_prop).aestronglyMeasurable
  · intro θ
    exact ae_of_all _ fun p => by rw [Complex.norm_exp,Complex.mul_I_re,Complex.ofReal_im,neg_zero,Real.exp_zero]
  · exact integrable_const 1
  · exact ae_of_all _ fun p => by
      have hc : Continuous (fun θ : Angle => Real.Angle.cos θ) := Real.Angle.continuous_cos
      have hs : Continuous (fun θ : Angle => Real.Angle.sin θ) := Real.Angle.continuous_sin
      unfold proj
      fun_prop

theorem angle_ae_volume {P : Angle → Prop} (h : ∀ᵐ θ ∂angleLaw, P θ) :
    ∀ᵐ θ ∂(volume : Measure Angle), P θ := by
  rw [ae_iff] at h ⊢
  rw [angleLaw,Measure.smul_apply,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))

theorem cf_eq_of_ae_projections (μ ν : Measure Plane) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ᵐ θ ∂angleLaw, projected μ θ = projected ν θ) (r : ℝ) : cf μ r = cf ν r := by
  apply Measure.eq_of_ae_eq (μ := (volume : Measure Angle)) _ (cf_continuous μ r) (cf_continuous ν r)
  filter_upwards [angle_ae_volume h] with θ hθ
  have hp := congrArg (fun m : Measure ℝ => ∫ x, Complex.exp (((r*x : ℝ) : ℂ)*Complex.I) ∂m) hθ
  simpa only [projected,cf,integral_map (proj_meas θ).aemeasurable
    (by fun_prop : StronglyMeasurable (fun x : ℝ => Complex.exp (((r*x : ℝ) : ℂ)*Complex.I))).aestronglyMeasurable] using hp

theorem ae_projections_determine (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ᵐ θ ∂angleLaw, projected μ θ = projected ν θ) : μ = ν := by
  apply Measure.ext_of_charFunDual
  funext T
  let a := T (1,0)
  let b := T (0,1)
  let z : ℂ := ⟨a,b⟩
  let θ : Angle := (z.arg : Angle)
  have hc : ‖z‖ * Real.Angle.cos θ = a := by
    change ‖z‖ * Real.Angle.cos (z.arg : Real.Angle) = a
    rw [Real.Angle.cos_coe]
    exact Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * Real.Angle.sin θ = b := by
    change ‖z‖ * Real.Angle.sin (z.arg : Real.Angle) = b
    rw [Real.Angle.sin_coe]
    exact Complex.norm_mul_sin_arg z
  have he (p : Plane) : T p = ‖z‖ * proj θ p := by
    have hp : p = p.1 • ((1,0) : Plane) + p.2 • ((0,1) : Plane) := by ext <;> simp
    calc T p = T (p.1 • ((1,0) : Plane) + p.2 • ((0,1) : Plane)) := congrArg T hp
      _ = p.1*a+p.2*b := by rw [map_add,map_smul,map_smul]; rfl
      _ = _ := by rw [← hc,← hs]; unfold proj; ring
  have hh := congrFun (cf_eq_of_ae_projections μ ν h ‖z‖) θ
  unfold cf at hh
  rw [charFunDual_apply,charFunDual_apply]
  simp_rw [he]
  exact hh

theorem ae_quantiles_determine (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ᵐ θ ∂angleLaw, Q μ θ =ᵐ[uniform] Q ν θ) : μ = ν := by
  apply ae_projections_determine μ ν
  filter_upwards [h] with θ hθ
  rw [← Q_push μ θ,← Q_push ν θ]
  exact Measure.map_congr hθ

def slicedCost (μ ν : Measure Plane) : ℝ :=
  ∫ θ, ∫ u, (Q μ θ u-Q ν θ u)^2 ∂uniform ∂angleLaw

theorem squared_difference_integrable (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable sqNorm μ) (hν : Integrable sqNorm ν) :
    Integrable (fun p : Angle × ℝ => (Q μ p.1 p.2-Q ν p.1 p.2)^2) (angleLaw.prod uniform) := by
  have hm : Measurable (fun p : Angle × ℝ => (Q μ p.1 p.2-Q ν p.1 p.2)^2) :=
    ((Q_joint μ).sub (Q_joint ν)).pow_const _
  have hi := ((Q_joint_second_integrable μ hμ).add (Q_joint_second_integrable ν hν)).const_mul 2
  apply hi.mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (Q μ p.1 p.2-Q ν p.1 p.2)^2 ≤ 2*(Q μ p.1 p.2^2+Q ν p.1 p.2^2)
    nlinarith [sq_nonneg (Q μ p.1 p.2+Q ν p.1 p.2)]

theorem slicedCost_zero_determines (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable sqNorm μ) (hν : Integrable sqNorm ν) (h : slicedCost μ ν = 0) : μ = ν := by
  letI := angle_probability
  letI := uniform_prob
  apply ae_quantiles_determine μ ν
  have hi := squared_difference_integrable μ ν hμ hν
  have hz := (integral_eq_zero_iff_of_nonneg (fun θ => integral_nonneg (fun u => sq_nonneg (Q μ θ u-Q ν θ u))) hi.integral_prod_left).mp h
  filter_upwards [hz,hi.prod_right_ae] with θ hθ hiθ
  have he := (integral_eq_zero_iff_of_nonneg (fun u => sq_nonneg (Q μ θ u-Q ν θ u)) hiθ).mp hθ
  filter_upwards [he] with u hu
  change (Q μ θ u-Q ν θ u)^2=0 at hu
  nlinarith

#print axioms cf_continuous
#print axioms ae_projections_determine
#print axioms ae_quantiles_determine
#print axioms squared_difference_integrable
#print axioms slicedCost_zero_determines

end CanonicalSeparation
