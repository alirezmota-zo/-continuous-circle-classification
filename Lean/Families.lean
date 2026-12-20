import Planar
import Existence
open MeasureTheory Set Filter Function
noncomputable section
namespace PlanarFamilies
open PlanarTarget TargetExistence
set_option maxHeartbeats 1000000

theorem real_family (L z : ℝ) (hL : 0 < L) (hz : 0 < z) :
    ∃! μ : Measure Plane, IsProbabilityMeasure μ ∧ RotationInvariant μ ∧ Measure.map Prod.fst μ = Measure.map (qR L z) Uniform01 ∧ Integrable sqNorm μ := by
  have hsin : 0 < Real.sinh (z/2) := Real.sinh_pos_iff.mpr (by positivity)
  have hp := qR_denom_pos L z hL hz
  apply exists_for_profile (C := (L*z/Real.sinh (z/2))^2) (k := z^2) (L := L)
    (d := fun u => L*z*Real.cosh (z*(u-1/2))/Real.sinh (z/2)) hp.1 hp.2 hL
  · exact continuous_iff_continuousAt.mpr fun u => (qR_deriv L z u).continuousAt
  · exact qR_strict L z hL hz
  · exact (qR_ends L z hz).1
  · exact (qR_ends L z hz).2
  · exact fun u _ => qR_deriv L z u
  · intro u _
    exact div_pos (mul_pos (mul_pos hL hz) (Real.cosh_pos _)) hsin
  · intro u _
    unfold qR
    field_simp [hsin.ne']
    linear_combination Real.cosh_sq_sub_sinh_sq (z*(u*2-1)/2)

theorem imaginary_family (L t : ℝ) (hL : 0 < L) (ht : 0 < t) (htp : t < Real.pi) :
    ∃! μ : Measure Plane, IsProbabilityMeasure μ ∧ RotationInvariant μ ∧ Measure.map Prod.fst μ = Measure.map (qI L t) Uniform01 ∧ Integrable sqNorm μ := by
  have hsin : 0 < Real.sin (t/2) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hp := qI_denom_pos L t hL ht htp
  have hp2 : 0 < (L*t/Real.sin (t/2))^2+(-t^2)*L^2 := by linarith [hp.2]
  apply exists_for_profile (C := (L*t/Real.sin (t/2))^2) (k := -t^2) (L := L)
    (d := fun u => L*t*Real.cos (t*(u-1/2))/Real.sin (t/2)) hp.1 hp2 hL
  · exact continuous_iff_continuousAt.mpr fun u => (qI_deriv L t u).continuousAt
  · exact qI_strict L t hL ht htp.le
  · exact (qI_ends L t ht htp.le).1
  · exact (qI_ends L t ht htp.le).2
  · exact fun u _ => qI_deriv L t u
  · intro u hu
    apply div_pos (mul_pos (mul_pos hL ht) ?_) hsin
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [hu.1,hu.2,mul_nonneg ht.le hu.1.le,mul_nonneg ht.le (sub_nonneg.mpr hu.2.le)]
  · intro u _
    unfold qI
    field_simp [hsin.ne']
    linear_combination Real.sin_sq_add_cos_sq (t*(u*2-1)/2)

theorem real_family_nonzero (L z : ℝ) (hL : 0 < L) (hz : z ≠ 0) :
    ∃! μ : Measure Plane, IsProbabilityMeasure μ ∧ RotationInvariant μ ∧ Measure.map Prod.fst μ = Measure.map (qR L z) Uniform01 ∧ Integrable sqNorm μ := by
  rcases lt_or_gt_of_ne hz with hn|hp
  · have h : qR L (-z) = qR L z := funext (qR_sign L z)
    rw [← h]
    exact real_family L (-z) hL (by linarith)
  · exact real_family L z hL hp

theorem imaginary_family_nonzero (L t : ℝ) (hL : 0 < L) (ht : t ≠ 0) (htp : |t| < Real.pi) :
    ∃! μ : Measure Plane, IsProbabilityMeasure μ ∧ RotationInvariant μ ∧ Measure.map Prod.fst μ = Measure.map (qI L t) Uniform01 ∧ Integrable sqNorm μ := by
  rcases lt_or_gt_of_ne ht with hn|hp
  · have h : qI L (-t) = qI L t := funext (qI_sign L t)
    rw [← h]
    exact imaginary_family L (-t) hL (by linarith) (by simpa [abs_of_neg hn] using htp)
  · exact imaginary_family L t hL hp (by simpa [abs_of_pos hp] using htp)

#print axioms real_family
#print axioms imaginary_family
#print axioms real_family_nonzero
#print axioms imaginary_family_nonzero
end PlanarFamilies
