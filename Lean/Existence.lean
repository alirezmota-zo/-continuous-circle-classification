import AngularMoments
import Targets
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace TargetExistence
set_option maxHeartbeats 600000

def qR (L z u : ℝ) := L * Real.sinh (z*(u-1/2)) / Real.sinh (z/2)
def qI (L t u : ℝ) := L * Real.sin (t*(u-1/2)) / Real.sin (t/2)

theorem qR_deriv (L z u : ℝ) : HasDerivAt (qR L z)
    (L*z*Real.cosh (z*(u-1/2)) / Real.sinh (z/2)) u := by
  have h := ((Real.hasDerivAt_sinh (z*(u-1/2))).comp u (((hasDerivAt_id u).sub_const (1/2)).const_mul z)).const_mul L
  convert h.div_const (Real.sinh (z/2)) using 1 <;> ring

theorem qI_deriv (L t u : ℝ) : HasDerivAt (qI L t)
    (L*t*Real.cos (t*(u-1/2)) / Real.sin (t/2)) u := by
  have h := ((Real.hasDerivAt_sin (t*(u-1/2))).comp u (((hasDerivAt_id u).sub_const (1/2)).const_mul t)).const_mul L
  convert h.div_const (Real.sin (t/2)) using 1 <;> ring

theorem qR_ends (L z : ℝ) (hz : 0 < z) : qR L z 0 = -L ∧ qR L z 1 = L := by
  have hn : Real.sinh (z/2) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (by positivity))
  constructor <;> unfold qR
  · have h : z*(0-1/2) = -(z/2) := by ring
    rw [h,Real.sinh_neg]; field_simp
  · have h : z*(1-1/2) = z/2 := by ring
    rw [h]; field_simp

theorem qI_ends (L t : ℝ) (ht : 0 < t) (htp : t ≤ Real.pi) : qI L t 0 = -L ∧ qI L t 1 = L := by
  have hn : Real.sin (t/2) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  constructor <;> unfold qI
  · have h : t*(0-1/2) = -(t/2) := by ring
    rw [h,Real.sin_neg]; field_simp
  · have h : t*(1-1/2) = t/2 := by ring
    rw [h]; field_simp

theorem qR_strict (L z : ℝ) (hL : 0 < L) (hz : 0 < z) : StrictMonoOn (qR L z) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · exact (continuous_iff_continuousAt.mpr fun u => (qR_deriv L z u).continuousAt).continuousOn
  · intro u _
    rw [(qR_deriv L z u).deriv]
    exact div_pos (mul_pos (mul_pos hL hz) (Real.cosh_pos _)) (Real.sinh_pos_iff.mpr (by positivity))

theorem qI_strict (L t : ℝ) (hL : 0 < L) (ht : 0 < t) (htp : t ≤ Real.pi) : StrictMonoOn (qI L t) (Icc 0 1) := by
  intro u hu v hv huv
  have hfun : ∀ x ∈ Icc (0 : ℝ) 1, t*(x-1/2) ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
    intro x hx
    constructor <;> nlinarith [hx.1,hx.2,mul_nonneg ht.le hx.1,mul_nonneg ht.le (sub_nonneg.mpr hx.2)]
  have hp := Real.strictMonoOn_sin (hfun u hu) (hfun v hv) (mul_lt_mul_of_pos_left (sub_lt_sub_right huv _) ht)
  have hn := Real.sin_pos_of_pos_of_lt_pi (show 0 < t/2 by positivity) (show t/2 < Real.pi by linarith [Real.pi_pos])
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hp hL) hn

theorem qI_endpoint (L u : ℝ) : qI L Real.pi u = -L*Real.cos (Real.pi*u) := by
  unfold qI
  have h : Real.pi*(u-1/2) = Real.pi*u-Real.pi/2 := by ring
  rw [h, Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

theorem qR_denom_pos (L z : ℝ) (hL : 0 < L) (hz : 0 < z) :
    0 < (L*z/Real.sinh (z/2))^2 ∧ 0 < (L*z/Real.sinh (z/2))^2+z^2*L^2 := by
  have h := Real.sinh_pos_iff.mpr (show 0 < z/2 by positivity)
  have hp := sq_pos_of_pos (div_pos (mul_pos hL hz) h)
  exact ⟨hp, add_pos_of_pos_of_nonneg hp (mul_nonneg (sq_nonneg _) (sq_nonneg _))⟩

theorem qI_denom_pos (L t : ℝ) (hL : 0 < L) (ht : 0 < t) (htp : t < Real.pi) :
    0 < (L*t/Real.sin (t/2))^2 ∧ 0 < (L*t/Real.sin (t/2))^2-t^2*L^2 := by
  have hsin : 0 < Real.sin (t/2) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos (t/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hlt : Real.sin (t/2) < 1 := by nlinarith [Real.sin_sq_add_cos_sq (t/2), sq_pos_of_pos hcos]
  have hdiv : L*t < L*t/Real.sin (t/2) := by
    apply (lt_div_iff₀ hsin).2
    simpa using mul_lt_mul_of_pos_left hlt (mul_pos hL ht)
  have hp := sq_pos_of_pos (div_pos (mul_pos hL ht) hsin)
  refine ⟨hp, ?_⟩
  nlinarith [mul_pos (sub_pos.mpr hdiv) (add_pos (mul_pos hL ht) (div_pos (mul_pos hL ht) hsin))]


theorem qR_sign (L z u : ℝ) : qR L (-z) u = qR L z u := by
  unfold qR
  rw [neg_mul, Real.sinh_neg, show -z/2 = -(z/2) by ring, Real.sinh_neg, mul_neg, neg_div_neg_eq]

theorem qI_sign (L t u : ℝ) : qI L (-t) u = qI L t u := by
  unfold qI
  rw [neg_mul, Real.sin_neg, show -t/2 = -(t/2) by ring, Real.sin_neg, mul_neg, neg_div_neg_eq]

theorem normalizes {q d : ℝ → ℝ} {C k L : ℝ}
    (_hL : 0 < L) (hq0 : q 0 = -L) (hq1 : q 1 = L)
    (hq : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt q (d u) u)
    (hd : Continuous d) (hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < d u)
    (hODE : ∀ u ∈ Icc (0 : ℝ) 1, (d u)^2 = C+k*(q u)^2) :
    (∫ x in -L..L, 1 / Real.sqrt (C+k*x^2)) = 1 := by
  let g : ℝ → ℝ := fun x => 1 / Real.sqrt (C+k*x^2)
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le (by norm_num)
  have hqc : ContinuousOn q (uIcc 0 1) := by
    rw [hu]
    exact fun u hu => (hq u hu).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (q '' uIcc 0 1) := by
    apply continuousOn_const.div (continuous_sqrt.comp (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))).continuousOn
    rintro _ ⟨u,huu,rfl⟩
    rw [hu] at huu
    change Real.sqrt (C+k*(q u)^2) ≠ 0
    rw [← hODE u huu, Real.sqrt_sq_eq_abs, abs_of_pos (hpos u huu)]
    exact (hpos u huu).ne'
  have h := intervalIntegral.integral_comp_mul_deriv'' (f := q) (f' := d) (g := g) (a := 0) (b := 1) hqc (by
    intro x hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := by
      simp only [min_eq_left (show (0:ℝ) ≤ 1 by norm_num),max_eq_right (show (0:ℝ) ≤ 1 by norm_num)] at hx
      exact ⟨hx.1.le,hx.2.le⟩
    exact (hq x hx').hasDerivWithinAt) hd.continuousOn hgc
  rw [hq0,hq1] at h
  rw [← h]
  have hh : (∫ x in (0 : ℝ)..1, (g ∘ q) x*d x) = ∫ x in (0 : ℝ)..1, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [hu] at hx
    change (1 / Real.sqrt (C+k*(q x)^2))*d x = 1
    rw [← hODE x hx, Real.sqrt_sq_eq_abs, abs_of_pos (hpos x hx)]
    field_simp [(hpos x hx).ne']
  rw [hh]
  simp


theorem normalizedR (L z : ℝ) (hL : 0 < L) (hz : 0 < z) :
    (∫ x in -L..L, 1 / Real.sqrt ((L*z/Real.sinh (z/2))^2+z^2*x^2)) = 1 := by
  have hsin : 0 < Real.sinh (z/2) := Real.sinh_pos_iff.mpr (by positivity)
  apply normalizes (q := qR L z) (d := fun u => L*z*Real.cosh (z*(u-1/2))/Real.sinh (z/2)) hL (qR_ends L z hz).1 (qR_ends L z hz).2
  · exact fun u _ => qR_deriv L z u
  · apply Continuous.div_const
    exact continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  · intro u _
    exact div_pos (mul_pos (mul_pos hL hz) (Real.cosh_pos _)) hsin
  · intro u _
    unfold qR
    field_simp [hsin.ne']
    linear_combination Real.cosh_sq_sub_sinh_sq (z*(u*2-1)/2)

theorem normalizedI (L t : ℝ) (hL : 0 < L) (ht : 0 < t) (htp : t < Real.pi) :
    (∫ x in -L..L, 1 / Real.sqrt ((L*t/Real.sin (t/2))^2+(-t^2)*x^2)) = 1 := by
  have hsin : 0 < Real.sin (t/2) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  apply normalizes (q := qI L t) (d := fun u => L*t*Real.cos (t*(u-1/2))/Real.sin (t/2)) hL (qI_ends L t ht htp.le).1 (qI_ends L t ht htp.le).2
  · exact fun u _ => qI_deriv L t u
  · apply Continuous.div_const
    exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  · intro u hu
    apply div_pos (mul_pos (mul_pos hL ht) ?_) hsin
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [hu.1,hu.2,mul_nonneg ht.le hu.1,mul_nonneg ht.le (sub_nonneg.mpr hu.2)]
  · intro u _
    unfold qI
    field_simp [hsin.ne']
    linear_combination Real.sin_sq_add_cos_sq (t*(u*2-1)/2)

#print axioms normalizedR
#print axioms normalizedI

#print axioms qR_sign
#print axioms qI_sign
#print axioms normalizes
#print axioms qR_strict
#print axioms qI_strict
#print axioms qR_ends
#print axioms qI_ends
#print axioms qI_endpoint
#print axioms qR_denom_pos
#print axioms qI_denom_pos
end TargetExistence
