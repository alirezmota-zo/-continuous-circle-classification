import UniversalEquivalence
import Families
import Endpoint
open MeasureTheory Set Filter
open AngularMoments CanonicalQuantile UniversalEquivalence QuantileBridge TargetExistence
noncomputable section
namespace UniversalExistence
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 1000000

theorem radial_iff (ν : Measure Plane) : radial ν ↔ PlanarTarget.RotationInvariant ν := by
  constructor
  · intro h a b hab
    obtain ⟨φ,hc,hs⟩ := CircleEndpoint.choose_angle a (-b) (by nlinarith)
    have he : (PlanarTarget.rot a b : Plane → Plane) = UniversalCore.rot (φ : Angle) := by
      funext p
      rw [PlanarTarget.rot_apply,UniversalCore.rot]
      change (a*p.1+b*p.2,-b*p.1+a*p.2) = (Real.Angle.cos (φ:Real.Angle)*p.1+Real.Angle.sin (φ:Real.Angle)*p.2,-Real.Angle.sin (φ:Real.Angle)*p.1+Real.Angle.cos (φ:Real.Angle)*p.2)
      rw [Real.Angle.cos_coe,Real.Angle.sin_coe,hc,hs,neg_neg]
    rw [he]
    exact h (φ : Angle)
  · intro h φ
    exact h _ _ (trig_norm φ)

theorem projected_zero (ν : Measure Plane) : projected ν 0 = Measure.map Prod.fst ν := by
  unfold projected
  congr 1
  funext p
  simp [proj]

theorem profile_iff (ν : Measure Plane) [IsProbabilityMeasure ν] (z : ℂ) (L : ℝ)
    (f : ℝ → ℝ) (hc : Continuous f) (hm : MonotoneOn f (Ioo 0 1))
    (hf : ∀ u, (f u : ℂ) = normalizedProfile z L u) :
    (∀ u ∈ Ioo (0:ℝ) 1, (q ν u : ℂ)=normalizedProfile z L u) ↔
      Measure.map Prod.fst ν = Measure.map f PlanarTarget.Uniform01 := by
  have hq := Q_push ν 0
  rw [projected_zero] at hq
  change Measure.map (q ν) uniform = _ at hq
  constructor
  · intro h
    rw [← hq]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
    exact Complex.ofReal_injective ((h u hu).trans (hf u).symm)
  · intro h
    have he := monotone_profiles_ae (q ν) f ((Q_joint ν).comp (measurable_const.prodMk measurable_id)) hc.measurable (quantile_monotone _) hm (hq.trans h)
    apply continuous_rep_pointwise (q ν) (normalizedProfile z L) (quantile_monotone _)
    · have hh : normalizedProfile z L = fun u => (f u : ℂ) := funext fun u => (hf u).symm
      rw [hh]
      exact Complex.continuous_ofReal.comp hc
    · filter_upwards [he] with u hu
      rw [hu,hf]

theorem profile_real (L a u : ℝ) : (qR L a u : ℂ) = normalizedProfile (a:ℂ) L u := by
  unfold qR normalizedProfile
  push_cast
  simp only [Complex.ofReal_sinh,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_mul]

theorem profile_imaginary (L t u : ℝ) (ht : Real.sin (t/2) ≠ 0) :
    (qI L t u : ℂ) = normalizedProfile ((t:ℂ)*Complex.I) L u := by
  unfold qI normalizedProfile
  push_cast
  rw [show (t:ℂ)*Complex.I*((u:ℂ)-1/2)=((t*(u-1/2):ℝ):ℂ)*Complex.I by push_cast; ring,
      show (t:ℂ)*Complex.I/2=((t/2:ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.sinh_mul_I,Complex.sinh_mul_I,← Complex.ofReal_sin,← Complex.ofReal_sin]
  push_cast
  field_simp [Complex.I_ne_zero,Complex.ofReal_ne_zero.mpr ht]

theorem exists_unique_radial_profile (z : ℂ) (L : ℝ) (hL : 0<L) (hz : UniversalScalar.admissible z) :
    ∃! ν : Measure Plane, ∃ _ : IsProbabilityMeasure ν, Integrable sqNorm ν ∧ radial ν ∧
       ∀ u ∈ Ioo (0:ℝ) 1, (q ν u:ℂ)=normalizedProfile z L u := by
  have auxiliary (f : ℝ → ℝ) (hc : Continuous f) (hm : MonotoneOn f (Ioo 0 1))
      (hf : ∀ u, (f u:ℂ)=normalizedProfile z L u)
      (he : ∃! ν : Measure Plane, IsProbabilityMeasure ν ∧ PlanarTarget.RotationInvariant ν ∧ Measure.map Prod.fst ν = Measure.map f PlanarTarget.Uniform01 ∧ Integrable PlanarTarget.sqNorm ν) :
      ∃! ν : Measure Plane, ∃ _ : IsProbabilityMeasure ν, Integrable sqNorm ν ∧ radial ν ∧
       ∀ u ∈ Ioo (0:ℝ) 1, (q ν u:ℂ)=normalizedProfile z L u := by
    obtain ⟨ν,hν,huniq⟩ := he
    letI := hν.1
    refine ⟨ν,⟨hν.1,hν.2.2.2,(radial_iff ν).mpr hν.2.1,(profile_iff ν z L f hc hm hf).mpr hν.2.2.1⟩,?_⟩
    rintro μ ⟨hp,hi,hr,hq⟩
    letI := hp
    exact huniq μ ⟨hp,(radial_iff μ).mp hr,(profile_iff μ z L f hc hm hf).mp hq,hi⟩
  rcases hz with ⟨hi,hr⟩|⟨hr,ht,htp⟩
  · have he : z=(z.re:ℂ) := by apply Complex.ext <;> simp [hi]
    apply auxiliary (qR L z.re)
    · exact continuous_iff_continuousAt.mpr fun u => (qR_deriv L z.re u).continuousAt
    · rcases lt_or_gt_of_ne hr with hn|hp
      · rw [← funext (qR_sign L z.re)]
        exact (qR_strict L (-z.re) hL (by linarith)).monotoneOn.mono Ioo_subset_Icc_self
      · exact (qR_strict L z.re hL hp).monotoneOn.mono Ioo_subset_Icc_self
    · intro u
      rw [he]
      exact profile_real L z.re u
    · exact PlanarFamilies.real_family_nonzero L z.re hL hr
  · have he : z=(z.im:ℂ)*Complex.I := by apply Complex.ext <;> simp [hr]
    have hn : z.im ≠ 0 := abs_pos.mp ht
    have hs : Real.sin (z.im/2) ≠ 0 := by
      rcases lt_or_gt_of_ne hn with h|h
      · rw [show z.im/2 = -(-z.im/2) by ring,Real.sin_neg]
        apply neg_ne_zero.mpr
        exact (Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -z.im/2) (by rw [abs_of_neg h] at htp; linarith [Real.pi_pos])).ne'
      · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < z.im/2) (by rw [abs_of_pos h] at htp; linarith [Real.pi_pos])).ne'
    apply auxiliary (qI L z.im)
    · exact continuous_iff_continuousAt.mpr fun u => (qI_deriv L z.im u).continuousAt
    · rcases lt_or_gt_of_ne hn with h|h
      · rw [← funext (qI_sign L z.im)]
        exact (qI_strict L (-z.im) hL (by linarith) (by rwa [abs_of_neg h] at htp)).monotoneOn.mono Ioo_subset_Icc_self
      · exact (qI_strict L z.im hL h (by rwa [abs_of_pos h] at htp)).monotoneOn.mono Ioo_subset_Icc_self
    · intro u
      rw [he] at ⊢
      simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero] using profile_imaginary L z.im u hs
    · rcases lt_or_eq_of_le htp with h|h
      · exact PlanarFamilies.imaginary_family_nonzero L z.im hL hn h
      · rcases lt_or_gt_of_ne hn with hneg|hpos
        · rw [abs_of_neg hneg] at h
          have h' : z.im = -Real.pi := by linarith
          rw [h']
          exact CircleEndpoint.endpoint_negative_exists_unique L hL
        · rw [abs_of_pos hpos] at h
          rw [h]
          exact CircleEndpoint.endpoint_exists_unique L hL
      /-
        · rw [h]
          exact CircleEndpoint.endpoint_exists_unique L hL
        · rw [h]
          exact CircleEndpoint.endpoint_negative_exists_unique L hL -/

#print axioms exists_unique_radial_profile
end UniversalExistence
