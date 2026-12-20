import UniversalExistence
open MeasureTheory Set Filter Function
noncomputable section
namespace ExplicitTargets
open PlanarTarget TargetExistence
set_option maxHeartbeats 1000000

theorem disk_profile_map {q d : ℝ → ℝ} {C k L : ℝ}
    (hC : 0 < C) (hB : 0 < C+k*L^2) (hL : 0 < L)
    (hc : Continuous q) (hm : StrictMonoOn q (Icc 0 1)) (h0 : q 0 = -L) (h1 : q 1 = L)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt q (d x) x)
    (hp : ∀ x ∈ Ioo (0:ℝ) 1, 0 < d x)
    (hode : ∀ x ∈ Ioo (0:ℝ) 1, (d x)^2 = C+k*(q x)^2) :
    Measure.map Prod.fst (diskLaw C k L)=Measure.map q Uniform01 :=
  (disk_fst_map C k L hC hB hL).trans (profile_map_density hc hm h0 h1 hd hp hode).symm

theorem real_disk_marginal (L z : ℝ) (hL : 0 < L) (hz : 0 < z) :
    Measure.map Prod.fst (diskLaw ((L*z/Real.sinh (z/2))^2) (z^2) L) = Measure.map (qR L z) Uniform01 := by
  have hsin : 0 < Real.sinh (z/2) := Real.sinh_pos_iff.mpr (by positivity)
  have hp := qR_denom_pos L z hL hz
  apply disk_profile_map (C := (L*z/Real.sinh (z/2))^2) (k := z^2) (L := L)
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

theorem imaginary_disk_marginal (L t : ℝ) (hL : 0 < L) (ht : 0 < t) (htp : t < Real.pi) :
    Measure.map Prod.fst (diskLaw ((L*t/Real.sin (t/2))^2) (-t^2) L) = Measure.map (qI L t) Uniform01 := by
  have hsin : 0 < Real.sin (t/2) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hp := qI_denom_pos L t hL ht htp
  have hp2 : 0 < (L*t/Real.sin (t/2))^2+(-t^2)*L^2 := by linarith [hp.2]
  apply disk_profile_map (C := (L*t/Real.sin (t/2))^2) (k := -t^2) (L := L)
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


theorem disk_identify (ν : Measure Plane) [IsProbabilityMeasure ν] (C k L : ℝ) (f : ℝ → ℝ)
    (hf : Measurable f) (hν : RotationInvariant ν) (hmap : Measure.map Prod.fst ν = Measure.map f Uniform01)
    (hd : Measure.map Prod.fst (diskLaw C k L) = Measure.map f Uniform01) : ν = diskLaw C k L := by
  letI := uniform01_probability
  have huniv := congrArg (fun m : Measure ℝ => m univ) hd
  change (Measure.map Prod.fst (diskLaw C k L)) univ = (Measure.map f Uniform01) univ at huniv
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,Measure.map_apply hf MeasurableSet.univ,preimage_univ,preimage_univ] at huniv
  letI hprob : IsProbabilityMeasure (diskLaw C k L) := ⟨huniv.trans (measure_univ (μ := Uniform01))⟩
  exact rotation_unique ν _ hν (disk_rotation_invariant C k L) (hmap.trans hd.symm)

theorem real_target_density (ν : Measure Plane) [IsProbabilityMeasure ν] (L z : ℝ) (hL : 0<L) (hz : 0<z)
    (hr : UniversalEquivalence.radial ν)
    (hq : ∀ u ∈ Ioo (0:ℝ) 1, (UniversalEquivalence.q ν u:ℂ) = QuantileBridge.normalizedProfile (z:ℂ) L u) :
    ν = diskLaw ((L*z/Real.sinh (z/2))^2) (z^2) L := by
  have hc := continuous_iff_continuousAt.mpr fun u => (qR_deriv L z u).continuousAt
  exact disk_identify ν _ _ _ _ hc.measurable ((UniversalExistence.radial_iff ν).mp hr)
    ((UniversalExistence.profile_iff ν _ _ _ hc ((qR_strict L z hL hz).monotoneOn.mono Ioo_subset_Icc_self)
      (UniversalExistence.profile_real L z)).mp hq) (real_disk_marginal L z hL hz)

theorem imaginary_target_density (ν : Measure Plane) [IsProbabilityMeasure ν] (L t : ℝ) (hL : 0<L) (ht : 0<t) (htp : t<Real.pi)
    (hr : UniversalEquivalence.radial ν)
    (hq : ∀ u ∈ Ioo (0:ℝ) 1, (UniversalEquivalence.q ν u:ℂ) = QuantileBridge.normalizedProfile ((t:ℂ)*Complex.I) L u) :
    ν = diskLaw ((L*t/Real.sin (t/2))^2) (-t^2) L := by
  have hc := continuous_iff_continuousAt.mpr fun u => (qI_deriv L t u).continuousAt
  have hn : Real.sin (t/2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  exact disk_identify ν _ _ _ _ hc.measurable ((UniversalExistence.radial_iff ν).mp hr)
    ((UniversalExistence.profile_iff ν _ _ _ hc ((qI_strict L t hL ht htp.le).monotoneOn.mono Ioo_subset_Icc_self)
      (fun u => UniversalExistence.profile_imaginary L t u hn)).mp hq) (imaginary_disk_marginal L t hL ht htp)

#print axioms real_target_density
#print axioms imaginary_target_density
end ExplicitTargets
