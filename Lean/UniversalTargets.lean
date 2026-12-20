import FullClassification
import ExplicitTargets
open MeasureTheory ProbabilityTheory Set Filter
open AngularMoments CanonicalQuantile UniversalCore UniversalEquivalence QuantileBridge
noncomputable section
namespace UniversalTargets
set_option maxHeartbeats 1000000

theorem profile_target_nonzero (ν : Measure Plane) [IsProbabilityMeasure ν] (z : ℂ) (L : ℝ)
    (hL : 0<L) (hz : UniversalScalar.admissible z)
    (hq : ∀ u ∈ Ioo (0:ℝ) 1, (q ν u:ℂ)=normalizedProfile z L u) :
    ν ≠ Measure.dirac (0,0) := by
  intro h
  obtain ⟨hn,hs⟩ := admissible_nonzero z hz
  have hq0 (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : q ν u = 0 := by
    have hh : projected ν 0 = Measure.dirac (0:ℝ) := by
      rw [UniversalExistence.projected_zero,h,Measure.map_dirac measurable_fst]
    unfold q Q
    rw [hh]
    apply le_antisymm
    · apply (quantile_le_iff _ hu).mpr
      rw [cdf_eq_real,Measure.real,Measure.dirac_apply' _ measurableSet_Iic]
      simp [hu.2.le]
    · by_contra! hlt
      have hp := (quantile_le_iff (Measure.dirac (0:ℝ)) hu).mp (le_refl (quantile _ u))
      rw [cdf_eq_real,Measure.real,Measure.dirac_apply' _ measurableSet_Iic] at hp
      simp [not_le.mpr hlt] at hp
      linarith [hu.1]
  have hzero : ∀ u ∈ Ioo (0:ℝ) 1, normalizedProfile z L u = 0 := by
    intro u hu
    rw [← hq u hu,hq0 u hu,Complex.ofReal_zero]
  have hc : IsClosed {u : ℝ | normalizedProfile z L u=0} := by apply isClosed_eq (by unfold normalizedProfile; fun_prop) continuous_const
  have hh := hc.closure_subset_iff.mpr hzero
  have h1 : (1:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]; norm_num
  have hv := hh h1
  change normalizedProfile z L 1 = 0 at hv
  unfold normalizedProfile at hv
  rw [Complex.ofReal_one,show (1:ℂ)-1/2=1/2 by ring,show z*(1/2)=z/2 by ring,mul_div_cancel_right₀ _ hs] at hv
  exact hL.ne' (Complex.ofReal_eq_zero.mp hv)

theorem universal_target_exists_unique (z : ℂ) (L : ℝ) (hL : 0<L) (hz : UniversalScalar.admissible z) :
    ∃! ν : Measure Plane, ∃ _ : IsProbabilityMeasure ν, Integrable sqNorm ν ∧ ν ≠ Measure.dirac (0,0) ∧
      ∀ μ : Measure Plane, ∀ [IsProbabilityMeasure μ], Integrable sqNorm μ →
        (↑((moment μ+moment ν)/2-FullClassification.slicedW2sq μ ν):ℂ) = multiplier z L*HullSeries.F μ z := by
  obtain ⟨ν,⟨hp,hi,hr,hq⟩,hu⟩ := UniversalExistence.exists_unique_radial_profile z L hL hz
  letI := hp
  have hne := profile_target_nonzero ν z L hL hz hq
  refine ⟨ν,⟨hp,hi,hne,(FullClassification.theorem_5_1 ν hi hne z (multiplier z L)).mpr ⟨hr,hz,L,hL,rfl,hq⟩⟩,?_⟩
  rintro μ ⟨hμ,hm,hne',H⟩
  letI := hμ
  obtain ⟨hr',_,M,hM,he,hQ⟩ := (FullClassification.theorem_5_1 μ hm hne' z (multiplier z L)).mp H
  obtain ⟨hn,hs⟩ := admissible_nonzero z hz
  have hden : (Real.pi:ℂ)*z*Complex.exp (z/2)*Complex.sinh (z/2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hn) (Complex.exp_ne_zero _)) hs
  unfold multiplier at he
  have hLM : L=M := by
    apply Complex.ofReal_injective
    field_simp [hden] at he
    exact he
  exact hu μ ⟨hμ,hm,hr',by simpa [hLM] using hQ⟩

#print axioms profile_target_nonzero
#print axioms universal_target_exists_unique
end UniversalTargets
