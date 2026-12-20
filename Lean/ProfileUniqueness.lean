import UniversalExistence
open MeasureTheory Set Filter
open AngularMoments UniversalEquivalence UniversalExistence QuantileBridge
noncomputable section
namespace ProfileUniqueness
set_option maxHeartbeats 1000000
theorem target_parameters (ν : Measure Plane) (z Z : ℂ) (L M : ℝ)
    (hz : UniversalScalar.admissible z) (hZ : UniversalScalar.admissible Z)
    (hL : 0<L) (hq : ∀ u ∈ Ioo (0:ℝ) 1, (q ν u:ℂ)=normalizedProfile z L u)
    (hQ : ∀ u ∈ Ioo (0:ℝ) 1, (q ν u:ℂ)=normalizedProfile Z M u) : L=M ∧ z^2=Z^2 := by
  obtain ⟨hn,hs⟩ := admissible_nonzero z hz
  obtain ⟨hN,hS⟩ := admissible_nonzero Z hZ
  have he : ∀ u ∈ Ioo (0:ℝ) 1, normalizedProfile z L u = normalizedProfile Z M u := fun u hu => (hq u hu).symm.trans (hQ u hu)
  have hc : IsClosed {u : ℝ | normalizedProfile z L u = normalizedProfile Z M u} := by
    apply isClosed_eq <;> unfold normalizedProfile <;> fun_prop
  have hh := hc.closure_subset_iff.mpr he
  have h1 : (1:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]; norm_num
  have hv := hh h1
  change normalizedProfile z L 1 = normalizedProfile Z M 1 at hv
  unfold normalizedProfile at hv
  simp only [Complex.ofReal_one] at hv
  rw [show (1:ℂ)-1/2=1/2 by ring] at hv
  rw [show z*(1/2)=z/2 by ring,show Z*(1/2)=Z/2 by ring,mul_div_cancel_right₀ _ hs,mul_div_cancel_right₀ _ hS] at hv
  refine ⟨Complex.ofReal_injective hv,?_⟩
  apply TargetKernel.uniqueness_square ((L:ℂ)/Complex.sinh (z/2)) z ((M:ℂ)/Complex.sinh (Z/2)) Z
    (div_ne_zero (Complex.ofReal_ne_zero.mpr hL.ne') hs) hn
  intro s h
  have hshift := he (s+1/2) (by unfold TargetKernel.J at h; constructor <;> linarith [h.1,h.2])
  unfold normalizedProfile at hshift
  push_cast at hshift
  rw [show (s:ℂ)+1/2-1/2=(s:ℂ) by ring] at hshift
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact hshift
#print axioms target_parameters
end ProfileUniqueness
