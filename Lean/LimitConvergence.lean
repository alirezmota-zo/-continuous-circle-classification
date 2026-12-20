import LimitDisk
open Filter Set
open scoped Topology
noncomputable section
namespace LimitConvergence
open LimitDisk TargetExistence

theorem normalized_slope (f : ℝ → ℝ) (h0 : f 0 = 0) (hd : HasDerivAt f 1 0) (a : ℝ) :
    Tendsto (fun z : ℝ => f (z*a)/z) (𝓝[≠] 0) (𝓝 a) := by
  have hda : HasDerivAt f 1 ((fun z : ℝ => z*a) 0) := by simpa using hd
  have h := hda.comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).mul_const a)
  change HasDerivAt (fun z => f (z*a)) (1*(1*a)) 0 at h
  simp only [one_mul] at h
  have hh := h.tendsto_slope_zero
  convert hh using 1
  funext z
  simp [h0,div_eq_mul_inv,mul_comm]

theorem limit_quantile (f : ℝ → ℝ) (h0 : f 0=0) (hd : HasDerivAt f 1 0) (L u : ℝ) :
    Tendsto (fun z : ℝ => L*f (z*(u-1/2))/f (z/2)) (𝓝[≠] 0) (𝓝 (profile L u)) := by
  have h₁ := normalized_slope f h0 hd (u-1/2)
  have h₂ := normalized_slope f h0 hd (1/2)
  have hc : Tendsto (fun _ : ℝ => L) (𝓝[≠] 0) (𝓝 L) := tendsto_const_nhds
  have h := (hc.mul h₁).div h₂ (by norm_num : (1/2:ℝ) ≠ 0)
  have H : L*(u-1/2)/(1/2)=profile L u := by unfold profile; ring
  rw [H] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z ≠ 0 := hz
  change L * (f (z*(u-1/2))/z) / (f (z*(1/2))/z) = _
  rw [show z*(1/2)=z/2 by ring]
  by_cases hh : f (z/2)=0
  · simp [hh]
  · field_simp

theorem real_profile_limit (L u : ℝ) :
    Tendsto (fun z => qR L z u) (𝓝[≠] 0) (𝓝 (profile L u)) :=
  limit_quantile Real.sinh (by simp) (by simpa using Real.hasDerivAt_sinh 0) L u

theorem imag_profile_limit (L u : ℝ) :
    Tendsto (fun z => qI L z u) (𝓝[≠] 0) (𝓝 (profile L u)) :=
  limit_quantile Real.sin (by simp) (by simpa using Real.hasDerivAt_sin 0) L u

theorem param_limit (f : ℝ → ℝ) (h0 : f 0=0) (hd : HasDerivAt f 1 0) (L : ℝ) :
    Tendsto (fun z : ℝ => (L*z/f (z/2))^2) (𝓝[≠] 0) (𝓝 ((2*L)^2)) := by
  have h₂ := normalized_slope f h0 hd (1/2)
  have hc : Tendsto (fun _ : ℝ => L) (𝓝[≠] 0) (𝓝 L) := tendsto_const_nhds
  have h := (hc.div h₂ (by norm_num : (1/2:ℝ) ≠ 0)).pow 2
  have H : L/(1/2) = 2*L := by ring
  rw [H] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z ≠ 0 := hz
  change (L/(f (z*(1/2))/z))^2=_
  rw [show z*(1/2)=z/2 by ring]
  by_cases hh : f (z/2)=0
  · simp [hh]
  · field_simp

theorem general_density_limit (C k : ℝ → ℝ) (L : ℝ) (hL : 0<L) (r2 : ℝ) (hr : r2<L^2)
    (hC : Tendsto C (𝓝[≠] 0) (𝓝 ((2*L)^2))) (hk : Tendsto k (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun z => Real.sqrt (C z+k z*L^2)/(Real.pi*(C z+k z*r2)*Real.sqrt (L^2-r2)))
      (𝓝[≠] 0) (𝓝 (1/(2*Real.pi*L*Real.sqrt (L^2-r2)))) := by
  have hc1 : Tendsto (fun z => C z+k z*L^2) (𝓝[≠] 0) (𝓝 ((2*L)^2)) := by
    simpa using hC.add (hk.mul_const (L^2))
  have hc2 : Tendsto (fun z => C z+k z*r2) (𝓝[≠] 0) (𝓝 ((2*L)^2)) := by
    simpa using hC.add (hk.mul_const r2)
  have hn := (Real.continuous_sqrt.continuousAt.tendsto.comp hc1)
  have hden := (hc2.const_mul Real.pi).mul_const (Real.sqrt (L^2-r2))
  have hs : 0 < Real.sqrt (L^2-r2) := Real.sqrt_pos.2 (sub_pos.2 hr)
  have hne : Real.pi*(2*L)^2*Real.sqrt (L^2-r2) ≠ 0 := by positivity
  have h := hn.div hden hne
  change Tendsto (fun z => Real.sqrt (C z+k z*L^2)/(Real.pi*(C z+k z*r2)*Real.sqrt (L^2-r2))) _ _ at h
  rw [Real.sqrt_sq_eq_abs,abs_of_pos (show 0<2*L by positivity)] at h
  have he : 2*L/(Real.pi*(2*L)^2*Real.sqrt (L^2-r2)) = 1/(2*Real.pi*L*Real.sqrt (L^2-r2)) := by
    field_simp [ne_of_gt hL,Real.pi_ne_zero,ne_of_gt (Real.sqrt_pos.2 (sub_pos.2 hr))]
  rwa [he] at h

theorem real_density_limit (L : ℝ) (hL : 0<L) (r2 : ℝ) (hr : r2<L^2) :
    let C := fun z : ℝ => (L*z/Real.sinh (z/2))^2
    let k := fun z : ℝ => z^2
    Tendsto (fun z => Real.sqrt (C z+k z*L^2)/(Real.pi*(C z+k z*r2)*Real.sqrt (L^2-r2)))
      (𝓝[≠] 0) (𝓝 (1/(2*Real.pi*L*Real.sqrt (L^2-r2)))) := by
  dsimp
  apply general_density_limit _ _ L hL r2 hr
  · exact param_limit Real.sinh (by simp) (by simpa using Real.hasDerivAt_sinh 0) L
  · have h : Tendsto (fun z : ℝ => z ^ 2) (𝓝[≠] 0) (𝓝 ((0:ℝ)^2)) := (tendsto_id.mono_left nhdsWithin_le_nhds).pow 2
    simpa using h

theorem imag_density_limit (L : ℝ) (hL : 0<L) (r2 : ℝ) (hr : r2<L^2) :
    let C := fun z : ℝ => (L*z/Real.sin (z/2))^2
    let k := fun z : ℝ => -z^2
    Tendsto (fun z => Real.sqrt (C z+k z*L^2)/(Real.pi*(C z+k z*r2)*Real.sqrt (L^2-r2)))
      (𝓝[≠] 0) (𝓝 (1/(2*Real.pi*L*Real.sqrt (L^2-r2)))) := by
  dsimp
  apply general_density_limit _ _ L hL r2 hr
  · exact param_limit Real.sin (by simp) (by simpa using Real.hasDerivAt_sin 0) L
  · have h : Tendsto (fun z : ℝ => -(z ^ 2)) (𝓝[≠] 0) (𝓝 (-((0:ℝ)^2))) := ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).neg
    simpa using h

#print axioms real_density_limit
#print axioms imag_density_limit
#print axioms real_profile_limit
#print axioms imag_profile_limit
#print axioms param_limit
end LimitConvergence
