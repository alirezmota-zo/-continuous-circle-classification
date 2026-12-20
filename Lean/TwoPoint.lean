import AngularMoments


open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology
noncomputable section

namespace TwoPoint
open CanonicalQuantile AngularMoments

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 1000000

/-- A two-site law, defined as the independent-uniform pushforward of its Bernoulli sample. -/
def site (p u : ℝ) : Plane := if u ≤ 1-p then (0,0) else (1,0)

theorem site_measurable (p : ℝ) : Measurable (site p) := by
  unfold site
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

def source (p : ℝ) : Measure Plane := Measure.map (site p) uniform

theorem source_prob (p : ℝ) : IsProbabilityMeasure (source p) := by
  letI := uniform_prob
  constructor
  rw [source,Measure.map_apply (site_measurable p) MeasurableSet.univ,preimage_univ,measure_univ]

theorem source_moment (p : ℝ) : Integrable sqNorm (source p) := by
  letI := uniform_prob
  have hm : Measurable sqNorm := by unfold sqNorm; fun_prop
  unfold source
  apply (integrable_map_measure hm.aestronglyMeasurable (site_measurable p).aemeasurable).mpr
  apply (integrable_const (1:ℝ)).mono' (hm.comp (site_measurable p)).aestronglyMeasurable
  exact ae_of_all _ fun u => by
    change ‖sqNorm (site p u)‖ ≤ 1
    by_cases hu : u ≤ 1-p <;> simp [site,hu,sqNorm]

def step (p c u : ℝ) : ℝ := if u ≤ 1-p then 0 else c

theorem step_measurable (p c : ℝ) : Measurable (step p c) := by
  unfold step
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

def stepLaw (p c : ℝ) : Measure ℝ := Measure.map (step p c) uniform

theorem step_prob (p c : ℝ) : IsProbabilityMeasure (stepLaw p c) := by
  letI := uniform_prob
  constructor
  rw [stepLaw,Measure.map_apply (step_measurable p c) MeasurableSet.univ,preimage_univ,measure_univ]

theorem source_projected (p : ℝ) (θ : Angle) :
    projected (source p) θ = stepLaw p (Real.Angle.cos θ) := by
  rw [projected,source,Measure.map_map (proj_meas θ) (site_measurable p),stepLaw]
  congr 1
  funext u
  by_cases hu : u ≤ 1-p <;> simp [site,step,proj,hu]

theorem step_cdf (p c x : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    cdf (stepLaw p c) x =
      (if 0 ≤ x then 1-p else 0) + (if c ≤ x then p else 0) := by
  letI := step_prob p c
  have hp' : 0 < 1-p ∧ 1-p < 1 := ⟨by linarith [hp.2],by linarith [hp.1]⟩
  rw [cdf_eq_real, Measure.real, stepLaw, Measure.map_apply (step_measurable p c) measurableSet_Iic,
    uniform,Measure.restrict_apply ((step_measurable p c) measurableSet_Iic)]
  by_cases h0 : 0 ≤ x <;> by_cases hc : c ≤ x
  · have he : step p c ⁻¹' Iic x ∩ Ioo 0 1 = Ioo 0 1 := by
      ext u
      by_cases hu : u ≤ 1-p <;> simp [step,hu,h0,hc]
    rw [he,Real.volume_Ioo]
    simp [h0,hc]
  · have he : step p c ⁻¹' Iic x ∩ Ioo 0 1 = Ioc 0 (1-p) := by
      ext u
      simp only [mem_inter_iff,mem_preimage,mem_Iic,mem_Ioo,mem_Ioc]
      by_cases hu : u ≤ 1-p
      · have hlt := lt_of_le_of_lt hu hp'.2
        simp [step,hu,h0,hlt]
      · simp [step,hu,hc]
    rw [he,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal (le_of_lt hp'.1)]
    simp [h0,hc]
  · have he : step p c ⁻¹' Iic x ∩ Ioo 0 1 = Ioo (1-p) 1 := by
      ext u
      simp only [mem_inter_iff,mem_preimage,mem_Iic,mem_Ioo]
      by_cases hu : u ≤ 1-p
      · simp [step,hu,h0,not_lt_of_ge hu]
      · have hh := lt_of_not_ge hu
        simp [step,hu,hc,hh,lt_trans hp'.1 hh]
    rw [he,Real.volume_Ioo,show 1-(1-p)=p by ring,ENNReal.toReal_ofReal hp.1.le]
    simp [h0,hc]
  · have he : step p c ⁻¹' Iic x ∩ Ioo 0 1 = ∅ := by
      ext u
      by_cases hu : u ≤ 1-p <;> simp [step,hu,h0,hc]
    simp [he,h0,hc]

theorem quantile_step (p c u : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    quantile (stepLaw p c) u =
       (if u ≤ 1-p then 0 else max c 0) + (if u ≤ p then min c 0 else 0) := by
  let μ := stepLaw p c
  have hq : ∀ x : ℝ, quantile μ u ≤ x ↔ u ≤ cdf μ x := fun x => quantile_le_iff μ hu
  have hself : u ≤ cdf μ (quantile μ u) := (hq _).mp le_rfl
  have hcf (x : ℝ) := step_cdf p c x hp
  change cdf (stepLaw p c) (quantile μ u) ≥ u at hself
  by_cases hc : 0 ≤ c
  · rw [max_eq_left hc,min_eq_right hc,ite_self,add_zero]
    by_cases hx : u ≤ 1-p
    · simp only [hx,if_true]
      apply le_antisymm
      · apply (hq 0).mpr
        change u ≤ cdf (stepLaw p c) 0
        rw [hcf]
        by_cases h : c ≤ 0 <;> simp [h] <;> linarith [hp.1]
      · by_contra! h
        rw [hcf,if_neg (not_le.mpr h),if_neg (not_le.mpr (lt_of_lt_of_le h hc)),zero_add] at hself
        linarith [hu.1]
    · simp only [hx,if_false]
      apply le_antisymm
      · apply (hq c).mpr
        change u ≤ cdf (stepLaw p c) c
        rw [hcf]
        simp [hc]
        linarith [hu.2]
      · by_contra! h
        rw [hcf,if_neg (not_le.mpr h),add_zero] at hself
        split at hself <;> linarith [hu.1,lt_of_not_ge hx]
  · have hc' : c ≤ 0 := le_of_not_ge hc
    rw [max_eq_right hc',min_eq_left hc',ite_self,zero_add]
    by_cases hx : u ≤ p
    · simp only [hx,if_true]
      apply le_antisymm
      · apply (hq c).mpr
        change u ≤ cdf (stepLaw p c) c
        rw [hcf]
        simpa [hc] using hx
      · by_contra! h
        rw [hcf,if_neg (not_le.mpr (lt_of_lt_of_le h hc')),if_neg (not_le.mpr h),zero_add] at hself
        linarith [hu.1]
    · simp only [hx,if_false]
      apply le_antisymm
      · apply (hq 0).mpr
        change u ≤ cdf (stepLaw p c) 0
        rw [hcf]
        simp [hc']
        linarith [hu.2]
      · by_contra! h
        rw [hcf,if_neg (not_le.mpr h),zero_add] at hself
        split at hself <;> linarith [hu.1,lt_of_not_ge hx]

theorem projected_quantile (p u : ℝ) (hp : p ∈ Ioo (0:ℝ) 1)
    (hu : u ∈ Ioo (0:ℝ) 1) (θ : Angle) :
    Q (source p) θ u =
      (if u ≤ 1-p then 0 else max (Real.Angle.cos θ) 0) +
        (if u ≤ p then min (Real.Angle.cos θ) 0 else 0) := by
  rw [Q,source_projected]
  exact quantile_step p _ u hp hu

#print axioms source_prob
#print axioms source_moment
#print axioms source_projected
#print axioms step_cdf
#print axioms quantile_step
#print axioms projected_quantile
end TwoPoint

namespace TwoPoint
open CanonicalQuantile AngularMoments
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Integral of the positive part of cosine over the full angular probability law. -/
theorem max_cos_mean : (∫ θ : Angle, max (Real.Angle.cos θ) 0 ∂angleLaw) = 1/Real.pi := by
  let f : ℝ → ℝ := fun x => max (Real.cos x) 0
  have hf : Continuous f := by unfold f; fun_prop
  have h₁ : (∫ u in (-(Real.pi/2))..Real.pi/2, f u) = 2 := by
    calc
      _ = ∫ u in (-(Real.pi/2))..Real.pi/2, Real.cos u := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ Real.pi/2)] at hu
        exact max_eq_left (Real.cos_nonneg_of_mem_Icc hu)
      _ = _ := by rw [integral_cos,Real.sin_neg,Real.sin_pi_div_two]; norm_num
  have h₂ : (∫ u in (Real.pi/2)..(Real.pi+Real.pi/2), f u) = 0 := by
    calc
      _ = ∫ u in (Real.pi/2)..(Real.pi+Real.pi/2), (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le (by linarith [Real.pi_pos] : Real.pi/2 ≤ Real.pi+Real.pi/2)] at hu
        exact max_eq_right (Real.cos_nonpos_of_pi_div_two_le_of_le hu.1 hu.2)
      _ = _ := by simp
  have h : (∫ θ : Angle, max (Real.Angle.cos θ) 0) = 2 := by
    rw [← AddCircle.intervalIntegral_preimage (2*Real.pi) (-(Real.pi/2)) (fun θ : Angle => max (Real.Angle.cos θ) 0)]
    change (∫ u in (-(Real.pi/2))..(-(Real.pi/2)+2*Real.pi), f u) = 2
    rw [show -(Real.pi/2)+2*Real.pi = Real.pi+Real.pi/2 by ring,
      ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ (Real.pi/2)) (hf.intervalIntegrable (Real.pi/2) _),
      h₁,h₂,add_zero]
  rw [angleLaw,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,h]
  field_simp [Real.pi_ne_zero]

/-- Integral of the negative part of cosine over the full angular probability law. -/
theorem min_cos_mean : (∫ θ : Angle, min (Real.Angle.cos θ) 0 ∂angleLaw) = -1/Real.pi := by
  let f : ℝ → ℝ := fun x => min (Real.cos x) 0
  have hf : Continuous f := by unfold f; fun_prop
  have h₁ : (∫ u in (-(Real.pi/2))..Real.pi/2, f u) = 0 := by
    calc
      _ = ∫ u in (-(Real.pi/2))..Real.pi/2, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ Real.pi/2)] at hu
        exact min_eq_right (Real.cos_nonneg_of_mem_Icc hu)
      _ = _ := by simp
  have h₂ : (∫ u in (Real.pi/2)..(Real.pi+Real.pi/2), f u) = -2 := by
    calc
      _ = ∫ u in (Real.pi/2)..(Real.pi+Real.pi/2), Real.cos u := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le (by linarith [Real.pi_pos] : Real.pi/2 ≤ Real.pi+Real.pi/2)] at hu
        exact min_eq_left (Real.cos_nonpos_of_pi_div_two_le_of_le hu.1 hu.2)
      _ = _ := by
        rw [integral_cos,show Real.pi+Real.pi/2 = Real.pi/2+Real.pi by ring,Real.sin_add_pi,Real.sin_pi_div_two]
        norm_num
  have h : (∫ θ : Angle, min (Real.Angle.cos θ) 0) = -2 := by
    rw [← AddCircle.intervalIntegral_preimage (2*Real.pi) (-(Real.pi/2)) (fun θ : Angle => min (Real.Angle.cos θ) 0)]
    change (∫ u in (-(Real.pi/2))..(-(Real.pi/2)+2*Real.pi), f u) = -2
    rw [show -(Real.pi/2)+2*Real.pi = Real.pi+Real.pi/2 by ring,
      ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ (Real.pi/2)) (hf.intervalIntegrable (Real.pi/2) _),
      h₁,h₂,zero_add]
  rw [angleLaw,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,h]
  field_simp [Real.pi_ne_zero]

theorem max_cos_int : Integrable (fun θ : Angle => max (Real.Angle.cos θ) 0) angleLaw := by
  letI := angle_probability
  have hc : Continuous (fun θ : Angle => Real.Angle.cos θ) := Real.Angle.continuous_cos
  have hm : Measurable (fun θ : Angle => max (Real.Angle.cos θ) 0) := hc.measurable.max measurable_const
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun θ => by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    apply max_le
    · nlinarith [trig_norm θ,sq_nonneg (Real.Angle.sin θ)]
    · norm_num

theorem min_cos_int : Integrable (fun θ : Angle => min (Real.Angle.cos θ) 0) angleLaw := by
  letI := angle_probability
  have hc : Continuous (fun θ : Angle => Real.Angle.cos θ) := Real.Angle.continuous_cos
  have hm : Measurable (fun θ : Angle => min (Real.Angle.cos θ) 0) := hc.measurable.min measurable_const
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun θ => by
    rw [Real.norm_of_nonpos (min_le_right _ _)]
    have h : -1 ≤ Real.Angle.cos θ := by nlinarith [trig_norm θ,sq_nonneg (Real.Angle.sin θ)]
    have hh : -1 ≤ min (Real.Angle.cos θ) 0 := le_min h (by norm_num)
    linarith

/-- Exact angular average of the increasing projected quantiles of the Bernoulli source. -/
theorem mean_quantile (p u : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    (∫ θ, Q (source p) θ u ∂angleLaw) =
      (if u ≤ 1-p then 0 else 1/Real.pi) + (if u ≤ p then -1/Real.pi else 0) := by
  have he : (fun θ : Angle => Q (source p) θ u) = fun θ : Angle =>
    (if u ≤ 1-p then 0 else max (Real.Angle.cos θ) 0) +
    (if u ≤ p then min (Real.Angle.cos θ) 0 else 0) :=
      funext fun θ => projected_quantile p u hp hu θ
  rw [he]
  by_cases h₁ : u ≤ 1-p <;> by_cases h₂ : u ≤ p
  · simpa [h₁,h₂] using min_cos_mean
  · simp [h₁,h₂]
  · simp only [if_neg h₁,if_pos h₂]
    rw [integral_add max_cos_int min_cos_int,max_cos_mean,min_cos_mean]
  · simpa [h₁,h₂] using max_cos_mean

#print axioms max_cos_mean
#print axioms min_cos_mean
#print axioms mean_quantile
end TwoPoint

namespace TwoPoint
open CanonicalQuantile AngularMoments
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem upper_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
    (∫ u, (if u ≤ a then 0 else f u) ∂uniform) = ∫ u in a..1, f u := by
  have he : (fun u => if u ≤ a then 0 else f u) = (Ioi a).indicator f := by
    funext u
    by_cases hu : u ≤ a <;> simp [hu,Set.indicator,lt_of_not_ge]
  rw [he,integral_indicator measurableSet_Ioi,uniform,Measure.restrict_restrict measurableSet_Ioi]
  have hh : Ioi a ∩ Ioo (0:ℝ) 1 = Ioo a 1 := by
    ext x
    constructor
    · rintro ⟨hx,hx'⟩
      exact ⟨hx,hx'.2⟩
    · intro hx
      exact ⟨hx.1,⟨lt_trans ha.1 hx.1,hx.2⟩⟩
  rw [hh,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ha.2.le]

theorem lower_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
    (∫ u, (if u ≤ a then f u else 0) ∂uniform) = ∫ u in (0:ℝ)..a, f u := by
  have he : (fun u => if u ≤ a then f u else 0) = (Iic a).indicator f := by
    funext u
    by_cases hu : u ≤ a <;> simp [hu,Set.indicator]
  rw [he,integral_indicator measurableSet_Iic,uniform,Measure.restrict_restrict measurableSet_Iic]
  have hh : Iic a ∩ Ioo (0:ℝ) 1 = Ioc 0 a := by
    ext x
    constructor
    · rintro ⟨hx,hx'⟩
      exact ⟨hx'.1,hx⟩
    · intro hx
      exact ⟨hx.2,⟨hx.1,lt_of_le_of_lt hx.2 ha.2⟩⟩
  rw [hh,← intervalIntegral.integral_of_le ha.1.le]

theorem mean_pairing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (f : ℝ → E) (hf : Integrable f uniform) :
    (∫ u, (∫ θ, Q (source p) θ u ∂angleLaw) • f u ∂uniform) =
      (1/Real.pi) • ((∫ u in (1-p)..1, f u) - (∫ u in (0:ℝ)..p, f u)) := by
  have hp' : 1-p ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hp.2],by linarith [hp.1]⟩
  have he : (fun u => (∫ θ, Q (source p) θ u ∂angleLaw) • f u) =ᵐ[uniform]
    fun u => (1/Real.pi) • (if u ≤ 1-p then 0 else f u) -
      (1/Real.pi) • (if u ≤ p then f u else 0) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0:ℝ) 1) measurableSet_Ioo] with u hu
    rw [mean_quantile p u hp hu,show (-1:ℝ)/Real.pi = -(1/Real.pi) by ring]
    by_cases h₁ : u ≤ 1-p <;> by_cases h₂ : u ≤ p <;>
      simp [h₁,h₂,sub_eq_add_neg,add_smul,neg_smul]
  rw [integral_congr_ae he]
  have hi₁ : Integrable (fun u => if u ≤ 1-p then 0 else f u) uniform := by
    have he₁ : (fun u => if u ≤ 1-p then 0 else f u) = (Ioi (1-p)).indicator f := by
      funext u
      by_cases hu : u ≤ 1-p <;> simp [hu,Set.indicator,lt_of_not_ge]
    rw [he₁]
    exact hf.indicator measurableSet_Ioi
  have hi₂ : Integrable (fun u => if u ≤ p then f u else 0) uniform := by
    have he₂ : (fun u => if u ≤ p then f u else 0) = (Iic p).indicator f := by
      funext u
      by_cases hu : u ≤ p <;> simp [hu,Set.indicator]
    rw [he₂]
    exact hf.indicator measurableSet_Iic
  have hi₁' : Integrable (fun u => (1/Real.pi) • (if u ≤ 1-p then 0 else f u)) uniform := hi₁.smul _
  have hi₂' : Integrable (fun u => (1/Real.pi) • (if u ≤ p then f u else 0)) uniform := hi₂.smul _
  rw [integral_sub hi₁' hi₂',integral_smul,integral_smul,
    upper_integral f _ hp',lower_integral f p hp,smul_sub]

theorem antisym_interval_pairing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (f : ℝ → E)
    (hs : ∀ u ∈ Icc (0:ℝ) 1, f (1-u) = -f u) :
    (∫ u in (1-p)..1, f u) = -(∫ u in (0:ℝ)..p, f u) := by
  rw [← show (∫ u in (0:ℝ)..p, f (1-u)) = ∫ u in (1-p)..1, f u by
    rw [intervalIntegral.integral_comp_sub_left f 1,sub_zero]]
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hp.1.le] at hu
  exact hs u ⟨hu.1,le_trans hu.2 hp.2.le⟩

theorem cross_kernel (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (q : ℝ → ℝ)
    (hq : Integrable q uniform) (hs : ∀ u ∈ Icc (0:ℝ) 1, q (1-u) = -q u) :
    2*(∫ u, (∫ θ, Q (source p) θ u ∂angleLaw)*q u ∂uniform) =
      (4/Real.pi)*(∫ u in (1-p)..1, q u) := by
  change 2*(∫ u, (∫ θ, Q (source p) θ u ∂angleLaw) • q u ∂uniform) = _
  rw [mean_pairing p hp q hq,smul_eq_mul]
  have h := antisym_interval_pairing p hp q hs
  have hn : (∫ u in (0:ℝ)..p, q u) = -(∫ u in (1-p)..1, q u) := by linarith
  rw [hn]
  ring

#print axioms upper_integral
#print axioms lower_integral
#print axioms mean_pairing
#print axioms antisym_interval_pairing
#print axioms cross_kernel
end TwoPoint

namespace TwoPoint
open CanonicalQuantile AngularMoments
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def expDiff (z : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (z*(u:ℂ)) - Complex.exp (z*(1-(u:ℂ)))

theorem expDiff_antisymm (z : ℂ) (u : ℝ) : expDiff z (1-u) = -expDiff z u := by
  unfold expDiff
  rw [Complex.ofReal_sub,Complex.ofReal_one,show 1-(1-(u:ℂ))=(u:ℂ) by ring]
  ring

theorem expDiff_integrable (z : ℂ) : Integrable (expDiff z) uniform := by
  have hc : Continuous (expDiff z) := by unfold expDiff; fun_prop
  have hi := (hc.intervalIntegrable (μ := volume) 0 1).1
  exact hi.mono_set Ioo_subset_Ioc_self

theorem tail_kernel (p : ℝ) (z : ℂ) (hz : z ≠ 0) :
    z * (∫ u in (1-p)..1, expDiff z u) =
      Complex.exp z - Complex.exp (z*(p:ℂ)) - Complex.exp (z*(1-(p:ℂ))) + 1 := by
  unfold expDiff
  have h₁ : IntervalIntegrable (fun u : ℝ => Complex.exp (z*(u:ℂ))) volume (1-p) 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h₂ : IntervalIntegrable (fun u : ℝ => Complex.exp (z*(1-(u:ℂ)))) volume (1-p) 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_sub h₁ h₂]
  have h : (∫ u in (1-p)..1, Complex.exp (z*(1-(u:ℂ)))) =
      ∫ u in (0:ℝ)..p, Complex.exp (z*(u:ℂ)) := by
    simp_rw [← Complex.ofReal_one,← Complex.ofReal_sub]
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => Complex.exp (z*(u:ℂ))) 1,sub_self,show 1-(1-p)=p by ring]
  rw [h,integral_exp_mul_complex hz,integral_exp_mul_complex hz,Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,Complex.exp_zero,Complex.ofReal_sub,Complex.ofReal_one]
  field_simp [hz]
  ring

theorem evaluation_kernel (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (z : ℂ) (hz : z ≠ 0) :
    (Real.pi:ℂ)*z/2 * (∫ u in (0:ℝ)..1,
      ((∫ θ, Q (source p) θ u ∂angleLaw : ℝ):ℂ) * expDiff z u) =
      Complex.exp z - Complex.exp (z*(p:ℂ)) - Complex.exp (z*(1-(p:ℂ))) + 1 := by
  have he : (∫ u in (0:ℝ)..1, ((∫ θ, Q (source p) θ u ∂angleLaw : ℝ):ℂ) * expDiff z u)
      = ∫ u, (∫ θ, Q (source p) θ u ∂angleLaw) • expDiff z u ∂uniform := by
    rw [uniform,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    rfl
  rw [he,mean_pairing p hp _ (expDiff_integrable z)]
  have hn := antisym_interval_pairing p hp (expDiff z) (fun u _ => expDiff_antisymm z u)
  have h : (∫ u in (0:ℝ)..p, expDiff z u) = -(∫ u in (1-p)..1, expDiff z u) := by
    calc
      _ = -(-(∫ u in (0:ℝ)..p, expDiff z u)) := by rw [neg_neg]
      _ = _ := by rw [← hn]
  rw [h,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one]
  calc
    _ = z*(∫ u in (1-p)..1, expDiff z u) := by field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring
    _ = _ := tail_kernel p z hz

#print axioms expDiff_antisymm
#print axioms tail_kernel
#print axioms evaluation_kernel
end TwoPoint
