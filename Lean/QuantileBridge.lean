import Targets
open Complex MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace QuantileBridge
open TargetKernel

def profile (z b : ℂ) (u : ℝ) : ℂ := (Real.pi : ℂ)*b*z*exp (z/2)/2*sinh (z*((u : ℂ)-1/2))

theorem profile_cont (z b : ℂ) : Continuous (profile z b) := by unfold profile; fun_prop

theorem extract_ae (q : ℝ → ℝ) (z b : ℂ) (hq : IntervalIntegrable (fun x => (q x : ℂ)) volume 0 1)
    (he : ∀ u ∈ Ioo (0 : ℝ) 1, b*K z u = (4/(Real.pi : ℂ))*(∫ x in u..1, (q x : ℂ))) :
    (fun x => (q x : ℂ)) =ᵐ[volume.restrict (Ioo 0 1)] profile z b := by
  have hqr : IntervalIntegrable q volume 0 1 := by
    refine ⟨?_,?_⟩
    · simpa [Function.comp_def] using Complex.reCLM.integrable_comp hq.1
    · simpa [Function.comp_def] using Complex.reCLM.integrable_comp hq.2
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hqr.ae_hasDerivAt_integral] with u hder hu
  have hreal : HasDerivAt (fun t : ℝ => ∫ x in (1:ℝ)..t, q x) (q u) u :=
    hder (by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using Ioo_subset_Icc_self hu) 1 (by norm_num [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)])
  have h' : HasDerivAt (fun t : ℝ => ∫ x in (1:ℝ)..t, (q x : ℂ)) (q u : ℂ) u := by
    have hh := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hreal)
    simpa only [Complex.ofRealCLM_apply,intervalIntegral.integral_ofReal] using hh
  have h'' : HasDerivAt (fun t : ℝ => ∫ x in t..1, (q x : ℂ)) (-(q u : ℂ)) u := by
    convert h'.neg using 1
    funext t
    rw [intervalIntegral.integral_symm]
    rfl
  have hd := h''.const_mul (4/(Real.pi : ℂ))
  have hkd := (KD z u).const_mul b
  have hloc : (fun t : ℝ => b*K z t) =ᶠ[𝓝 u] (fun t : ℝ => (4/(Real.pi : ℂ))*(∫ x in t..1, (q x : ℂ))) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 1, isOpen_Ioo.mem_nhds hu, he⟩
  have hv := hkd.unique (hd.congr_of_eventuallyEq hloc)
  have hfactor := exp_factor z ((u : ℂ)-1/2)
  have h1 : (u : ℂ)-1/2+1/2 = u := by ring
  have h2 : 1/2-((u : ℂ)-1/2) = 1-(u : ℂ) := by ring
  rw [h1,h2] at hfactor
  rw [hfactor] at hv
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold profile
  field_simp at hv ⊢
  linear_combination (1/2 : ℂ) * hv

#print axioms extract_ae
end QuantileBridge

namespace QuantileBridge
open TargetKernel

theorem good_interval (q : ℝ → ℝ) (f : ℝ → ℂ)
    (h : (fun x => (q x : ℂ)) =ᵐ[volume.restrict (Ioo 0 1)] f)
    (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) : ∃ x ∈ Ioo a b, (q x : ℂ) = f x := by
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo,ae_iff] at h
  by_contra! hn
  have hsub : Ioo a b ⊆ {x | ¬ (x ∈ Ioo (0:ℝ) 1 → (q x : ℂ) = f x)} := by
    intro x hx
    exact fun hh => hn x hx (hh ⟨lt_of_le_of_lt ha hx.1,lt_of_lt_of_le hx.2 hb⟩)
  have hm := measure_mono (μ := (volume : Measure ℝ)) hsub
  rw [h,Real.volume_Ioo] at hm
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))) hm

theorem continuous_rep_pointwise (q : ℝ → ℝ) (f : ℝ → ℂ) (hm : MonotoneOn q (Ioo 0 1)) (hf : Continuous f)
    (h : (fun x => (q x : ℂ)) =ᵐ[volume.restrict (Ioo 0 1)] f) (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : (q u : ℂ) = f u := by
  have hr : Continuous (fun x => (f x).re) := Complex.continuous_re.comp hf
  have hi : Continuous (fun x => (f x).im) := Complex.continuous_im.comp hf
  have hgR : ∀ δ > 0, ∃ v ∈ Ioo (0:ℝ) 1, u < v ∧ dist v u < δ ∧ (q v : ℂ) = f v := by
    intro δ hδ
    obtain ⟨v,hv,he⟩ := good_interval q f h u (min 1 (u+δ)) hu.1.le (min_le_left _ _) (lt_min hu.2 (by linarith))
    refine ⟨v,⟨lt_trans hu.1 hv.1,lt_of_lt_of_le hv.2 (min_le_left _ _)⟩,hv.1,?_,he⟩
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv.1.le)]
    linarith [lt_of_lt_of_le hv.2 (min_le_right _ _)]
  have hgL : ∀ δ > 0, ∃ v ∈ Ioo (0:ℝ) 1, v < u ∧ dist v u < δ ∧ (q v : ℂ) = f v := by
    intro δ hδ
    obtain ⟨v,hv,he⟩ := good_interval q f h (max 0 (u-δ)) u (le_max_left _ _) hu.2.le (max_lt hu.1 (by linarith))
    refine ⟨v,⟨lt_of_le_of_lt (le_max_left _ _) hv.1,lt_trans hv.2 hu.2⟩,hv.2,?_,he⟩
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hv.2.le)]
    linarith [lt_of_le_of_lt (le_max_right _ _) hv.1]
  have hre : q u = (f u).re := by
    apply le_antisymm
    · by_contra! hn
      obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hr.continuousAt (q u-(f u).re) (by linarith)
      obtain ⟨v,hv,huv,hvd,he⟩ := hgR δ hδ
      have hc := hh hvd
      change dist (f v).re (f u).re < q u-(f u).re at hc
      rw [Real.dist_eq,abs_lt] at hc
      have hqr := congrArg Complex.re he
      rw [Complex.ofReal_re] at hqr
      linarith [hm hu hv huv.le,hc.2]
    · by_contra! hn
      obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hr.continuousAt ((f u).re-q u) (by linarith)
      obtain ⟨v,hv,hvu,hvd,he⟩ := hgL δ hδ
      have hc := hh hvd
      change dist (f v).re (f u).re < (f u).re-q u at hc
      rw [Real.dist_eq,abs_lt] at hc
      have hqr := congrArg Complex.re he
      rw [Complex.ofReal_re] at hqr
      linarith [hm hv hu hvu.le,hc.1]
  have him : (f u).im = 0 := by
    by_contra hn
    obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hi.continuousAt |(f u).im| (abs_pos.mpr hn)
    obtain ⟨v,hv,huv,hvd,he⟩ := hgR δ hδ
    have hc := hh hvd
    have hqi := congrArg Complex.im he
    rw [Complex.ofReal_im] at hqi
    change dist (f v).im (f u).im < |(f u).im| at hc
    rw [← hqi,Real.dist_eq,zero_sub,abs_neg] at hc
    exact (lt_irrefl _ hc)
  apply Complex.ext
  · simpa using hre
  · simpa using him.symm

theorem extract_monotone (q : ℝ → ℝ) (z b : ℂ) (hm : MonotoneOn q (Ioo 0 1)) (hq : IntervalIntegrable (fun x => (q x : ℂ)) volume 0 1)
    (he : ∀ u ∈ Ioo (0 : ℝ) 1, b*K z u = (4/(Real.pi : ℂ))*(∫ x in u..1, (q x : ℂ))) :
    ∀ u ∈ Ioo (0:ℝ) 1, (q u : ℂ) = profile z b u :=
  continuous_rep_pointwise q (profile z b) hm (profile_cont z b) (extract_ae _ z b hq he)
#print axioms extract_ae
#print axioms continuous_rep_pointwise
#print axioms extract_monotone
end QuantileBridge

namespace QuantileBridge
open TargetKernel

def normalizedProfile (z : ℂ) (L : ℝ) (u : ℝ) : ℂ := L*sinh (z*((u : ℂ)-1/2))/sinh (z/2)

def multiplier (z : ℂ) (L : ℝ) : ℂ := 2*(L : ℂ)/((Real.pi : ℂ)*z*exp (z/2)*sinh (z/2))

theorem normalization (z b : ℂ) (L : ℝ) (hL : 0 < L) (hz : z ≠ 0) (he : profile z b 1 = (L : ℂ)) :
    b = multiplier z L ∧ profile z b = normalizedProfile z L := by
  have hs : sinh (z/2) ≠ 0 := by
    intro h
    have hp : profile z b 1 = 0 := by unfold profile; rw [show (↑(1:ℝ):ℂ)-1/2=1/2 by norm_num,show z*(1/2)=z/2 by ring,h,mul_zero]
    rw [hp] at he
    exact (Complex.ofReal_ne_zero.mpr hL.ne') he.symm
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hb : b = multiplier z L := by
    unfold profile at he
    rw [show (↑(1:ℝ):ℂ)-1/2=1/2 by norm_num,show z*(1/2)=z/2 by ring] at he
    unfold multiplier
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hp hz) (Complex.exp_ne_zero _)) hs)).mpr
    linear_combination 2*he
  refine ⟨hb,?_⟩
  rw [hb]
  funext u
  unfold profile normalizedProfile multiplier
  field_simp [hp,hz,hs,Complex.exp_ne_zero]


def profileEvaluation (Q : ℝ → ℂ) (z : ℂ) : ℂ := (Real.pi : ℂ)*z/2 * ∫ u in (0:ℝ)..1, Q u*(exp (z*(u : ℂ))-exp (z*(1-(u : ℂ))))

theorem scalar_sufficiency (Q : ℝ → ℂ) (z : ℂ) (L : ℝ) (hz : z ≠ 0) (hs : sinh (z/2) ≠ 0) :
    multiplier z L * profileEvaluation Q z = 2*∫ u in (0:ℝ)..1, Q u*normalizedProfile z L u := by
  unfold profileEvaluation
  rw [← mul_assoc,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  have hh := exp_factor z ((u : ℂ)-1/2)
  have h1 : (u : ℂ)-1/2+1/2 = u := by ring
  have h2 : 1/2-((u : ℂ)-1/2) = 1-(u : ℂ) := by ring
  rw [h1,h2] at hh
  dsimp only
  rw [hh]
  unfold multiplier normalizedProfile
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hp,hz,hs,Complex.exp_ne_zero]

#print axioms normalization
#print axioms scalar_sufficiency
end QuantileBridge
