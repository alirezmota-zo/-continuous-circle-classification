import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique
open Complex MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace TargetKernel
set_option maxHeartbeats 1000000

def J : Set ℝ := Ioo (-(1/2 : ℝ)) (1/2)

theorem sinhD (a z : ℂ) (s : ℝ) :
    HasDerivAt (fun x : ℝ => a * sinh (z * (x : ℂ))) (a*z*cosh (z*(s : ℂ))) s := by
  have h := (Complex.hasDerivAt_sinh (z*(s : ℂ))).comp (s : ℂ) ((hasDerivAt_id (s : ℂ)).const_mul z)
  convert (h.const_mul a).comp_ofReal using 1 <;> first | rfl | ring

theorem coshD (a z : ℂ) (s : ℝ) :
    HasDerivAt (fun x : ℝ => a * cosh (z * (x : ℂ))) (a*z*sinh (z*(s : ℂ))) s := by
  have h := (Complex.hasDerivAt_cosh (z*(s : ℂ))).comp (s : ℂ) ((hasDerivAt_id (s : ℂ)).const_mul z)
  convert (h.const_mul a).comp_ofReal using 1 <;> first | rfl | ring

theorem im_deriv_zero {f : ℝ → ℂ} {s : ℝ} {d : ℂ} (hs : s ∈ J)
    (hr : ∀ x ∈ J, (f x).im = 0) (hd : HasDerivAt f d s) : d.im = 0 := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hd
  have he : (fun x : ℝ => (f x).im) =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨J, isOpen_Ioo.mem_nhds hs, hr⟩
  have h0 : HasDerivAt (fun x : ℝ => (f x).im) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq he
  exact h.unique h0

theorem real_square (a z : ℂ) (ha : a ≠ 0) (hz : z ≠ 0)
    (hr : ∀ s ∈ J, (a*sinh (z*(s : ℂ))).im = 0) : (z^2).im = 0 := by
  have h1 : ∀ s ∈ J, (a*z*cosh (z*(s : ℂ))).im = 0 := fun s hs => im_deriv_zero hs hr (sinhD a z s)
  have h2 : ∀ s ∈ J, (a*z*z*sinh (z*(s : ℂ))).im = 0 := fun s hs => im_deriv_zero hs h1 (coshD (a*z) z s)
  have h3 := im_deriv_zero (s := 0) (d := a*z*z*z*cosh (z*(0 : ℝ))) (by norm_num [J]) h2 (sinhD (a*z*z) z 0)
  have h0 := h1 0 (by norm_num [J])
  simp only [Complex.ofReal_zero, mul_zero, Complex.cosh_zero, mul_one] at h0 h3
  have hn : a*z ≠ 0 := mul_ne_zero ha hz
  have hreal : (a*z).re ≠ 0 := by
    intro h
    apply hn
    apply Complex.ext <;> simp [h,h0]
  have he : a*z*z*z = (a*z)*(z^2) := by ring
  rw [he, Complex.mul_im, h0, zero_mul, add_zero] at h3
  exact (mul_eq_zero.mp h3).resolve_left hreal

theorem cosine_bound (t : ℝ) :
    (∀ s ∈ J, 0 ≤ Real.cos (t*s)) ↔ |t| ≤ Real.pi := by
  constructor
  · intro h
    by_contra! ht
    have h0 : 0 < |t| := lt_trans Real.pi_pos ht
    have ht0 : t ≠ 0 := abs_pos.mp h0
    let w := min (Real.pi) ((Real.pi + |t|)/4)
    have hw1 : Real.pi/2 < w := by dsimp [w]; exact lt_min (by linarith [Real.pi_pos]) (by linarith)
    have hw2 : w ≤ Real.pi := min_le_left ..
    have hw3 : w < |t| / 2 := lt_of_le_of_lt (min_le_right ..) (by linarith)
    have hs : w/t ∈ J := by
      have hwa : |w| = w := abs_of_pos (by linarith [Real.pi_pos])
      have hlt : |w/t| < 1/2 := by rw [abs_div, hwa]; apply (div_lt_iff₀ h0).2; linarith
      exact abs_lt.mp hlt
    have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt hw1 (by linarith [Real.pi_pos] : w < Real.pi + Real.pi/2)
    have he : t*(w/t) = w := by field_simp
    have := h (w/t) hs
    rw [he] at this
    linarith
  · intro h s hs
    have hs' : |s| < 1/2 := abs_lt.mpr hs
    apply Real.cos_nonneg_of_mem_Icc
    have hh : |t*s| ≤ Real.pi/2 := by
      rw [abs_mul]
      nlinarith [abs_nonneg t, abs_nonneg s, mul_nonneg (sub_nonneg.mpr h) (abs_nonneg s), mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hs'.le)]
    exact abs_le.mp hh

theorem admissible (z : ℂ) (hz : z ≠ 0) (hr : (z^2).im = 0)
    (hc : ∀ s ∈ J, 0 ≤ (cosh (z*(s : ℂ))).re) :
    (z.im = 0 ∧ z.re ≠ 0) ∨ (z.re = 0 ∧ 0 < |z.im| ∧ |z.im| ≤ Real.pi) := by
  rw [pow_two, Complex.mul_im] at hr
  have hh : z.re = 0 ∨ z.im = 0 := mul_eq_zero.mp (by nlinarith : z.re*z.im = 0)
  rcases hh with h|h
  · right
    have hzi : z.im ≠ 0 := by intro H; apply hz; apply Complex.ext <;> simp [h,H]
    refine ⟨h, abs_pos.mpr hzi, cosine_bound z.im |>.mp ?_⟩
    intro s hs
    have he : z = (z.im : ℂ)*I := by apply Complex.ext <;> simp [h, Complex.mul_re, Complex.mul_im]
    have hmul : z*(s : ℂ) = ((z.im*s : ℝ) : ℂ)*I := by
      calc
        z*(s : ℂ) = ((z.im : ℂ)*I)*(s : ℂ) := congrArg (fun x : ℂ => x*(s : ℂ)) he
        _ = _ := by push_cast; ring
    have hh := hc s hs
    rw [hmul, Complex.cosh_mul_I, ← Complex.ofReal_cos, Complex.ofReal_re] at hh
    exact hh
  · left
    refine ⟨h, ?_⟩
    intro H; apply hz; apply Complex.ext <;> simp [h,H]

theorem density_positive (C k L r : ℝ) (hC : 0 < C) (hCL : 0 < C+k*L^2) (hr : r^2 < L^2) :
    0 < C+k*r^2 := by
  by_cases hk : 0 ≤ k
  · nlinarith [mul_nonneg hk (sq_nonneg r)]
  · have := mul_pos_of_neg_of_neg (lt_of_not_ge hk) (sub_neg.mpr hr)
    nlinarith

theorem quantile_ode (a z s : ℂ) :
    (a*z*cosh (z*s))^2 = (a*z)^2 + z^2*(a*sinh (z*s))^2 := by
  linear_combination (a*z)^2 * Complex.cosh_sq_sub_sinh_sq (z*s)


theorem derivative_nonneg {f : ℝ → ℝ} {d s : ℝ} (hs : s ∈ J)
    (hm : MonotoneOn f J) (hd : HasDerivAt f d s) : 0 ≤ d := by
  have hn : J ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  have h := hd.hasDerivWithinAt (s := J)
  rw [← h.derivWithin (uniqueDiffWithinAt_of_mem_nhds hn)]
  exact hm.derivWithin_nonneg

theorem monotone_classification (a z : ℂ) (ha : a ≠ 0) (hz : z ≠ 0)
    (hr : ∀ s ∈ J, (a*sinh (z*(s : ℂ))).im = 0)
    (hm : MonotoneOn (fun s : ℝ => (a*sinh (z*(s : ℂ))).re) J) :
    (z.im = 0 ∧ z.re ≠ 0) ∨ (z.re = 0 ∧ 0 < |z.im| ∧ |z.im| ≤ Real.pi) := by
  have h0 := im_deriv_zero (s := 0) (by norm_num [J]) hr (sinhD a z 0)
  have h1 := derivative_nonneg (s := 0) (by norm_num [J]) hm (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (sinhD a z 0))
  change 0 ≤ (a*z*cosh (z*(0 : ℂ))).re at h1
  simp only [Complex.ofReal_zero, mul_zero, Complex.cosh_zero, mul_one] at h0 h1
  have hp : 0 < (a*z).re := by
    apply lt_of_le_of_ne h1
    intro h
    exact (mul_ne_zero ha hz) (by apply Complex.ext <;> simp [← h,h0])
  apply admissible z hz (real_square a z ha hz hr)
  intro s hs
  have h := derivative_nonneg hs hm (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (sinhD a z s))
  change 0 ≤ (a*z*cosh (z*(s : ℂ))).re at h
  rw [Complex.mul_re, h0, zero_mul, sub_zero] at h
  exact nonneg_of_mul_nonneg_right h hp

theorem multiplier_normalization (a z L : ℂ) (hL : L = a*sinh (z/2))
    (h : sinh (z/2) ≠ 0) : a = L/sinh (z/2) := by
  rw [hL, mul_div_cancel_right₀ _ h]


theorem rational_integral (A B T : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (∫ w in -T..T, 1/(A+B*w^2)) =
      2 * Real.arctan (Real.sqrt (B/A)*T) / (A*Real.sqrt (B/A)) := by
  let k := Real.sqrt (B/A)
  have hk : 0 < k := Real.sqrt_pos.2 (div_pos hB hA)
  have hk2 : k^2 = B/A := Real.sq_sqrt (div_nonneg hB.le hA.le)
  have hEq : ∀ w : ℝ, A*(1+(k*w)^2) = A+B*w^2 := by
    intro w
    have hk3 : A*k^2 = B := by rw [hk2]; field_simp
    linear_combination w^2 * hk3
  have hd : ∀ w ∈ Set.uIcc (-T) T, HasDerivAt (fun x : ℝ => Real.arctan (k*x)/(A*k)) (1/(A+B*w^2)) w := by
    intro w _
    have h := ((Real.hasDerivAt_arctan (k*w)).comp w ((hasDerivAt_id w).const_mul k)).div_const (A*k)
    convert h using 1
    rw [← hEq w]
    have hne : 1 + (k*w)^2 ≠ 0 := by positivity
    field_simp
  have hi : IntervalIntegrable (fun w : ℝ => 1/(A+B*w^2)) volume (-T) T := by
    apply Continuous.intervalIntegrable
    apply continuous_const.div (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))
    intro x
    exact ne_of_gt (add_pos_of_pos_of_nonneg hA (mul_nonneg hB.le (sq_nonneg x)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  change Real.arctan (k*T)/(A*k) - Real.arctan (k*(-T))/(A*k) = _
  rw [mul_neg, Real.arctan_neg]
  ring


theorem rational_improper (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    Tendsto (fun T : ℝ => ∫ w in -T..T, 1/(A+B*w^2)) atTop
      (𝓝 (Real.pi / Real.sqrt (A*B))) := by
  let k := Real.sqrt (B/A)
  have hk : 0 < k := Real.sqrt_pos.2 (div_pos hB hA)
  have hk2 : k^2 = B/A := Real.sq_sqrt (div_nonneg hB.le hA.le)
  have hden : A*k = Real.sqrt (A*B) := by
    have h1 : (A*k)^2 = A*B := by
      calc (A*k)^2 = A^2*k^2 := by ring
        _ = A*B := by rw [hk2]; field_simp
    have h2 := Real.sq_sqrt (mul_nonneg hA.le hB.le)
    nlinarith [mul_pos hA hk, Real.sqrt_nonneg (A*B)]
  have ht : Tendsto (fun T : ℝ => Real.arctan (k*T)) atTop (𝓝 (Real.pi/2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.const_mul_atTop hk)
  have h : Tendsto (fun T : ℝ => 2*Real.arctan (k*T)/(A*k)) atTop (𝓝 ((2*(Real.pi/2))/(A*k))) :=
    (tendsto_const_nhds.mul ht).div_const (A*k)
  have h' : Tendsto (fun T : ℝ => 2*Real.arctan (k*T)/(A*k)) atTop (𝓝 (Real.pi / Real.sqrt (A*B))) := by
    convert h using 1
    rw [← hden]
    congr 1
    ring
  convert h' using 1
  funext T
  exact rational_integral A B T hA hB

#print axioms rational_improper

#print axioms rational_integral


theorem exp_factor (z s : ℂ) :
    exp (z*(s+1/2)) - exp (z*(1/2-s)) = 2*exp (z/2)*sinh (z*s) := by
  unfold Complex.sinh
  have h1 : z*(s+1/2) = z/2+z*s := by ring
  have h2 : z*(1/2-s) = z/2 + -(z*s) := by ring
  rw [h1,h2,Complex.exp_add,Complex.exp_add]
  ring

def K (z : ℂ) (u : ℝ) : ℂ := exp z - exp (z*(u : ℂ)) - exp (z*(1-(u : ℂ))) + 1

theorem KD (z : ℂ) (u : ℝ) : HasDerivAt (K z)
    (-z*(exp (z*(u : ℂ))-exp (z*(1-(u : ℂ))))) u := by
  have h1 := (Complex.hasDerivAt_exp (z*(u : ℂ))).comp (u : ℂ) ((hasDerivAt_id (u : ℂ)).const_mul z)
  have h2 := (Complex.hasDerivAt_exp (z*(1-(u : ℂ)))).comp (u : ℂ) (((hasDerivAt_const (u : ℂ) (1 : ℂ)).sub (hasDerivAt_id (u : ℂ))).const_mul z)
  have h := (((hasDerivAt_const u (exp z)).sub h1.comp_ofReal).sub h2.comp_ofReal).add_const 1
  convert h using 1 <;> ring

theorem extract_quantile (q : ℝ → ℂ) (z b : ℂ) (hq : Continuous q)
    (he : ∀ u ∈ Ioo (0 : ℝ) 1, b*K z u = (4/(Real.pi : ℂ))*(∫ x in u..1, q x))
    (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    q u = (Real.pi : ℂ)*b*z*exp (z/2)/2*sinh (z*((u : ℂ)-1/2)) := by
  have hd := (intervalIntegral.integral_hasDerivAt_left (hq.intervalIntegrable u 1) hq.stronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt).const_mul (4/(Real.pi : ℂ))
  have hkd := (KD z u).const_mul b
  have hloc : (fun t : ℝ => b*K z t) =ᶠ[𝓝 u] (fun t : ℝ => (4/(Real.pi : ℂ))*(∫ x in t..1, q x)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 1, isOpen_Ioo.mem_nhds hu, he⟩
  have hv := hkd.unique (hd.congr_of_eventuallyEq hloc)
  have hfactor := exp_factor z ((u : ℂ)-1/2)
  have h1 : (u : ℂ)-1/2+1/2 = u := by ring
  have h2 : 1/2-((u : ℂ)-1/2) = 1-(u : ℂ) := by ring
  rw [h1,h2] at hfactor
  rw [hfactor] at hv
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp at hv ⊢
  linear_combination (1/2 : ℂ) * hv

#print axioms extract_quantile
#print axioms exp_factor


theorem uniqueness_square (a z A Z : ℂ) (ha : a ≠ 0) (hz : z ≠ 0)
    (h : ∀ s ∈ J, a*sinh (z*(s : ℂ)) = A*sinh (Z*(s : ℂ))) : z^2 = Z^2 := by
  have h1 : ∀ s ∈ J, a*z*cosh (z*(s : ℂ)) = A*Z*cosh (Z*(s : ℂ)) := by
    intro s hs
    have he : (fun x : ℝ => a*sinh (z*(x : ℂ))) =ᶠ[𝓝 s] (fun x : ℝ => A*sinh (Z*(x : ℂ))) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨J,isOpen_Ioo.mem_nhds hs,h⟩
    exact (sinhD a z s).unique ((sinhD A Z s).congr_of_eventuallyEq he)
  have h2 : ∀ s ∈ J, a*z*z*sinh (z*(s : ℂ)) = A*Z*Z*sinh (Z*(s : ℂ)) := by
    intro s hs
    have he : (fun x : ℝ => a*z*cosh (z*(x : ℂ))) =ᶠ[𝓝 s] (fun x : ℝ => A*Z*cosh (Z*(x : ℂ))) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨J,isOpen_Ioo.mem_nhds hs,h1⟩
    exact (coshD (a*z) z s).unique ((coshD (A*Z) Z s).congr_of_eventuallyEq he)
  have h3 : a*z*z*z = A*Z*Z*Z := by
    have he : (fun x : ℝ => a*z*z*sinh (z*(x : ℂ))) =ᶠ[𝓝 (0 : ℝ)] (fun x : ℝ => A*Z*Z*sinh (Z*(x : ℂ))) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨J,isOpen_Ioo.mem_nhds (by norm_num [J]),h2⟩
    have hh := (sinhD (a*z*z) z 0).unique ((sinhD (A*Z*Z) Z 0).congr_of_eventuallyEq he)
    simpa only [Complex.ofReal_zero,mul_zero,Complex.cosh_zero,mul_one] using hh
  have h0 : a*z = A*Z := by simpa only [Complex.ofReal_zero,mul_zero,Complex.cosh_zero,mul_one] using h1 0 (by norm_num [J])
  apply mul_left_cancel₀ (mul_ne_zero ha hz)
  calc (a*z)*z^2 = a*z*z*z := by ring
    _ = A*Z*Z*Z := h3
    _ = (A*Z)*Z^2 := by ring
    _ = (a*z)*Z^2 := by rw [h0]

#print axioms uniqueness_square

#print axioms monotone_classification
#print axioms multiplier_normalization

#print axioms real_square
#print axioms cosine_bound
#print axioms admissible
#print axioms density_positive
#print axioms quantile_ode
end TargetKernel
