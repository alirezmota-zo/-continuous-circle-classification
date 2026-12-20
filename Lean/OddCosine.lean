import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unnecessarySimpa false
namespace OddCosine

local instance : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩

def coeff (q : ℝ → ℝ) (k : ℤ) : ℝ :=
  ∫ x in (0:ℝ)..1, q x * Real.cos ((k:ℝ)*Real.pi*x)

def evenExtension (q : ℝ → ℝ) (x : ℝ) : ℂ := (q |x| : ℂ)

def circleExtension (q : ℝ → ℝ) : AddCircle (2:ℝ) → ℂ :=
  AddCircle.liftIoc (2:ℝ) (-1) (evenExtension q)

private theorem integral_congr_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (he : EqOn f g (Ioc a b)) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact setIntegral_congr_fun measurableSet_Ioc he
theorem reflected_interval {E : Type*} [NormedAddCommGroup E]
    (g : ℝ → E) (h : IntervalIntegrable g volume 0 1) :
    IntervalIntegrable (fun x => g |x|) volume (-1) 1 := by
  have hn : IntervalIntegrable (fun x => g (-x)) volume (-1) 0 := by
    simpa using (h.comp_sub_left 0 (by finiteness)).symm
  have h1 : IntervalIntegrable (fun x => g |x|) volume (-1) 0 := by
    apply IntervalIntegrable.congr _ hn
    intro x hx
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at hx
    simp only [abs_of_nonpos hx.2]
  have h2 : IntervalIntegrable (fun x => g |x|) volume 0 1 := by
    apply IntervalIntegrable.congr _ h
    intro x hx
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    simp only [abs_of_pos hx.1]
  exact h1.trans h2

theorem even_integral (g : ℝ → ℝ) (h : IntervalIntegrable g volume 0 1) :
    (∫ x in (-1:ℝ)..1, g |x|) = 2 * ∫ x in (0:ℝ)..1, g x := by
  have hn : IntervalIntegrable (fun x => g (-x)) volume (-1) 0 := by
    simpa using (h.comp_sub_left 0 (by finiteness)).symm
  have h1 : IntervalIntegrable (fun x => g |x|) volume (-1) 0 := by
    apply IntervalIntegrable.congr _ hn
    intro x hx
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at hx
    simp only [abs_of_nonpos hx.2]
  have h2 : IntervalIntegrable (fun x => g |x|) volume 0 1 := by
    apply IntervalIntegrable.congr _ h
    intro x hx
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    simp only [abs_of_pos hx.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have e1 : (∫ x in (-1:ℝ)..0, g |x|) = ∫ x in (-1:ℝ)..0, g (-x) := by
    apply integral_congr_Ioc (by norm_num)
    intro x hx
    simp only [abs_of_nonpos hx.2]
  have e2 : (∫ x in (0:ℝ)..1, g |x|) = ∫ x in (0:ℝ)..1, g x := by
    apply integral_congr_Ioc (by norm_num)
    intro x hx
    simp only [abs_of_pos hx.1]
  rw [e1,e2,intervalIntegral.integral_comp_neg]
  simp; ring

theorem circle_memLp (q : ℝ → ℝ) (hq : Measurable q)
    (hs : IntervalIntegrable (fun x => q x ^ 2) volume 0 1) :
    MemLp (circleExtension q) 2 AddCircle.haarAddCircle := by
  have hi := reflected_interval (fun x => q x ^ 2) hs
  have hmeas : Measurable (evenExtension q) :=
    Complex.continuous_ofReal.measurable.comp (hq.comp continuous_abs.measurable)
  have hlp : MemLp (evenExtension q) 2 (volume.restrict (Ioc (-1:ℝ) 1)) := by
    apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr
    have h : Integrable (fun x : ℝ => q |x| ^ 2) (volume.restrict (Ioc (-1:ℝ) 1)) := hi.1
    simpa [evenExtension, sq_abs, Real.norm_eq_abs] using h
  have hlp' : MemLp (evenExtension q) 2 (volume.restrict (Ioc (-1:ℝ) (-1+2))) := by
    simpa only [show (-1:ℝ)+2=1 by norm_num] using hlp
  exact hlp'.memLp_liftIoc.haarAddCircle

theorem circle_energy (q : ℝ → ℝ)
    (hs : IntervalIntegrable (fun x => q x ^ 2) volume 0 1) :
    (∫ x : AddCircle (2:ℝ), ‖circleExtension q x‖^2 ∂AddCircle.haarAddCircle)
      = ∫ x in (0:ℝ)..1, q x^2 := by
  rw [AddCircle.integral_haarAddCircle,
      ← AddCircle.intervalIntegral_preimage 2 (-1)]
  simp only [show (-1:ℝ)+2=1 by norm_num]
  have he : (∫ x in (-1:ℝ)..1, ‖circleExtension q (x:AddCircle (2:ℝ))‖^2) =
      ∫ x in (-1:ℝ)..1, q |x| ^ 2 := by
    apply integral_congr_Ioc (by norm_num)
    intro x hx
    have hmem : x ∈ Ioc (-1:ℝ) (-1+2) := ⟨hx.1, by linarith [hx.2]⟩
    dsimp only
    rw [circleExtension, AddCircle.liftIoc_coe_apply hmem]
    simp [evenExtension, sq_abs, Real.norm_eq_abs]
  rw [he,even_integral (fun x => q x ^ 2) hs]
  simp [smul_eq_mul]

def kernel (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((-(n:ℂ)) * (Real.pi:ℂ) * (x:ℂ) * Complex.I)

theorem kernel_sum (n : ℤ) (x : ℝ) :
    kernel n x + kernel n (-x) = 2 * (Real.cos ((n:ℝ)*Real.pi*x):ℂ) := by
  unfold kernel
  rw [Complex.ofReal_cos, Complex.cos]
  push_cast
  rw [show (-(n:ℂ)) * (Real.pi:ℂ) * (-x:ℂ) * Complex.I =
      (n:ℂ) * (Real.pi:ℂ) * x * Complex.I by ring,
      show (-(n:ℂ)) * (Real.pi:ℂ) * x * Complex.I =
      -((n:ℂ) * (Real.pi:ℂ) * x) * Complex.I by ring]
  ring

theorem circle_coeff (q : ℝ → ℝ)
    (h : IntervalIntegrable q volume 0 1) (n : ℤ) :
    fourierCoeff (circleExtension q) n = (coeff q n : ℂ) := by
  have hc : IntervalIntegrable (fun x : ℝ => (q x : ℂ)) volume 0 1 := by
    apply h.mono_fun
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable h.aestronglyMeasurable_restrict_uIoc
    · filter_upwards with x
      simp
  have hn : IntervalIntegrable (fun x : ℝ => (q (-x) : ℂ)) volume (-1) 0 := by
    simpa using (hc.comp_sub_left 0 (by finiteness)).symm
  have hp1 : IntervalIntegrable (fun x => kernel n x * (q x : ℂ)) volume 0 1 :=
    hc.continuousOn_mul (by unfold kernel; fun_prop)
  have hm1 : IntervalIntegrable (fun x => kernel n x * (q (-x) : ℂ)) volume (-1) 0 :=
    hn.continuousOn_mul (by unfold kernel; fun_prop)
  have hm2 : IntervalIntegrable (fun x => kernel n (-x) * (q x : ℂ)) volume 0 1 :=
    hc.continuousOn_mul (by unfold kernel; fun_prop)
  have hneg : IntervalIntegrable (fun x => kernel n x * evenExtension q x) volume (-1) 0 := by
    apply IntervalIntegrable.congr _ hm1
    intro x hx
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at hx
    simp [evenExtension,abs_of_nonpos hx.2]
  have hpos : IntervalIntegrable (fun x => kernel n x * evenExtension q x) volume 0 1 := by
    apply IntervalIntegrable.congr _ hp1
    intro x hx
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    simp [evenExtension,abs_of_pos hx.1]
  rw [fourierCoeff_eq_intervalIntegral _ _ (-1)]
  simp only [show (-1:ℝ)+2=1 by norm_num]
  have he : (∫ x in (-1:ℝ)..1,
      fourier (-n) (x:AddCircle (2:ℝ)) • circleExtension q (x:AddCircle (2:ℝ)))
      = ∫ x in (-1:ℝ)..1, kernel n x * evenExtension q x := by
    apply integral_congr_Ioc (by norm_num)
    intro x hx
    have hmem : x ∈ Ioc (-1:ℝ) (-1+2) := ⟨hx.1, by linarith [hx.2]⟩
    dsimp only
    rw [circleExtension, AddCircle.liftIoc_coe_apply hmem, fourier_coe_apply, smul_eq_mul]
    congr 1
    unfold kernel
    push_cast
    congr 1
    ring
  rw [he, ← intervalIntegral.integral_add_adjacent_intervals hneg hpos]
  have h1 : (∫ x in (-1:ℝ)..0, kernel n x * evenExtension q x) =
      ∫ x in (-1:ℝ)..0, kernel n x * (q (-x) : ℂ) := by
    apply integral_congr_Ioc (by norm_num)
    intro x hx
    simp [evenExtension,abs_of_nonpos hx.2]
  have h2 : (∫ x in (0:ℝ)..1, kernel n x * evenExtension q x) =
      ∫ x in (0:ℝ)..1, kernel n x * (q x : ℂ) := by
    apply integral_congr_Ioc (by norm_num)
    intro x hx
    simp [evenExtension,abs_of_pos hx.1]
  rw [h1,h2]
  have hr : (∫ x in (-1:ℝ)..0, kernel n x * (q (-x):ℂ)) =
      ∫ x in (0:ℝ)..1, kernel n (-x) * (q x:ℂ) := by
    simpa using (intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1)
      (fun x : ℝ => kernel n x * (q (-x):ℂ))).symm
  rw [hr, ← intervalIntegral.integral_add hm2 hp1]
  have h3 : (∫ x in (0:ℝ)..1, kernel n (-x)*(q x:ℂ) + kernel n x*(q x:ℂ))
      = ∫ x in (0:ℝ)..1, (2:ℂ) * (q x * Real.cos ((n:ℝ)*Real.pi*x) : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [← add_mul, add_comm (kernel n (-x)), kernel_sum]
    push_cast
    ring
  rw [h3,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_ofReal]
  unfold coeff
  simp

theorem cosine_parseval_int (q : ℝ → ℝ) (hq : Measurable q)
    (h : IntervalIntegrable q volume 0 1)
    (hs : IntervalIntegrable (fun x => q x^2) volume 0 1) :
    HasSum (fun n : ℤ => coeff q n ^ 2) (∫ x in (0:ℝ)..1, q x^2) := by
  let hm := circle_memLp q hq hs
  let f := hm.toLp (circleExtension q)
  have e : (fun x => f x) =ᵐ[AddCircle.haarAddCircle] circleExtension q := hm.coeFn_toLp
  have hc (n : ℤ) : fourierCoeff f n = (coeff q n : ℂ) := by
    rw [fourierCoeff_congr_ae e, circle_coeff q h n]
  have he : (∫ x : AddCircle (2:ℝ), ‖f x‖^2 ∂AddCircle.haarAddCircle)
      = ∫ x in (0:ℝ)..1, q x^2 := by
    rw [← circle_energy q hs]
    apply integral_congr_ae
    filter_upwards [e] with x hx
    rw [hx]
  have H := hasSum_sq_fourierCoeff f
  rw [he] at H
  convert H using 1
  funext n
  simp [hc, sq_abs, Real.norm_eq_abs]

theorem coeff_even_index (q : ℝ → ℝ)
    (ha : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), q (1-x) = -q x)
    (n : ℕ) : coeff q (2*(n:ℤ)) = 0 := by
  let g : ℝ → ℝ := fun x => q x * Real.cos (((2*(n:ℤ):ℤ):ℝ)*Real.pi*x)
  have E : (∫ x in (0:ℝ)..1, g (1-x)) = ∫ x in (0:ℝ)..1, g x := by
    simpa using intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1) g 1
  have hq : (fun x : ℝ => g (1-x)) =ᵐ[volume.restrict (uIoc (0:ℝ) 1)] fun x => -g x := by
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1),
      Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo (0:ℝ) 1 =ᵐ[volume] Ioc 0 1).symm]
    filter_upwards [ha] with x hx
    dsimp [g]
    rw [hx]
    push_cast
    rw [show 2*(n:ℝ)*Real.pi*(1-x) = ((2*n:ℕ):ℝ)*Real.pi - 2*(n:ℝ)*Real.pi*x by push_cast; ring]
    rw [Real.cos_nat_mul_pi_sub,pow_mul]
    norm_num
  rw [intervalIntegral.integral_congr_ae_restrict hq,intervalIntegral.integral_neg] at E
  change (∫ x in (0:ℝ)..1, g x) = 0
  linarith

theorem coeff_neg (q : ℝ → ℝ) (n : ℤ) :
    coeff q (-n) = coeff q n := by
  unfold coeff
  apply intervalIntegral.integral_congr
  intro x _
  push_cast
  rw [show -(n:ℝ)*Real.pi*x = -((n:ℝ)*Real.pi*x) by ring,Real.cos_neg]

theorem odd_cosine_parseval (q : ℝ → ℝ) (hq : Measurable q)
    (h : IntervalIntegrable q volume 0 1)
    (hs : IntervalIntegrable (fun x => q x^2) volume 0 1)
    (ha : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), q (1-x) = -q x) :
    HasSum (fun j : ℕ => (-2 * coeff q (2*(j:ℤ)+1))^2)
      (2 * ∫ x in (0:ℝ)..1, q x^2) := by
  have H := cosine_parseval_int q hq h hs
  let f : ℤ → ℝ := fun n => coeff q n ^ 2
  have sf : Summable f := H.summable
  let a : ℕ → ℝ := fun j => coeff q (2*(j:ℤ)+1)^2
  have sa : Summable a := sf.comp_injective (show Function.Injective (fun j : ℕ => 2*(j:ℤ)+1) by intro i j hij; change 2*(i:ℤ)+1 = 2*(j:ℤ)+1 at hij; omega)
  have sf0 : Summable (fun n : ℕ => f (n:ℤ)) := (summable_int_iff_summable_nat_and_neg.mp sf).1
  have sf1 : Summable (fun n : ℕ => f (-((n:ℤ)+1))) := (summable_int_iff_summable_nat_and_neg_add_zero.mp sf).2
  have se : ∀ n : ℕ, f (2*(n:ℤ)) = 0 := by
    intro n
    simp [f, coeff_even_index q ha]
  have sneg : ∀ n : ℤ, f (-n) = f n := by intro n; simp [f,coeff_neg]
  have hsplit : (∑' n : ℤ, f n) = 2 * ∑' n : ℕ, a n := by
    rw [tsum_of_nat_of_neg_add_one sf0 sf1]
    have he0 : Summable (fun n : ℕ => f ((2*n:ℕ):ℤ)) :=
      sf0.comp_injective (show Function.Injective (fun n : ℕ => 2*n) by intro i j hij; change 2*i=2*j at hij; omega)
    have ho0 : Summable (fun n : ℕ => f ((2*n+1:ℕ):ℤ)) :=
      sf0.comp_injective (show Function.Injective (fun n : ℕ => 2*n+1) by intro i j hij; change 2*i+1=2*j+1 at hij; omega)
    have e0 := tsum_even_add_odd (f := fun n : ℕ => f (n:ℤ)) he0 ho0
    have ez : (∑' n : ℕ, f ((2*n:ℕ):ℤ)) = 0 := by
      calc _ = ∑' n : ℕ, (0:ℝ) := by
              apply tsum_congr
              intro n
              push_cast
              exact se n
           _ = 0 := by simp
    rw [ez,zero_add] at e0
    have e1 : (∑' n : ℕ, f ((2*n+1:ℕ):ℤ)) = ∑' n : ℕ, a n := by
      apply tsum_congr
      intro n
      simp [f,a]
    rw [e1] at e0
    have e2 : (∑' n : ℕ, f (-((n:ℤ)+1))) = ∑' n : ℕ, f ((n:ℤ)+1) := tsum_congr fun n => sneg _
    rw [← e0,e2]
    have e3 := sf0.sum_add_tsum_nat_add 1
    have hz0 : f 0 = 0 := by simpa using se 0
    simp [hz0] at e3
    have e4 : (∑' n : ℕ, f ((n:ℤ)+1)) = ∑' n : ℕ, a n := by
      rw [← e0] at e3
      simpa using e3
    rw [e4]
    ring
  have hT : (∑' n : ℤ, f n) = ∫ x in (0:ℝ)..1, q x^2 := H.tsum_eq
  have Ha := sa.hasSum
  have Hscaled := Ha.mul_left 4
  have eqsum : 4 * (∑' n : ℕ, a n) = 2 * ∫ x in (0:ℝ)..1, q x^2 := by linarith
  rw [eqsum] at Hscaled
  convert Hscaled using 1
  funext n
  unfold a
  ring

#print axioms reflected_interval
#print axioms circle_memLp
#print axioms circle_energy
#print axioms circle_coeff
#print axioms cosine_parseval_int
#print axioms coeff_even_index
#print axioms odd_cosine_parseval
end OddCosine
