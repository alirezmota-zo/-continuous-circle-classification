import AngularMoments
import Targets
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
open Complex MeasureTheory
noncomputable section
namespace CircleEGF

private theorem exp_neg_pi_mul_I : exp (-(Real.pi * I)) = -1 := by rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

def circleF (z : ℂ) : ℂ := z ^ 2 * (∫ u in (0 : ℝ)..1,
  exp (z * (u : ℂ)) * (Real.sin (Real.pi * u) : ℂ))

def unitExp (z : ℂ) := ∫ t in (0 : ℝ)..1, exp (z * (t : ℂ))

lemma unitExp_mul (z : ℂ) : z * unitExp z = exp z - 1 := by
  by_cases h : z = 0
  · simp [h]
  unfold unitExp
  rw [integral_exp_mul_complex h, mul_div_cancel₀ _ h]
  simp

lemma shifted (z : ℂ) : 2 * I * circleF z = z^2 *
    (unitExp (z + (Real.pi : ℂ) * I) - unitExp (z - (Real.pi : ℂ) * I)) := by
  have step (u : ℝ) : 2 * I * (exp (z * u) * (Real.sin (Real.pi * u) : ℂ)) =
      exp ((z + (Real.pi : ℂ) * I) * u) - exp ((z - (Real.pi : ℂ) * I) * u) := by
    rw [ofReal_sin, ofReal_mul,
      show (z + (Real.pi : ℂ) * I) * u = z * u + (Real.pi : ℂ) * u * I by ring,
      show (z - (Real.pi : ℂ) * I) * u = z * u + -((Real.pi : ℂ) * u) * I by ring,
      exp_add, exp_add]
    calc
      _ = exp (z * u) * (2 * sin ((Real.pi : ℂ) * u)) * I := by ring
      _ = exp (z * u) * (exp (-((Real.pi : ℂ) * u) * I) - exp ((Real.pi : ℂ) * u * I)) * (I * I) := by rw [Complex.two_sin]; ring
      _ = _ := by rw [I_mul_I]; ring
  unfold circleF unitExp
  rw [mul_left_comm (2 * I) (z ^ 2), ← intervalIntegral.integral_const_mul]
  simp_rw [step]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]

theorem half_turn : 2 * I * circleF ((Real.pi : ℂ) * I) = (Real.pi : ℂ) ^ 2 := by
  have hn : 2 * (Real.pi : ℂ) * I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have h := unitExp_mul (2 * (Real.pi : ℂ) * I)
  rw [exp_two_pi_mul_I, sub_self] at h
  have h0 : unitExp 0 = 1 := by simp [unitExp]
  rw [shifted, sub_self, h0, ← two_mul, ← mul_assoc,
      (mul_eq_zero.mp h).resolve_left hn, mul_pow, I_sq]
  ring

theorem entire_circle (z : ℂ) : (z^2 + (Real.pi : ℂ)^2) * circleF z =
    (Real.pi : ℂ) * z^2 * (exp z + 1) := by
  let p := (Real.pi : ℂ)
  have hp : (z + p * I) * unitExp (z + p * I) = -exp z - 1 := by
    rw [unitExp_mul, exp_add, show exp (p * I) = -1 from exp_pi_mul_I]; ring
  have hm : (z - p * I) * unitExp (z - p * I) = -exp z - 1 := by
    rw [unitExp_mul, sub_eq_add_neg z (p * I), exp_add, show exp (-(p * I)) = -1 from exp_neg_pi_mul_I]; ring
  have hf : (z - p * I) * (z + p * I) = z^2 + p^2 := by
    rw [show (z - p * I) * (z + p * I) = z^2 - p^2 * I^2 by ring, I_sq]; ring
  apply mul_left_cancel₀ (show (2 : ℂ) * I ≠ 0 from mul_ne_zero two_ne_zero I_ne_zero)
  calc
    _ = (z - p * I) * (z + p * I) * (2 * I * circleF z) := by rw [hf]; dsimp [p]; ring
    _ = z^2 * ((z - p * I) * ((z + p * I) * unitExp (z + p * I)) -
        (z + p * I) * ((z - p * I) * unitExp (z - p * I))) := by rw [shifted]; dsimp [p]; ring
    _ = _ := by rw [hp, hm]; dsimp [p]; ring

def moment (n : ℕ) : ℂ := ∫ u in (0 : ℝ)..1,
  (u : ℂ) ^ n * (Real.sin (Real.pi * u) : ℂ)

theorem circle_series (z : ℂ) : HasSum (fun n : ℕ =>
    z ^ (n+2) / (n.factorial : ℂ) * moment n) (circleF z) := by
  let s (u : ℝ) : ℂ := (Real.sin (Real.pi * u) : ℂ)
  let T (n : ℕ) (u : ℝ) := (z * (u : ℂ)) ^ n / (n.factorial : ℂ) * s u
  let B (n : ℕ) (u : ℝ) := ‖z * (u : ℂ)‖ ^ n / (n.factorial : ℝ) * ‖s u‖
  have hb (u : ℝ) : HasSum (fun n => B n u) (Real.exp ‖z * (u : ℂ)‖ * ‖s u‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ‖z * (u : ℂ)‖).mul_right _
  have hs : HasSum (fun n => ∫ u in (0 : ℝ)..1, T n u)
      (∫ u in (0 : ℝ)..1, exp (z * (u : ℂ)) * s u) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (F := T) B
    · intro n
      apply Continuous.aestronglyMeasurable
      dsimp [T, s, div_eq_mul_inv]
      fun_prop
    · intro n
      exact Filter.Eventually.of_forall fun u _ => by
        simp [T, B]
    · exact Filter.Eventually.of_forall fun u _ => (hb u).summable
    · simp_rw [fun u => (hb u).tsum_eq]
      apply Continuous.intervalIntegrable
      dsimp [s]
      fun_prop
    · refine Filter.Eventually.of_forall fun u _ => ?_
      rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp (z * (u : ℂ))).mul_right _
  unfold circleF
  apply (hs.mul_left (z ^ 2)).congr_fun
  intro n
  have hp (u : ℝ) : T n u = z ^ n / (n.factorial : ℂ) * ((u : ℂ) ^ n * s u) := by
    dsimp [T]
    rw [mul_pow]
    ring
  simp_rw [hp, intervalIntegral.integral_const_mul]
  unfold moment
  dsimp [s]
  ring

theorem continuous_identity : HasSum (fun n : ℕ => 2 * I *
    (((Real.pi : ℂ) * I) ^ (n+2) / (n.factorial : ℂ) * moment n)) ((Real.pi : ℂ) ^ 2) := by
  rw [← half_turn]
  exact (circle_series _).mul_left _

def price (n : ℕ) : ℂ := ((n : ℂ) + 2) * ((n : ℂ) + 1) * moment n

theorem price_identity : HasSum (fun n : ℕ => 2 * I *
    (price n * ((Real.pi : ℂ) * I) ^ (n+2) / ((n+2).factorial : ℂ))) ((Real.pi : ℂ) ^ 2) := by
  apply continuous_identity.congr_fun
  intro n
  unfold price
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 : (n : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
  field_simp
  ring

def meanPrice (n : ℕ) : ℝ := ((n : ℝ) + 2) *
  ∫ u in (0 : ℝ)..1, Real.sin (Real.pi * u) * (((n : ℝ) + 1) * u ^ n)

lemma price_eq (n : ℕ) : (meanPrice n : ℂ) = price n := by
  unfold meanPrice price moment
  rw [ofReal_mul, ← intervalIntegral.integral_ofReal]
  push_cast
  rw [mul_assoc ((n : ℂ) + 2) ((n : ℂ) + 1), ← intervalIntegral.integral_const_mul ((n : ℂ) + 1)]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  push_cast
  ring

theorem circle_identity : HasSum (fun n : ℕ => 2 * I *
    ((meanPrice n : ℂ) * ((Real.pi : ℂ) * I) ^ (n+2) / ((n+2).factorial : ℂ))) ((Real.pi : ℂ) ^ 2) := by
  simp_rw [price_eq]
  exact price_identity

def kernel (c z : ℂ) (x : ℝ) : ℂ :=
  c * (1 + exp z - exp (z * x) - exp (z * (1 - (x : ℂ))))

def wave (x : ℝ) : ℂ := sin ((Real.pi : ℂ) * x)

lemma castD (x : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
  have d := ofRealCLM.hasDerivAt (x := x)
  rw [show ofRealCLM 1 = 1 by simp] at d
  exact d

lemma kernelODE (c z : ℂ) (x : ℝ) : deriv (deriv (kernel c z)) x =
    z ^ 2 * (kernel c z x - c * (1 + exp z)) := by
  have da (t : ℝ) := ((castD t).const_mul z).cexp
  have db (t : ℝ) := (((castD t).const_sub (1 : ℂ)).const_mul z).cexp
  have d1 : deriv (kernel c z) = fun t : ℝ =>
      c * (-(exp (z * t) * z) - exp (z * (1 - (t : ℂ))) * (-z)) := by
    funext t
    refine ((((da t).const_sub (1 + exp z)).sub (db t)).const_mul c).deriv.trans ?_
    ring
  rw [d1]
  refine (((((da x).mul_const z).neg).sub ((db x).mul_const (-z))).const_mul c).deriv.trans ?_
  unfold kernel
  ring

lemma wave_kernel (x : ℝ) : kernel (I/2) ((Real.pi : ℂ) * I) x = wave x := by
  unfold kernel wave
  rw [exp_pi_mul_I, show (Real.pi : ℂ) * I * (1 - (x : ℂ)) =
     (Real.pi : ℂ) * I + -((Real.pi : ℂ) * x) * I by ring, exp_add, exp_pi_mul_I,
     show (Real.pi : ℂ) * I * x = (Real.pi : ℂ) * x * I by ring]
  have h := Complex.two_sin ((Real.pi : ℂ) * x)
  linear_combination -h / 2

lemma waveODE (x : ℝ) : deriv (deriv wave) x = - (Real.pi : ℂ)^2 * wave x := by
  have hh : kernel (I/2) ((Real.pi : ℂ) * I) = wave := funext wave_kernel
  rw [← hh, kernelODE, mul_pow, I_sq, exp_pi_mul_I]
  ring

theorem unique_frequency (c z : ℂ) (h : Set.EqOn (kernel c z) wave (Set.Ioo 0 1)) :
    z = (Real.pi : ℂ) * I ∨ z = -((Real.pi : ℂ) * I) := by
  have eq (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) := (h.deriv isOpen_Ioo).deriv isOpen_Ioo hx
  have ode (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      z ^ 2 * (wave x - c * (1 + exp z)) = -(Real.pi : ℂ)^2 * wave x := by
    have e := eq x hx
    rw [kernelODE, waveODE, h hx] at e
    exact e
  have e1 := ode (1/2) (by norm_num)
  have e2 := ode (1/6) (by norm_num)
  have w1 : wave (1/2) = 1 := by
    unfold wave
    push_cast
    rw [← mul_div_assoc, mul_one, Complex.sin_pi_div_two]
  have w2 : wave (1/6) = 1/2 := by
    unfold wave
    rw [← ofReal_mul, ← ofReal_sin, ← mul_div_assoc, mul_one, Real.sin_pi_div_six]
    push_cast
    rfl
  rw [w1] at e1
  rw [w2] at e2
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [mul_pow, I_sq]
  linear_combination 2 * e1 - 2 * e2

lemma wave_kernel_neg (x : ℝ) : kernel (-(I/2)) (-((Real.pi : ℂ) * I)) x = wave x := by
  unfold kernel wave
  rw [exp_neg_pi_mul_I, show -((Real.pi : ℂ) * I) * (1 - (x : ℂ)) =
     -((Real.pi : ℂ) * I) + ((Real.pi : ℂ) * x) * I by ring, exp_add, exp_neg_pi_mul_I,
     show -((Real.pi : ℂ) * I) * x = -((Real.pi : ℂ) * x) * I by ring]
  have h := Complex.two_sin ((Real.pi : ℂ) * x)
  linear_combination -h / 2

lemma unique_scale (c d z : ℂ) (hc : Set.EqOn (kernel c z) wave (Set.Ioo 0 1))
    (hd : Set.EqOn (kernel d z) wave (Set.Ioo 0 1)) : c = d := by
  have hw : wave (1/2) = 1 := by
    unfold wave
    push_cast
    rw [← mul_div_assoc, mul_one, Complex.sin_pi_div_two]
  have hc' := (hc (show (1/2 : ℝ) ∈ Set.Ioo 0 1 by norm_num)).trans hw
  have hd' := (hd (show (1/2 : ℝ) ∈ Set.Ioo 0 1 by norm_num)).trans hw
  unfold kernel at hc' hd'
  linear_combination d * hc' - c * hd'

theorem classification (c z : ℂ) : Set.EqOn (kernel c z) wave (Set.Ioo 0 1) ↔
    (z = (Real.pi : ℂ) * I ∧ c = I/2) ∨ (z = -((Real.pi : ℂ) * I) ∧ c = -(I/2)) := by
  constructor
  · intro h
    rcases unique_frequency c z h with rfl | rfl
    · exact Or.inl ⟨rfl, unique_scale _ _ _ h (fun x _ => wave_kernel x)⟩
    · exact Or.inr ⟨rfl, unique_scale _ _ _ h (fun x _ => wave_kernel_neg x)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact fun x _ => wave_kernel x
    · exact fun x _ => wave_kernel_neg x

#print axioms circle_identity
#print axioms classification
#print axioms unique_frequency
#print axioms entire_circle
#print axioms price_identity
#print axioms half_turn
#print axioms circle_series
#print axioms continuous_identity
end CircleEGF
end
