import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
namespace CircleCoefficient

/-- The circle quantile is antisymmetric, so the reflected order-statistic
    term contributes the negative of the unreflected term. -/
theorem reflected_cos_moment (n : ℕ) :
    (∫ u in (0:ℝ)..1, -Real.cos (Real.pi*u)*(1-u)^n) =
      -(∫ u in (0:ℝ)..1, -Real.cos (Real.pi*u)*u^n) := by
  let f : ℝ → ℝ := fun u => -Real.cos (Real.pi*u)*u^n
  have h : (∫ u in (0:ℝ)..1, f (1-u)) = ∫ u in (0:ℝ)..1, f u := by
    simpa only [sub_self,sub_zero] using
      (intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1) f 1)
  have he (u : ℝ) : f (1-u) = -(-Real.cos (Real.pi*u)*(1-u)^n) := by
    dsimp [f]
    rw [show Real.pi*(1-u) = Real.pi-Real.pi*u by ring,Real.cos_pi_sub]
    ring
  simp_rw [he,intervalIntegral.integral_neg] at h
  dsimp [f] at h
  linarith

theorem cos_power_integrate_parts (n : ℕ) :
    -(Real.pi * ∫ u in (0:ℝ)..1, Real.cos (Real.pi*u)*u^(n+1)) =
      ((n:ℝ)+1) * ∫ u in (0:ℝ)..1, Real.sin (Real.pi*u)*u^n := by
  have hu (u : ℝ) : HasDerivAt (fun x : ℝ => x^(n+1)) (((n:ℝ)+1)*u^n) u := by
    simpa [Nat.cast_succ] using (hasDerivAt_pow (n+1) u)
  have hv (u : ℝ) : HasDerivAt (fun x : ℝ => Real.sin (Real.pi*x)) (Real.cos (Real.pi*u)*Real.pi) u := by
    have hlin : HasDerivAt (fun x : ℝ => Real.pi*x) Real.pi u := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id u).const_mul Real.pi)
    exact (Real.hasDerivAt_sin (Real.pi*u)).comp u hlin
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0:ℝ)) (b := 1)
      (fun u _ => hu u) (fun u _ => hv u)
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
  have h1 (u : ℝ) : u^(n+1)*(Real.cos (Real.pi*u)*Real.pi) = Real.pi*(Real.cos (Real.pi*u)*u^(n+1)) := by ring
  have h2 (u : ℝ) : (((n:ℝ)+1)*u^n)*Real.sin (Real.pi*u) = ((n:ℝ)+1)*(Real.sin (Real.pi*u)*u^n) := by ring
  simp only [h1,h2,intervalIntegral.integral_const_mul,mul_one,Real.sin_pi,mul_zero,Real.sin_zero,sub_self,zero_sub] at h
  linarith

/-- The real coefficient calculated using the two sample extrema
    of the uniform circle agrees with the manuscript's sine-spacing
    expression, without assuming a law for circular spacings. -/
theorem coefficient_from_quantile (n : ℕ) :
    (Real.pi/2)*((n:ℝ)+2) *
      (∫ u in (0:ℝ)..1, -Real.cos (Real.pi*u)*(u^(n+1)-(1-u)^(n+1))) =
    ((n:ℝ)+2) * (∫ u in (0:ℝ)..1, Real.sin (Real.pi*u)*(((n:ℝ)+1)*u^n)) := by
  have he (u : ℝ) : -Real.cos (Real.pi*u)*(u^(n+1)-(1-u)^(n+1)) =
      -Real.cos (Real.pi*u)*u^(n+1) - -Real.cos (Real.pi*u)*(1-u)^(n+1) := by ring
  have h1 (u : ℝ) : -Real.cos (Real.pi*u)*u^(n+1) = -(Real.cos (Real.pi*u)*u^(n+1)) := by ring
  have h2 (u : ℝ) : Real.sin (Real.pi*u)*(((n:ℝ)+1)*u^n) =
      ((n:ℝ)+1)*(Real.sin (Real.pi*u)*u^n) := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),reflected_cos_moment]
  simp_rw [h1,intervalIntegral.integral_neg,h2,intervalIntegral.integral_const_mul]
  have h := cos_power_integrate_parts n
  nlinarith

#print axioms reflected_cos_moment
#print axioms cos_power_integrate_parts
#print axioms coefficient_from_quantile
end CircleCoefficient
