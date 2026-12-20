import AngularParseval
import Circle
open MeasureTheory Set Filter Complex
open AngularMoments CanonicalQuantile UniversalCore QuantileBridge
noncomputable section
namespace ProfileSeries
set_option maxHeartbeats 1000000

theorem exp_integral_series (f : ℝ → ℂ) (hf : IntervalIntegrable f volume 0 1) (z : ℂ) (g : ℝ → ℝ) (hg : Continuous g)
    (hb : ∀ u ∈ Icc (0:ℝ) 1, ‖g u‖ ≤ 1) :
    HasSum (fun n : ℕ => z^n/(n.factorial:ℂ) * ∫ u in (0:ℝ)..1, f u*(g u:ℂ)^n)
      (∫ u in (0:ℝ)..1, f u*exp (z*(g u:ℂ))) := by
  let T (n : ℕ) (u : ℝ) := (z*(g u:ℂ))^n/(n.factorial:ℂ)*f u
  let B (n : ℕ) (u : ℝ) := ‖z‖^n/(n.factorial:ℝ)*‖f u‖
  have hb' (u : ℝ) : HasSum (fun n => B n u) (Real.exp ‖z‖ * ‖f u‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ‖z‖).mul_right _
  have hs : HasSum (fun n => ∫ u in (0:ℝ)..1, T n u)
      (∫ u in (0:ℝ)..1, f u*exp (z*(g u:ℂ))) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (F := T) B
    · intro n
      rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]
      exact (((continuous_const.mul (Complex.continuous_ofReal.comp hg)).pow n).div_const _).aestronglyMeasurable.mul hf.aestronglyMeasurable
    · intro n
      exact Filter.Eventually.of_forall fun u hu => by
        dsimp [T,B]
        simp only [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (n.factorial:ℝ) by positivity)]
        have hu' : u ∈ Icc (0:ℝ) 1 := by
          have h := hu
          simp [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at h
          exact ⟨h.1.le,h.2⟩
        have hnorm : |g u| ≤ 1 := by simpa [Real.norm_eq_abs] using hb u hu'
        calc
          (‖z‖ * |g u|)^n / (n.factorial:ℝ)*‖f u‖ ≤ (‖z‖*1)^n / (n.factorial:ℝ)*‖f u‖ := by
            gcongr
          _ = _ := by rw [mul_one]
    · exact Filter.Eventually.of_forall fun u _ => (hb' u).summable
    · simp_rw [fun u => (hb' u).tsum_eq]
      exact hf.norm.const_mul _
    · refine Filter.Eventually.of_forall fun u _ => ?_
      rw [mul_comm,Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp (z*(g u:ℂ))).mul_right _
  apply hs.congr_fun
  intro n
  have he : T n = fun u => z^n/(n.factorial:ℂ)*(f u*(g u:ℂ)^n) := by
    funext u
    dsimp [T]
    rw [mul_pow]
    ring
  rw [he,intervalIntegral.integral_const_mul]

def coeff (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  (Real.pi:ℂ)/2*(n+2:ℂ)*∫ u in (0:ℝ)..1, f u*((u:ℂ)^(n+1)-(1-(u:ℂ))^(n+1))

theorem profile_series (f : ℝ → ℂ) (hf : IntervalIntegrable f volume 0 1) (z : ℂ) :
    HasSum (fun n : ℕ => coeff f n*z^(n+2)/((n+2).factorial:ℂ)) (profileEvaluation f z) := by
  have h1 := exp_integral_series f hf z id continuous_id (by intro u hu; simp [Real.norm_eq_abs,abs_of_nonneg hu.1,hu.2])
  have h2 := exp_integral_series f hf z (fun u => 1-u) (by fun_prop) (by intro u hu; simp [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.2)]; linarith [hu.1])
  have h := ((h1.sub h2).mul_left ((Real.pi:ℂ)*z/2))
  unfold profileEvaluation
  rw [← intervalIntegral.integral_sub (hf.mul_continuousOn (by fun_prop)) (hf.mul_continuousOn (by fun_prop))] at h
  simp only [id_eq,Complex.ofReal_sub,Complex.ofReal_one] at h
  have he : (fun u : ℝ => f u * exp (z*(u:ℂ)) - f u*exp (z*(1-(u:ℂ)))) = fun u => f u*(exp (z*(u:ℂ))-exp (z*(1-(u:ℂ)))) := by funext u; ring
  rw [he] at h
  rw [← hasSum_nat_add_iff' 1] at h
  simp at h
  apply h.congr_fun
  intro n
  unfold coeff
  rw [← mul_sub, ← intervalIntegral.integral_sub (hf.mul_continuousOn (by fun_prop)) (hf.mul_continuousOn (by fun_prop))]
  have he' : (fun u : ℝ => f u*(u:ℂ)^(n+1)-f u*(1-(u:ℂ))^(n+1)) = fun u => f u*((u:ℂ)^(n+1)-(1-(u:ℂ))^(n+1)) := by funext u; ring
  rw [he']
  rw [Nat.factorial_succ (n+1)]
  push_cast
  have hfac : ((n+1).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n+1)
  have hn : (n:ℂ)+1+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
  field_simp [hfac,hn]
  ring
#print axioms exp_integral_series
#print axioms profile_series
end ProfileSeries
