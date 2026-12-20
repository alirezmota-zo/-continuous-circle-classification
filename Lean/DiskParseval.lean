import AngularParseval
import LimitDisk
open MeasureTheory Set Filter Function
open AngularMoments CanonicalQuantile
noncomputable section
namespace DiskParseval
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
def disk (L : ℝ) := PlanarTarget.diskLaw (4*L^2) 0 L
def lin (L u : ℝ) := L*(2*u-1)
theorem lin_cont (L : ℝ) : Continuous (lin L) := by unfold lin; fun_prop
theorem lin_strict (L : ℝ) (hL : 0<L) : StrictMono (lin L) := by
  intro a b hab
  unfold lin
  exact mul_lt_mul_of_pos_left (by linarith) hL
theorem lin_deriv (L u : ℝ) : HasDerivAt (lin L) (2*L) u := by
  unfold lin
  convert ((((hasDerivAt_id u).const_mul 2).sub_const 1).const_mul L) using 1
  ring
theorem disk_map (L : ℝ) (hL : 0<L) :
    Measure.map Prod.fst (disk L) = Measure.map (lin L) uniform := by
  unfold disk
  rw [PlanarTarget.disk_fst_map _ _ _ (by positivity) (by simp; positivity) hL]
  symm
  exact PlanarTarget.profile_map_density (lin_cont L) ((lin_strict L hL).strictMonoOn _)
    (by unfold lin; ring) (by unfold lin; ring) (fun x _ => lin_deriv L x)
    (fun _ _ => by positivity) (fun _ _ => by ring)
theorem disk_probability (L : ℝ) (hL : 0<L) : IsProbabilityMeasure (disk L) := by
  letI := uniform_prob
  constructor
  have hm := congrArg (fun m : Measure ℝ => m univ) (disk_map L hL)
  change (Measure.map Prod.fst (disk L)) univ = (Measure.map (lin L) uniform) univ at hm
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,Measure.map_apply (lin_cont L).measurable MeasurableSet.univ,
    preimage_univ,preimage_univ,measure_univ (μ := uniform)] at hm
  exact hm
theorem disk_radial (L : ℝ) : UniversalEquivalence.radial (disk L) :=
  (UniversalExistence.radial_iff _).mpr (PlanarTarget.disk_rotation_invariant _ _ _)
theorem disk_quantile (L : ℝ) (hL : 0<L) :
    Q (disk L) 0 =ᵐ[uniform] lin L := by
  letI := disk_probability L hL
  have hq := Q_push (disk L) 0
  rw [UniversalExistence.projected_zero,disk_map L hL] at hq
  exact monotone_profiles_ae _ _
    ((Q_joint _).comp (measurable_const.prodMk measurable_id))
    (lin_cont L).measurable (quantile_monotone _) ((lin_strict L hL).monotone.monotoneOn _) hq
theorem disk_meanQ (L : ℝ) (hL : 0<L) :
    meanQ (disk L) =ᵐ[uniform] lin L := by
  letI := angle_probability
  filter_upwards [disk_quantile L hL] with u hu
  unfold meanQ
  simp_rw [UniversalEquivalence.radial_Q _ (disk_radial L),UniversalEquivalence.q,hu,integral_const]
  simp
theorem lin_moment (L : ℝ) :
    (∫ u in (0:ℝ)..1, lin L u ^ 2) = L^2/3 := by
  have he : (fun u => lin L u^2) = fun u => 4*L^2*u^2-4*L^2*u+L^2 := by
    funext u; unfold lin; ring
  rw [he,intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_pow,integral_id,intervalIntegral.integral_const]
  norm_num
  ring
theorem disk_second (L : ℝ) (hL : 0<L) :
    ∫ p, sqNorm p ∂disk L = 2*L^2/3 := by
  letI := disk_probability L hL
  letI := angle_probability
  have hi : Integrable sqNorm (disk L) := by
    haveI : IsProbabilityMeasure (PlanarTarget.diskLaw (4*L^2) 0 L) := disk_probability L hL
    exact PlanarTarget.disk_second_moment _ _ _
  have h := integrated_second_moment (disk L) hi
  simp_rw [UniversalEquivalence.radial_Q _ (disk_radial L),UniversalEquivalence.q,integral_const] at h
  have he : (fun u => Q (disk L) 0 u ^ 2) =ᵐ[uniform] (fun u => lin L u^2) := by
    filter_upwards [disk_quantile L hL] with u hu
    rw [hu]
  rw [integral_congr_ae he,integral_uniform_interval,lin_moment] at h
  simp at h
  linarith
theorem lin_cos_integral (L : ℝ) (j : ℕ) :
    (∫ u in (0:ℝ)..1, lin L u * Real.cos ((2*(j:ℝ)+1)*Real.pi*u))
      = -4*L/(((2*(j:ℝ)+1)*Real.pi)^2) := by
  let a := (2*(j:ℝ)+1)*Real.pi
  have ha : 0 < a := by dsimp [a]; positivity
  have hsin : Real.sin a = 0 := by
    dsimp [a]
    rw [show (2*(j:ℝ)+1)*Real.pi = Real.pi+(j:ℝ)*(2*Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi,Real.sin_pi]
  have hcos : Real.cos a = -1 := by
    dsimp [a]
    rw [show (2*(j:ℝ)+1)*Real.pi = Real.pi+(j:ℝ)*(2*Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi,Real.cos_pi]
  have hv (u : ℝ) : HasDerivAt (fun x : ℝ => Real.sin (a*x)) (a*Real.cos (a*u)) u := by
    have hh := (Real.hasDerivAt_sin (a*u)).comp u ((hasDerivAt_id u).const_mul a)
    convert hh using 1; simp; ring
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0:ℝ)) (b := 1)
    (fun u _ => lin_deriv L u) (fun u _ => hv u)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  have he : (fun u => lin L u*(a*Real.cos (a*u))) =
      fun u => a*(lin L u*Real.cos (a*u)) := by funext u; ring
  rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,mul_one,mul_zero,
    hsin,Real.sin_zero,mul_zero,mul_zero,sub_self,zero_sub] at h
  rw [intervalIntegral.integral_comp_mul_left Real.sin ha.ne',mul_zero,mul_one,integral_sin,
      Real.cos_zero,hcos] at h
  change (∫ u in (0:ℝ)..1, lin L u * Real.cos (a*u)) = -4*L/a^2
  apply (eq_div_iff (pow_ne_zero 2 ha.ne')).mpr
  rw [smul_eq_mul] at h
  field_simp [ha.ne'] at h
  linear_combination h

theorem disk_H (L : ℝ) (hL : 0<L) (j : ℕ) :
    oddH (disk L) j = 8*L/(Real.pi^2*(2*(j:ℝ)+1)^2) := by
  have he : (fun u => meanQ (disk L) u * Real.cos ((2*(j:ℝ)+1)*Real.pi*u)) =ᵐ[uniform]
      fun u => lin L u * Real.cos ((2*(j:ℝ)+1)*Real.pi*u) := by
    filter_upwards [disk_meanQ L hL] with u hu
    rw [hu]
  unfold oddH OddCosine.coeff
  push_cast
  rw [← integral_uniform_interval,integral_congr_ae he,integral_uniform_interval,lin_cos_integral]
  ring

theorem disk_eq_limit (L : ℝ) : disk L = LimitDisk.law L := by
  unfold disk LimitDisk.law
  congr 1
  ring

theorem disk_Evaluation (L : ℝ) (hL : 0<L) (j : ℕ) :
    UniversalCore.Evaluation (disk L) (((2*(j:ℤ)+1:ℤ):ℂ)*(Real.pi:ℂ)*Complex.I)
      = -4*Complex.I*(L:ℂ)/(2*(j:ℂ)+1) := by
  have h := oddH_eval (disk L) j
  rw [disk_H L hL j] at h
  push_cast at h
  have hn : (2*(j:ℂ)+1) ≠ 0 := by
    have hn' : (2*(j:ℝ)+1) ≠ 0 := by positivity
    exact_mod_cast hn'
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hn,hp] at h ⊢
  have hI := Complex.I_sq
  linear_combination (Complex.I/2)*h +
    ((2*(j:ℂ)+1)*UniversalCore.Evaluation (disk L) ((Real.pi:ℂ)*(2*(j:ℂ)+1)*Complex.I))*hI

theorem odd_zeta_four :
    HasSum (fun j : ℕ => 1/(2*(j:ℝ)+1)^4) (Real.pi^4/96) := by
  letI := disk_probability 1 (by norm_num)
  letI : IsProbabilityMeasure (LimitDisk.law 1) := LimitDisk.probability 1 (by norm_num)
  have hi : Integrable sqNorm (disk 1) := by
    rw [disk_eq_limit]
    exact LimitDisk.moment_integrable 1 (by norm_num)
  have hs := angular_odd_parseval (disk 1) hi
  rw [(angularD_zero_iff_radial _ hi).mpr (disk_radial 1),sub_zero,disk_second 1 (by norm_num)] at hs
  simp_rw [disk_H 1 (by norm_num)] at hs
  have he : (fun j : ℕ => (8*1/(Real.pi^2*(2*(j:ℝ)+1)^2))^2) =
      fun j : ℕ => (64/Real.pi^4)*(1/(2*(j:ℝ)+1)^4) := by
    funext j
    have hn : (2*(j:ℝ)+1) ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero,hn]
    norm_num
  rw [he] at hs
  have h := hs.mul_left (Real.pi^4/64)
  convert h using 1
  · funext j
    field_simp [Real.pi_ne_zero]
  · ring

#print axioms disk_Evaluation
#print axioms odd_zeta_four

#print axioms disk_H
#print axioms disk_quantile
#print axioms disk_second
end DiskParseval
