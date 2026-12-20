import QuantileSymmetry
import OddCosine
import QuantileVariance
import UniversalCore
import CanonicalSeparation
import UniversalExistence
open MeasureTheory ProbabilityTheory Set Filter Function CanonicalQuantile
open scoped Topology
noncomputable section
namespace AngularMoments
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem half_proj (θ : Angle) (p : Plane) :
    proj (θ+((Real.pi:ℝ):Angle)) p = -proj θ p := by
  unfold proj
  change Real.Angle.cos ((show Real.Angle from θ)+((Real.pi:ℝ):Real.Angle))*p.1+
    Real.Angle.sin ((show Real.Angle from θ)+((Real.pi:ℝ):Real.Angle))*p.2 =
    -(Real.Angle.cos θ*p.1+Real.Angle.sin θ*p.2)
  rw [Real.Angle.cos_add,Real.Angle.sin_add,Real.Angle.cos_coe,Real.Angle.sin_coe,
    Real.cos_pi,Real.sin_pi]
  ring

theorem projected_half (μ : Measure Plane) (θ : Angle) :
    projected μ (θ+((Real.pi:ℝ):Angle)) =
      Measure.map (fun x : ℝ => -x) (projected μ θ) := by
  unfold projected
  rw [Measure.map_map (by fun_prop : Measurable (fun x : ℝ => -x)) (proj_meas θ)]
  congr 1
  funext p
  exact half_proj θ p

theorem Q_half_ae (μ : Measure Plane) [IsProbabilityMeasure μ] (θ : Angle) :
    Q μ (θ+((Real.pi:ℝ):Angle)) =ᵐ[uniform] (fun u => -Q μ θ (1-u)) := by
  unfold Q
  rw [projected_half]
  letI := projected_prob μ θ
  exact neg_quantile_reflection (projected μ θ)

def meanQ (μ : Measure Plane) (u : ℝ) : ℝ := ∫ θ, Q μ θ u ∂angleLaw

theorem meanQ_measurable (μ : Measure Plane) [IsProbabilityMeasure μ] :
    Measurable (meanQ μ) := by
  letI := angle_probability
  exact (Q_joint μ).stronglyMeasurable.integral_prod_left'.measurable

theorem meanQ_antisymmetric (μ : Measure Plane) [IsProbabilityMeasure μ] :
    ∀ᵐ u ∂uniform, meanQ μ (1-u) = -meanQ μ u := by
  letI := angle_probability
  letI := uniform_prob
  have hs : MeasurableSet {p : Angle × ℝ |
      Q μ (p.1+((Real.pi:ℝ):Angle)) p.2 = -Q μ p.1 (1-p.2)} := by
    apply measurableSet_eq_fun
    · exact (Q_joint μ).comp (by fun_prop : Measurable (fun p : Angle × ℝ => (p.1+((Real.pi:ℝ):Angle),p.2)))
    · exact ((Q_joint μ).comp (by fun_prop : Measurable (fun p : Angle × ℝ => (p.1,1-p.2)))).neg
  have he : ∀ᵐ θ ∂angleLaw, ∀ᵐ u ∂uniform,
      Q μ (θ+((Real.pi:ℝ):Angle)) u = -Q μ θ (1-u) :=
    ae_of_all _ (Q_half_ae μ)
  have h := (Measure.ae_ae_comm (μ := angleLaw) (ν := uniform) hs).mp he
  filter_upwards [h] with u hu
  have shift : (∫ θ, Q μ (θ+((Real.pi:ℝ):Angle)) u ∂angleLaw) = meanQ μ u := by
    unfold meanQ
    have hm : Measurable (fun θ : Angle => Q μ θ u) :=
      (Q_joint μ).comp (measurable_id.prodMk measurable_const)
    rw [← integral_map (by fun_prop : Measurable (fun θ : Angle => θ+((Real.pi:ℝ):Angle))).aemeasurable hm.aestronglyMeasurable,angle_translation]
  rw [integral_congr_ae hu,integral_neg] at shift
  unfold meanQ at *
  linarith

theorem integral_uniform_interval (f : ℝ → ℝ) :
    (∫ u, f u ∂uniform) = ∫ u in (0:ℝ)..1, f u := by
  rw [uniform,Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo (0:ℝ) 1 =ᵐ[volume] Ioc 0 1),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]

theorem interval_integrable_uniform {f : ℝ → ℝ} (h : Integrable f uniform) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  change Integrable f (volume.restrict (Ioc 0 1))
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo (0:ℝ) 1 =ᵐ[volume] Ioc 0 1)]
  exact h

theorem meanQ_square_integrable (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hi : Integrable sqNorm μ) : Integrable (fun u => meanQ μ u^2) uniform := by
  letI := angle_probability
  letI := uniform_prob
  exact QuantileVariance.mean_integrable_square angleLaw uniform
    _ (Q_joint μ) (Q_joint_second_integrable μ hi)

def oddH (μ : Measure Plane) (j : ℕ) : ℝ :=
  -2 * OddCosine.coeff (meanQ μ) (2*(j:ℤ)+1)

def angularD (μ : Measure Plane) : ℝ :=
  ∫ θ, ∫ φ, ∫ u, (Q μ θ u - Q μ φ u)^2 ∂uniform ∂angleLaw ∂angleLaw

theorem angular_variance (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hi : Integrable sqNorm μ) :
    angularD μ = (∫ p, sqNorm p ∂μ) - 2*(∫ u, meanQ μ u^2 ∂uniform) := by
  letI := angle_probability
  letI := uniform_prob
  have hv := QuantileVariance.integrated_pair_variance angleLaw uniform
    _ (Q_joint μ) (Q_joint_second_integrable μ hi)
  have hm := integrated_second_moment μ hi
  rw [← integral_prod _ (Q_joint_second_integrable μ hi)] at hm
  unfold angularD
  rw [QuantileVariance.pair_variance_swap angleLaw uniform _ (Q_joint μ) (Q_joint_second_integrable μ hi)]
  rw [hv,hm]
  change 2*((∫ p, sqNorm p ∂μ)/2) - 2*(∫ u, meanQ μ u^2 ∂uniform) = _
  ring

theorem angular_odd_parseval (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hi : Integrable sqNorm μ) :
    HasSum (fun j : ℕ => oddH μ j ^ 2) ((∫ p, sqNorm p ∂μ) - angularD μ) := by
  letI := uniform_prob
  have hq := meanQ_measurable μ
  have hs := meanQ_square_integrable μ hi
  have hf := QuantileVariance.integrable_from_square uniform (meanQ μ) hq.aestronglyMeasurable hs
  have hp := OddCosine.odd_cosine_parseval (meanQ μ) hq
    (interval_integrable_uniform hf) (interval_integrable_uniform hs) (meanQ_antisymmetric μ)
  rw [← integral_uniform_interval] at hp
  rw [angular_variance μ hi]
  convert hp using 1; ring

def pairD (μ : Measure Plane) (p : Angle × Angle) : ℝ :=
  ∫ u, (Q μ p.1 u-Q μ p.2 u)^2 ∂uniform

theorem pairD_nonneg (μ : Measure Plane) (p : Angle × Angle) :
    0 ≤ pairD μ p := integral_nonneg fun _ => sq_nonneg _

theorem pairD_integrand (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hi : Integrable sqNorm μ) (θ φ : Angle) :
    Integrable (fun u => (Q μ θ u-Q μ φ u)^2) uniform := by
  have hb := ((Q_second_integrable μ hi θ).add (Q_second_integrable μ hi φ)).const_mul 2
  have ht : Measurable (fun u => Q μ θ u) := (Q_joint μ).comp (measurable_const.prodMk measurable_id)
  have hp : Measurable (fun u => Q μ φ u) := (Q_joint μ).comp (measurable_const.prodMk measurable_id)
  apply hb.mono' ((ht.sub hp).pow_const 2).aestronglyMeasurable
  exact ae_of_all _ fun u => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp
    nlinarith [sq_nonneg (Q μ θ u+Q μ φ u)]

theorem pairD_measurable (μ : Measure Plane) [IsProbabilityMeasure μ] : Measurable (pairD μ) := by
  letI := uniform_prob
  have hm : Measurable (fun p : (Angle × Angle) × ℝ =>
      (Q μ p.1.1 p.2-Q μ p.1.2 p.2)^2) :=
    (((Q_joint μ).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
     ((Q_joint μ).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).pow_const 2
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem pairD_integrable (μ : Measure Plane) [IsProbabilityMeasure μ] (hi : Integrable sqNorm μ) :
    Integrable (pairD μ) (angleLaw.prod angleLaw) := by
  letI := uniform_prob
  letI := angle_probability
  have hs := (Q_joint_second_integrable μ hi).integral_prod_left
  have hb := ((hs.comp_fst angleLaw).add (hs.comp_snd angleLaw)).const_mul 2
  apply hb.mono' (pairD_measurable μ).aestronglyMeasurable
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_of_nonneg (pairD_nonneg μ p)]
  dsimp
  calc
    _ ≤ ∫ u, 2*(Q μ p.1 u^2+Q μ p.2 u^2) ∂uniform := by
      apply integral_mono (pairD_integrand μ hi _ _) (((Q_second_integrable μ hi p.1).add
        (Q_second_integrable μ hi p.2)).const_mul 2)
      intro u
      dsimp
      nlinarith [sq_nonneg (Q μ p.1 u+Q μ p.2 u)]
    _ = _ := by rw [integral_const_mul,integral_add (Q_second_integrable μ hi p.1) (Q_second_integrable μ hi p.2)]

theorem angularD_zero_iff_radial (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hi : Integrable sqNorm μ) :
    angularD μ = 0 ↔ ∀ φ : Angle, UniversalCore.rotLaw φ μ = μ := by
  letI := uniform_prob
  letI := angle_probability
  constructor
  · intro hz φ
    have hp := pairD_integrable μ hi
    change (∫ θ, ∫ ψ, pairD μ (θ,ψ) ∂angleLaw ∂angleLaw) = 0 at hz
    rw [← integral_prod _ hp] at hz
    have he := (integral_eq_zero_iff_of_nonneg (pairD_nonneg μ) hp).mp hz
    have hm : MeasurableSet {p : Angle × Angle | pairD μ p = 0} :=
      measurableSet_eq_fun (pairD_measurable μ) measurable_const
    have h2 := (Measure.ae_prod_iff_ae_ae hm).mp he
    obtain ⟨θ₀,hθ₀⟩ := h2.exists
    have hq : ∀ᵐ θ ∂angleLaw, Q μ θ =ᵐ[uniform] Q μ θ₀ := by
      filter_upwards [hθ₀] with θ hθ
      have h0 := (integral_eq_zero_iff_of_nonneg
        (fun u => sq_nonneg (Q μ θ₀ u-Q μ θ u)) (pairD_integrand μ hi θ₀ θ)).mp hθ
      filter_upwards [h0] with u hu
      change (Q μ θ₀ u-Q μ θ u)^2=0 at hu
      nlinarith
    have ht : MeasurePreserving (fun θ : Angle => θ+φ) angleLaw angleLaw :=
      ⟨by fun_prop,angle_translation φ⟩
    have hshift := ht.quasiMeasurePreserving.ae hq
    haveI := UniversalCore.rot_prob φ μ
    apply CanonicalSeparation.ae_quantiles_determine
    filter_upwards [hq,hshift] with θ hθ hφθ
    filter_upwards [hθ,hφθ] with u hu hv
    rw [UniversalCore.Q_rot,hv,hu]
  · intro hr
    unfold angularD
    have hq (θ : Angle) (u : ℝ) : Q μ θ u=Q μ 0 u := by
      have h := UniversalCore.Q_rot θ 0 μ u
      rw [hr,zero_add] at h
      exact h.symm
    simp_rw [hq,sub_self,zero_pow (by norm_num : (2:ℕ) ≠ 0),integral_zero]

#print axioms angularD_zero_iff_radial

theorem oddH_eval (μ : Measure Plane) (j : ℕ) :
    (oddH μ j : ℂ) = (2*Complex.I/((2*(j:ℤ)+1:ℤ):ℂ)/((Real.pi:ℂ)^2)) *
      UniversalCore.Evaluation μ (((2*(j:ℤ)+1:ℤ):ℂ)*(Real.pi:ℂ)*Complex.I) := by
  let n : ℤ := 2*(j:ℤ)+1
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hnc : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp : Complex.exp ((n:ℂ)*(Real.pi:ℂ)*Complex.I) = -1 := by
    dsimp [n]
    push_cast
    rw [show (2*(j:ℂ)+1)*(Real.pi:ℂ)*Complex.I =
      (j:ℂ)*(2*(Real.pi:ℂ)*Complex.I)+(Real.pi:ℂ)*Complex.I by ring,
      Complex.exp_add,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,Complex.exp_pi_mul_I,one_pow,one_mul]
  have hink (u : ℝ) : Complex.exp ((n:ℂ)*(Real.pi:ℂ)*Complex.I*(u:ℂ)) -
      Complex.exp ((n:ℂ)*(Real.pi:ℂ)*Complex.I*(1-(u:ℂ))) =
      2*(Real.cos ((n:ℝ)*Real.pi*u):ℂ) := by
    rw [show (n:ℂ)*(Real.pi:ℂ)*Complex.I*(1-(u:ℂ)) =
        (n:ℂ)*(Real.pi:ℂ)*Complex.I + (-((n:ℂ)*(Real.pi:ℂ)*Complex.I*(u:ℂ))) by ring,
        Complex.exp_add,hexp,neg_one_mul,sub_neg_eq_add]
    rw [show (n:ℂ)*(Real.pi:ℂ)*Complex.I*(u:ℂ) = (((n:ℝ)*Real.pi*u:ℝ):ℂ)*Complex.I by push_cast; ring,
      show -(((↑((n:ℝ)*Real.pi*u):ℂ))*Complex.I) = (-((↑((n:ℝ)*Real.pi*u):ℂ)))*Complex.I by ring,
      Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_cos]
    ring
  change ((-2*OddCosine.coeff (meanQ μ) n : ℝ):ℂ) = _
  unfold UniversalCore.Evaluation QuantileBridge.profileEvaluation
  change _ = (2*Complex.I/(n:ℂ)/(Real.pi:ℂ)^2) *
    ((Real.pi:ℂ)*((n:ℂ)*(Real.pi:ℂ)*Complex.I)/2 *
    ∫ u in (0:ℝ)..1, (meanQ μ u:ℂ) *
      (Complex.exp ((n:ℂ)*(Real.pi:ℂ)*Complex.I*(u:ℂ)) -
       Complex.exp ((n:ℂ)*(Real.pi:ℂ)*Complex.I*(1-(u:ℂ)))))
  simp_rw [hink]
  rw [show (fun u : ℝ => (meanQ μ u:ℂ)*(2*(Real.cos ((n:ℝ)*Real.pi*u):ℂ))) =
    fun u => 2*((meanQ μ u * Real.cos ((n:ℝ)*Real.pi*u):ℝ):ℂ) by funext u; push_cast; ring,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]
  unfold OddCosine.coeff
  push_cast
  field_simp [hnc,hpic]
  rw [Complex.I_sq]
  ring

theorem circle_radial (L : ℝ) : UniversalEquivalence.radial (CircleEndpoint.circleLaw L) :=
  (UniversalExistence.radial_iff _).mpr (CircleEndpoint.circle_rotation L)

theorem circle_quantile_ae (L : ℝ) (hL : 0 < L) :
    Q (CircleEndpoint.circleLaw L) 0 =ᵐ[uniform] (fun u => -L * Real.cos (Real.pi*u)) := by
  letI := CircleEndpoint.circle_probability L
  have hmap := Q_push (CircleEndpoint.circleLaw L) 0
  rw [UniversalExistence.projected_zero,CircleEndpoint.circle_endpoint_map L hL] at hmap
  have hQ : Measurable (Q (CircleEndpoint.circleLaw L) 0) :=
    (Q_joint _).comp (measurable_const.prodMk measurable_id)
  have h := monotone_profiles_ae _ _ hQ (CircleEndpoint.endpoint_cont L).measurable
    (quantile_monotone _) ((CircleEndpoint.endpoint_strict L hL).monotoneOn.mono Ioo_subset_Icc_self) hmap
  filter_upwards [h] with u hu
  exact hu.trans (TargetExistence.qI_endpoint L u)

theorem circle_moment_value (L : ℝ) :
    UniversalCore.moment (CircleEndpoint.circleLaw L) = L^2 := by
  letI := CircleEndpoint.circle_probability L
  unfold UniversalCore.moment
  have h : sqNorm =ᵐ[CircleEndpoint.circleLaw L] (fun _ => L^2) := CircleEndpoint.circle_norm L
  rw [integral_congr_ae h,integral_const]
  simp

theorem circle_cross_H1 (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hi : Integrable sqNorm μ) :
    2*UniversalCore.cross μ (CircleEndpoint.circleLaw 1) = oddH μ 0 := by
  letI := CircleEndpoint.circle_probability 1
  rw [UniversalEquivalence.cross_radial _ _ hi (CircleEndpoint.circle_moment 1) (circle_radial 1)]
  have h := circle_quantile_ae 1 (by norm_num)
  have he : (fun u => UniversalCore.meanQ μ u * UniversalEquivalence.q (CircleEndpoint.circleLaw 1) u)
      =ᵐ[uniform] fun u => -(meanQ μ u*Real.cos (Real.pi*u)) := by
    filter_upwards [h] with u hu
    change Q (CircleEndpoint.circleLaw 1) 0 u = -1 * Real.cos (Real.pi*u) at hu
    rw [UniversalEquivalence.q,hu]
    change meanQ μ u * (-1 * Real.cos (Real.pi*u)) = -(meanQ μ u * Real.cos (Real.pi*u))
    ring
  rw [integral_congr_ae he,integral_neg,integral_uniform_interval]
  unfold oddH OddCosine.coeff
  norm_num

theorem circle_squares (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hi : Integrable sqNorm μ) :
    2*UniversalCore.cost μ (CircleEndpoint.circleLaw 1) =
      angularD μ + (1-oddH μ 0)^2 + ∑' j : ℕ, oddH μ (j+1)^2 := by
  letI := CircleEndpoint.circle_probability 1
  have hc := UniversalCore.cross_deficit μ (CircleEndpoint.circleLaw 1) hi
    (CircleEndpoint.circle_moment 1)
  rw [circle_cross_H1 μ hi,circle_moment_value] at hc
  have hp := angular_odd_parseval μ hi
  have he := hp.tsum_eq
  rw [hp.summable.tsum_eq_zero_add] at he
  change oddH μ 0^2 + (∑' j : ℕ, oddH μ (j+1)^2) = UniversalCore.moment μ - angularD μ at he
  nlinarith

theorem cos_pi_square_integral : (∫ u in (0:ℝ)..1, Real.cos (Real.pi*u)^2) = 1/2 := by
  rw [intervalIntegral.integral_comp_mul_left (f := fun x => Real.cos x^2) Real.pi_ne_zero]
  rw [mul_zero,mul_one,integral_cos_sq,Real.cos_pi,Real.sin_pi,Real.cos_zero,Real.sin_zero]
  simp
  field_simp [Real.pi_ne_zero]

theorem circle_H1 (L : ℝ) (hL : 0 < L) : oddH (CircleEndpoint.circleLaw L) 0 = L := by
  letI := CircleEndpoint.circle_probability L
  letI := angle_probability
  have h : meanQ (CircleEndpoint.circleLaw L) =ᵐ[uniform] fun u => -L*Real.cos (Real.pi*u) := by
    filter_upwards [circle_quantile_ae L hL] with u hu
    unfold meanQ
    simp_rw [UniversalEquivalence.radial_Q _ (circle_radial L),UniversalEquivalence.q,hu,integral_const]
    simp
  have he : (fun u => meanQ (CircleEndpoint.circleLaw L) u * Real.cos (Real.pi*u)) =ᵐ[uniform]
      (fun u => -L*Real.cos (Real.pi*u)^2) := by
    filter_upwards [h] with u hu
    rw [hu]
    ring
  unfold oddH OddCosine.coeff
  norm_num
  rw [← integral_uniform_interval,integral_congr_ae he,integral_const_mul,integral_uniform_interval,
    cos_pi_square_integral]
  ring

theorem circle_higher_H (L : ℝ) (hL : 0 < L) (j : ℕ) : oddH (CircleEndpoint.circleLaw L) (j+1) = 0 := by
  letI := CircleEndpoint.circle_probability L
  have hp := angular_odd_parseval (CircleEndpoint.circleLaw L) (CircleEndpoint.circle_moment L)
  have hz := (angularD_zero_iff_radial (CircleEndpoint.circleLaw L) (CircleEndpoint.circle_moment L)).mpr (circle_radial L)
  have ht := hp.tsum_eq
  rw [hp.summable.tsum_eq_zero_add,hz,sub_zero,circle_H1 L hL] at ht
  change L^2 + (∑' i : ℕ, oddH (CircleEndpoint.circleLaw L) (i+1)^2) = UniversalCore.moment (CircleEndpoint.circleLaw L) at ht
  rw [circle_moment_value] at ht
  have hs : Summable (fun i : ℕ => oddH (CircleEndpoint.circleLaw L) (i+1)^2) := by
    exact ((hasSum_nat_add_iff' 1).mpr hp).summable
  have hle := hs.le_tsum j (fun i _ => sq_nonneg _)
  nlinarith

theorem scaled_circle_cost (L : ℝ) (hL : 0 < L) :
    2*UniversalCore.cost (CircleEndpoint.circleLaw L) (CircleEndpoint.circleLaw 1) = (1-L)^2 := by
  letI := CircleEndpoint.circle_probability L
  rw [circle_squares _ (CircleEndpoint.circle_moment L),
    (angularD_zero_iff_radial _ (CircleEndpoint.circle_moment L)).mpr (circle_radial L),circle_H1 L hL]
  simp [circle_higher_H L hL]

#print axioms circle_H1
#print axioms circle_higher_H
#print axioms scaled_circle_cost

#print axioms circle_quantile_ae
#print axioms circle_cross_H1
#print axioms circle_squares

#print axioms oddH_eval
#print axioms projected_half
#print axioms Q_half_ae
#print axioms meanQ_antisymmetric
#print axioms meanQ_square_integrable
#print axioms angular_variance
#print axioms angular_odd_parseval
end AngularMoments
