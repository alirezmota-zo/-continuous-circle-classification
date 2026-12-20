import HullSeries
open MeasureTheory Set Filter
open AngularMoments CanonicalQuantile HullGeometry OrderStatistics HullSeries
noncomputable section
namespace HullSeriesFirst
set_option maxHeartbeats 1000000
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem proj_first_integrable (μ : Measure Plane) (hi : Integrable euclidLen μ) (θ : Angle) : Integrable (proj θ) μ :=
  hi.mono' (proj_meas θ).aestronglyMeasurable (ae_of_all _ fun p => abs_proj_le θ p)

theorem Q_first_integrable (μ : Measure Plane) [IsProbabilityMeasure μ] (hi : Integrable euclidLen μ) (θ : Angle) : Integrable (Q μ θ) uniform := by
  letI := projected_prob μ θ
  have he := (integrable_map_measure (μ := μ) (f := proj θ) (by fun_prop : StronglyMeasurable (fun x : ℝ => x)).aestronglyMeasurable (proj_meas θ).aemeasurable).mpr (proj_first_integrable μ hi θ)
  have hq := (integrable_map_measure (μ := uniform) (f := Q μ θ) (by fun_prop : StronglyMeasurable (fun x : ℝ => x)).aestronglyMeasurable (quantile_measurable (projected μ θ)).aemeasurable)
  rw [Q_push] at hq
  exact hq.mp he

theorem Q_joint_first_integrable (μ : Measure Plane) [IsProbabilityMeasure μ] (hi : Integrable euclidLen μ) :
    Integrable (fun p : Angle × ℝ => Q μ p.1 p.2) (angleLaw.prod uniform) := by
  letI := angle_probability
  letI := uniform_prob
  apply (integrable_prod_iff (Q_joint μ).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (Q_first_integrable μ hi),?_⟩
  have hm : AEStronglyMeasurable (fun θ => ∫ u, ‖Q μ θ u‖ ∂uniform) angleLaw :=
    (Q_joint μ).norm.aestronglyMeasurable.integral_prod_right'
  apply (integrable_const (∫ p, euclidLen p ∂μ)).mono' hm
  exact ae_of_all _ fun θ => by
    letI := projected_prob μ θ
    have hq := quantile_moment (projected μ θ) (fun x => ‖x‖) (by fun_prop)
    rw [projected,integral_map (proj_meas θ).aemeasurable (by fun_prop : StronglyMeasurable (fun x : ℝ => ‖x‖)).aestronglyMeasurable] at hq
    change (∫ u, ‖Q μ θ u‖ ∂uniform) = _ at hq
    rw [hq,Real.norm_of_nonneg (integral_nonneg fun p => norm_nonneg _)]
    exact integral_mono (proj_first_integrable μ hi θ).norm hi (abs_proj_le θ)

theorem sum_len_integrable (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : Integrable euclidLen μ) (m : ℕ) :
    Integrable (fun x : Fin (m+1) → Plane => ∑ i, euclidLen (x i)) (samples μ m) := by
  apply integrable_finset_sum
  intro i _
  exact (measurePreserving_eval (fun _ : Fin (m+1) => μ) i).integrable_comp_of_integrable hμ

theorem width_joint_integrable (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : Integrable euclidLen μ) (m : ℕ) :
    Integrable (fun p : Angle × (Fin (m+1) → Plane) => projectedWidth m p.2 p.1) (angleLaw.prod (samples μ m)) := by
  letI := angle_probability
  letI := sample_prob μ m
  apply (((sum_len_integrable μ hμ m).const_mul 2).comp_snd angleLaw).mono' (projectedWidth_measurable m).aestronglyMeasurable
  exact ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (projectedWidth_nonneg m p.2 p.1)]
    exact projectedWidth_bound m p.2 p.1

theorem extrema_integrable (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : Integrable euclidLen μ) (m : ℕ) (θ : Angle) :
    Integrable (fun x : Fin (m+1) → Plane => maximum m (fun i => proj θ (x i))) (samples μ m) ∧
    Integrable (fun x : Fin (m+1) → Plane => minimum m (fun i => proj θ (x i))) (samples μ m) := by
  have hm : Measurable (fun x : Fin (m+1) → Plane => fun i => proj θ (x i)) := measurable_pi_lambda _ fun i => (proj_meas θ).comp (measurable_pi_apply i)
  have hb (x : Fin (m+1) → Plane) (i : Fin (m+1)) : |proj θ (x i)| ≤ ∑ j, euclidLen (x j) :=
    (abs_proj_le θ (x i)).trans (Finset.single_le_sum (f := fun j => euclidLen (x j)) (fun j _ => Real.sqrt_nonneg _) (Finset.mem_univ i))
  constructor
  · refine (sum_len_integrable μ hμ m).mono' ((max_meas m).comp hm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    obtain ⟨i,hi⟩ := maximum_attained m (fun i => proj θ (x i))
    rw [Real.norm_eq_abs,← hi]
    exact hb x i
  · refine (sum_len_integrable μ hμ m).mono' ((min_meas m).comp hm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    obtain ⟨i,hi⟩ := minimum_attained m (fun i => proj θ (x i))
    rw [Real.norm_eq_abs,← hi]
    exact hb x i

theorem width_expectation (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : Integrable euclidLen μ) (m : ℕ) (θ : Angle) :
    (∫ x, projectedWidth m x θ ∂samples μ m) =
      ∫ u, ((m+1:ℝ)*u^m-(m+1:ℝ)*(1-u)^m)*Q μ θ u ∂uniform := by
  letI := projected_prob μ θ
  letI := uniform_prob
  have hm : Measurable (fun x : Fin (m+1) → Plane => fun i => proj θ (x i)) := measurable_pi_lambda _ fun i => (proj_meas θ).comp (measurable_pi_apply i)
  obtain ⟨hi,hj⟩ := extrema_integrable μ hμ m θ
  unfold projectedWidth
  rw [integral_sub hi hj,← integral_map hm.aemeasurable (max_meas m).aestronglyMeasurable,← integral_map hm.aemeasurable (min_meas m).aestronglyMeasurable,sample_projection,max_expectation,min_expectation]
  have hq : Integrable (Q μ θ) uniform := Q_first_integrable μ hμ θ
  have h1 : Integrable (fun u => (m+1:ℝ)*u^m*Q μ θ u) uniform := by
    apply (hq.norm.const_mul (m+1:ℝ)).mono' (((measurable_const.mul (measurable_id.pow_const m)).mul ((Q_joint μ).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
    change ‖(m+1:ℝ)*u^m*Q μ θ u‖ ≤ (m+1:ℝ)*‖Q μ θ u‖
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (m+1:ℝ)),Real.norm_of_nonneg (pow_nonneg hu.1.le _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hu.1.le hu.2.le : u^m ≤ 1) (by positivity : 0 ≤ (m+1:ℝ))
  have h2 : Integrable (fun u => (m+1:ℝ)*(1-u)^m*Q μ θ u) uniform := by
    apply (hq.norm.const_mul (m+1:ℝ)).mono' (((measurable_const.mul ((measurable_const.sub measurable_id).pow_const m)).mul ((Q_joint μ).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
    change ‖(m+1:ℝ)*(1-u)^m*Q μ θ u‖ ≤ (m+1:ℝ)*‖Q μ θ u‖
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (m+1:ℝ)),Real.norm_of_nonneg (pow_nonneg (by linarith [hu.2] : 0 ≤ 1-u) _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (by linarith [hu.2]) (by linarith [hu.1]) : (1-u)^m ≤ 1) (by positivity : 0 ≤ (m+1:ℝ))
  change (∫ u, (m+1:ℝ)*u^m*Q μ θ u ∂uniform) - (∫ u, (m+1:ℝ)*(1-u)^m*Q μ θ u ∂uniform) = _
  rw [← integral_sub h1 h2]
  apply integral_congr_ae
  exact ae_of_all _ fun u => by ring

theorem expected_profile (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : Integrable euclidLen μ) (m : ℕ) :
    expected μ m = Real.pi/2 * ∫ u, ((m+1:ℝ)*u^m-(m+1:ℝ)*(1-u)^m)*UniversalCore.meanQ μ u ∂uniform := by
  letI := angle_probability
  letI := uniform_prob
  letI := sample_prob μ m
  unfold expected intrinsicSemiperimeter
  rw [integral_const_mul]
  congr 1
  rw [← integral_prod_symm _ (width_joint_integrable μ hμ m),integral_prod _ (width_joint_integrable μ hμ m)]
  simp_rw [width_expectation μ hμ m]
  let w : ℝ → ℝ := fun u => (m+1:ℝ)*u^m-(m+1:ℝ)*(1-u)^m
  have hi : Integrable (fun p : Angle × ℝ => w p.2*Q μ p.1 p.2) (angleLaw.prod uniform) := by
    have hq : Integrable (fun p : Angle × ℝ => Q μ p.1 p.2) (angleLaw.prod uniform) := Q_joint_first_integrable μ hμ
    have hm : Measurable w := by dsimp [w]; fun_prop
    apply (hq.norm.const_mul (2*(m+1:ℝ))).mono' ((hm.comp measurable_snd).mul (Q_joint μ)).aestronglyMeasurable
    have hae : ∀ᵐ p : Angle × ℝ ∂(angleLaw.prod uniform), p.2 ∈ Ioo (0:ℝ) 1 :=
      by
        rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_snd)]
        exact ae_of_all _ fun θ => ae_restrict_mem measurableSet_Ioo
    filter_upwards [hae] with p hp
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold w
    calc
      ‖(m+1:ℝ)*p.2^m-(m+1:ℝ)*(1-p.2)^m‖ ≤ ‖(m+1:ℝ)*p.2^m‖ + ‖(m+1:ℝ)*(1-p.2)^m‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : 0≤(m+1:ℝ)),Real.norm_of_nonneg (pow_nonneg hp.1.le _),Real.norm_of_nonneg (pow_nonneg (by linarith [hp.2] : 0≤1-p.2) _)]
        have h1 : p.2^m ≤ 1 := pow_le_one₀ hp.1.le hp.2.le
        have h2 : (1-p.2)^m ≤ 1 := pow_le_one₀ (by linarith [hp.2]) (by linarith [hp.1])
        nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (m+1:ℝ)),mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (m+1:ℝ))]
  change (∫ θ, ∫ u, w u*Q μ θ u ∂uniform ∂angleLaw) = _
  rw [← integral_prod _ hi,integral_prod_symm _ hi]
  simp_rw [integral_const_mul,UniversalCore.meanQ]
  rfl

theorem expected_coeff (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : Integrable euclidLen μ) (n : ℕ) :
    (expected μ (n+1):ℂ) = ProfileSeries.coeff (fun u => (UniversalCore.meanQ μ u:ℂ)) n := by
  rw [expected_profile μ hμ]
  unfold ProfileSeries.coeff
  rw [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,← integral_complex_ofReal]
  push_cast
  rw [uniform,Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo (0:ℝ) 1 =ᵐ[volume] Ioc 0 1),← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  simp_rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  ring

theorem hull_hasSum (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : Integrable euclidLen μ) (z : ℂ) :
    HasSum (fun n : ℕ => (expected μ (n+1):ℂ)*z^(n+2)/((n+2).factorial:ℂ)) (UniversalCore.Evaluation μ z) := by
  letI := uniform_prob
  letI := angle_probability
  have hi : Integrable (UniversalCore.meanQ μ) uniform :=
    (Q_joint_first_integrable μ hμ).integral_prod_right
  have hi' : IntervalIntegrable (fun u => (UniversalCore.meanQ μ u:ℂ)) volume 0 1 :=
    by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)]
      have hh := Complex.ofRealCLM.integrable_comp hi
      simpa [uniform,Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo (0:ℝ) 1 =ᵐ[volume] Ioc 0 1)] using hh
  apply (ProfileSeries.profile_series _ hi' z).congr_fun
  intro n
  rw [expected_coeff μ hμ]
theorem F_eq (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : Integrable euclidLen μ) (z : ℂ) :
    F μ z = UniversalCore.Evaluation μ z := (hull_hasSum μ hμ z).tsum_eq

#print axioms width_expectation
#print axioms expected_profile
#print axioms hull_hasSum
#print axioms F_eq
end HullSeriesFirst
