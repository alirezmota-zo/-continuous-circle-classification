import AngularMoments

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology
noncomputable section
namespace AffineSource
open CanonicalQuantile AngularMoments
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def aff (s a : ℝ) (x : ℝ) : ℝ := s*x+a

theorem aff_meas (s a : ℝ) : Measurable (aff s a) := by unfold aff; fun_prop

theorem aff_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (s a : ℝ) :
    IsProbabilityMeasure (Measure.map (aff s a) μ) := by
  constructor
  rw [Measure.map_apply (aff_meas s a) MeasurableSet.univ,preimage_univ,measure_univ]

theorem aff_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (s a : ℝ) (hs : 0 < s) (x : ℝ) :
    cdf (Measure.map (aff s a) μ) x = cdf μ ((x-a)/s) := by
  letI := aff_prob μ s a
  rw [cdf_eq_real,cdf_eq_real,Measure.real,Measure.real,Measure.map_apply (aff_meas s a) measurableSet_Iic]
  have he : aff s a ⁻¹' Iic x = Iic ((x-a)/s) := by
    ext y
    simp only [aff,mem_preimage,mem_Iic]
    rw [le_div_iff₀ hs]
    constructor <;> intro h <;> linarith
  rw [he]

theorem aff_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] (s a : ℝ) (hs : 0 < s)
    (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    quantile (Measure.map (aff s a) μ) u = s*quantile μ u+a := by
  apply le_antisymm
  · apply (quantile_le_iff _ hu).mpr
    rw [aff_cdf μ s a hs,show (s*quantile μ u+a-a)/s = quantile μ u by field_simp [hs.ne'] <;> ring]
    exact (quantile_le_iff μ hu).mp le_rfl
  · have h := (quantile_le_iff (Measure.map (aff s a) μ) hu).mp le_rfl
    rw [aff_cdf μ s a hs] at h
    have hh := (quantile_le_iff μ hu).mpr h
    rw [le_div_iff₀ hs] at hh
    linarith

def planeAff (s : ℝ) (a : Plane) (x : Plane) : Plane :=
  (s*x.1+a.1,s*x.2+a.2)

def affineLaw (s : ℝ) (a : Plane) (μ : Measure Plane) := Measure.map (planeAff s a) μ

theorem planeAff_meas (s : ℝ) (a : Plane) : Measurable (planeAff s a) := by unfold planeAff; fun_prop

theorem affine_prob (s : ℝ) (a : Plane) (μ : Measure Plane) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (affineLaw s a μ) := by
  constructor
  rw [affineLaw,Measure.map_apply (planeAff_meas s a) MeasurableSet.univ,preimage_univ,measure_univ]

theorem projected_affine (s : ℝ) (a : Plane) (μ : Measure Plane) (θ : Angle) :
    projected (affineLaw s a μ) θ = Measure.map (aff s (proj θ a)) (projected μ θ) := by
  rw [projected,affineLaw,projected,Measure.map_map (proj_meas θ) (planeAff_meas s a),
    Measure.map_map (aff_meas _ _) (proj_meas θ)]
  congr 1
  funext x
  unfold Function.comp planeAff aff proj
  dsimp
  ring

theorem Q_affine (s : ℝ) (a : Plane) (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hs : 0 < s) (θ : Angle) (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    Q (affineLaw s a μ) θ u = s*Q μ θ u+proj θ a := by
  rw [Q,projected_affine]
  letI := projected_prob μ θ
  exact aff_quantile _ _ _ hs u hu

#print axioms aff_cdf
#print axioms aff_quantile
#print axioms projected_affine
#print axioms Q_affine
end AffineSource

namespace AffineSource
open CanonicalQuantile AngularMoments
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem proj_integrable_angle (a : Plane) : Integrable (fun θ : Angle => proj θ a) angleLaw := by
  letI := angle_probability
  have hm : Measurable (fun θ : Angle => proj θ a) := proj_joint.measurable.comp measurable_prodMk_right
  apply (integrable_const (1+sqNorm a)).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun θ => by
    rw [Real.norm_eq_abs]
    have h := proj_sq_le a θ
    have hn : 0 ≤ sqNorm a := by unfold sqNorm; positivity
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (proj θ a-1),sq_nonneg (proj θ a+1)]

theorem proj_angle_mean_zero (a : Plane) : (∫ θ : Angle, proj θ a ∂angleLaw) = 0 := by
  let φ : Angle := ((Real.pi:ℝ) : Angle)
  have hm : Measurable (fun θ : Angle => proj θ a) := proj_joint.measurable.comp measurable_prodMk_right
  have hi : (∫ θ, proj (θ+φ) a ∂angleLaw) = ∫ θ, proj θ a ∂angleLaw := by
    rw [← integral_map (by fun_prop : Measurable (fun θ : Angle => θ+φ)).aemeasurable hm.aestronglyMeasurable,angle_translation]
  have he : (fun θ : Angle => proj (θ+φ) a) = fun θ : Angle => -proj θ a := by
    funext θ
    unfold proj
    change Real.Angle.cos ((show Real.Angle from θ)+(Real.pi:ℝ)) * a.1+
      Real.Angle.sin ((show Real.Angle from θ)+(Real.pi:ℝ))*a.2=-
      (Real.Angle.cos θ*a.1+Real.Angle.sin θ*a.2)
    rw [Real.Angle.cos_add,Real.Angle.sin_add,Real.Angle.cos_coe,Real.Angle.sin_coe,Real.cos_pi,Real.sin_pi]
    ring
  rw [he,integral_neg] at hi
  linarith

theorem Q_integrable_joint (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : Integrable sqNorm μ) :
    Integrable (fun p : Angle × ℝ => Q μ p.1 p.2) (angleLaw.prod uniform) := by
  letI := angle_probability
  letI := uniform_prob
  apply ((integrable_const (1:ℝ)).add (Q_joint_second_integrable μ hμ)).mono' (Q_joint μ).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    change ‖Q μ x.1 x.2‖ ≤ 1+Q μ x.1 x.2^2
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith [sq_nonneg (Q μ x.1 x.2-1),sq_nonneg (Q μ x.1 x.2+1)]

theorem mean_affine_ae (s : ℝ) (a : Plane) (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hμ : Integrable sqNorm μ) (hs : 0 < s) :
    (fun u => ∫ θ, Q (affineLaw s a μ) θ u ∂angleLaw) =ᵐ[uniform]
      fun u => s*(∫ θ, Q μ θ u ∂angleLaw) := by
  letI := angle_probability
  letI := uniform_prob
  have hloc := (Q_integrable_joint μ hμ).prod_left_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0:ℝ) 1) measurableSet_Ioo,hloc] with u hu hi
  have he : (fun θ : Angle => Q (affineLaw s a μ) θ u) =
      fun θ : Angle => s*Q μ θ u+proj θ a := funext fun θ => Q_affine s a μ hs θ u hu
  rw [he,integral_add (hi.const_mul s) (proj_integrable_angle a),integral_const_mul,proj_angle_mean_zero,add_zero]

def eval (μ : Measure Plane) (z : ℂ) : ℂ :=
    (Real.pi:ℂ)*z/2 * (∫ u in (0:ℝ)..1,
      ((∫ θ, Q μ θ u ∂angleLaw : ℝ):ℂ)*(Complex.exp (z*(u:ℂ))-Complex.exp (z*(1-(u:ℂ)))))

theorem eval_affine (s : ℝ) (a : Plane) (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hμ : Integrable sqNorm μ) (hs : 0 < s) (z : ℂ) :
    eval (affineLaw s a μ) z = (s:ℂ)*eval μ z := by
  unfold eval
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo]
  change (Real.pi:ℂ)*z/2 * (∫ u, ((∫ θ, Q (affineLaw s a μ) θ u ∂angleLaw : ℝ):ℂ)*
    (Complex.exp (z*(u:ℂ))-Complex.exp (z*(1-(u:ℂ)))) ∂uniform) = _
  have he : (fun u => ((∫ θ, Q (affineLaw s a μ) θ u ∂angleLaw : ℝ):ℂ)*
    (Complex.exp (z*(u:ℂ))-Complex.exp (z*(1-(u:ℂ))))) =ᵐ[uniform]
    fun u => (s:ℂ)*(((∫ θ, Q μ θ u ∂angleLaw : ℝ):ℂ)*
      (Complex.exp (z*(u:ℂ))-Complex.exp (z*(1-(u:ℂ))))) := by
    filter_upwards [mean_affine_ae s a μ hμ hs] with u hu
    change ((∫ θ, Q (affineLaw s a μ) θ u ∂angleLaw : ℝ):ℂ)*_ = _
    rw [hu,Complex.ofReal_mul,mul_assoc]
  rw [integral_congr_ae he,integral_const_mul]
  change (Real.pi:ℂ)*z/2 * ((s:ℂ)*(∫ u, ((∫ θ, Q μ θ u ∂angleLaw : ℝ):ℂ)*
    (Complex.exp (z*(u:ℂ))-Complex.exp (z*(1-(u:ℂ)))) ∂uniform)) =
      (s:ℂ)*((Real.pi:ℂ)*z/2 * (∫ u, ((∫ θ, Q μ θ u ∂angleLaw : ℝ):ℂ)*
      (Complex.exp (z*(u:ℂ))-Complex.exp (z*(1-(u:ℂ)))) ∂uniform))
  ring

#print axioms proj_angle_mean_zero
#print axioms mean_affine_ae
#print axioms eval_affine
end AffineSource
