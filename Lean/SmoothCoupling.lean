import Gaussian
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace SmoothCoupling
open CanonicalQuantile AngularMoments TwoPoint AffineSource GaussianApprox
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def pairMap (p e : ℝ) (θ : Angle) (t : ℝ × Plane) : ℝ × ℝ :=
  (proj θ (perturb p e t),proj θ (site p t.1))

theorem pairMap_meas (p e : ℝ) (θ : Angle) : Measurable (pairMap p e θ) :=
  ((proj_meas θ).comp (perturb_meas p e)).prodMk ((proj_meas θ).comp ((site_measurable p).comp measurable_fst))

def coupling (p e : ℝ) (θ : Angle) := Measure.map (pairMap p e θ) jointNoise

theorem coupling_fst (p e : ℝ) (θ : Angle) :
    Measure.map Prod.fst (coupling p e θ) = projected (raw p e) θ := by
  rw [coupling,projected,raw,Measure.map_map measurable_fst (pairMap_meas p e θ),
    Measure.map_map (proj_meas θ) (perturb_meas p e)]
  rfl

theorem coupling_snd (p e : ℝ) (θ : Angle) :
    Measure.map Prod.snd (coupling p e θ) = projected (source p) θ := by
  rw [coupling,projected,source,Measure.map_map measurable_snd (pairMap_meas p e θ),
    Measure.map_map (proj_meas θ) (site_measurable p)]
  have he : Prod.snd ∘ pairMap p e θ = (proj θ ∘ site p) ∘ Prod.fst := rfl
  rw [he,← Measure.map_map ((proj_meas θ).comp (site_measurable p)) measurable_fst,jointNoise,Measure.map_fst_prod,measure_univ,one_smul]

theorem coupling_diff (p e : ℝ) (θ : Angle) (t : ℝ × Plane) :
    ((pairMap p e θ t).1-(pairMap p e θ t).2)^2 = e^2*proj θ t.2 ^ 2 := by
  unfold pairMap perturb planeAff proj
  dsimp
  ring

theorem coupling_integrable (p e : ℝ) (θ : Angle) :
    Integrable (fun r : ℝ × ℝ => (r.1-r.2)^2) (coupling p e θ) := by
  have hm : Measurable (fun r : ℝ × ℝ => (r.1-r.2)^2) := by fun_prop
  unfold coupling
  apply (integrable_map_measure hm.aestronglyMeasurable (pairMap_meas p e θ).aemeasurable).mpr
  change Integrable (fun t => ((pairMap p e θ t).1-(pairMap p e θ t).2)^2) jointNoise
  simp_rw [coupling_diff]
  have hi := proj_second_integrable (gp 0 0 1) (gp_sq_integrable 0 0 1) θ
  have hproj : Integrable (fun t : ℝ × Plane => proj θ t.2 ^ 2) jointNoise := by
    have hmeas : Measurable (fun x : Plane => proj θ x ^ 2) := (proj_meas θ).pow_const _
    apply (integrable_map_measure hmeas.aestronglyMeasurable measurable_snd.aemeasurable).mp
    letI := uniform_prob
    rw [jointNoise,Measure.map_snd_prod,measure_univ,one_smul]
    exact hi
  exact hproj.const_mul _

theorem coupling_bound (p e : ℝ) (θ : Angle) :
    (∫ r : ℝ × ℝ, (r.1-r.2)^2 ∂coupling p e θ) ≤ 2*e^2 := by
  letI := uniform_prob
  have hm : Measurable (fun r : ℝ × ℝ => (r.1-r.2)^2) := by fun_prop
  rw [coupling,integral_map (pairMap_meas p e θ).aemeasurable hm.aestronglyMeasurable]
  simp_rw [coupling_diff]
  rw [integral_const_mul,jointNoise,integral_fun_snd (fun g : Plane => proj θ g ^ 2)]
  simp only [measureReal_univ_eq_one,one_smul]
  have h := integral_mono (proj_second_integrable _ (gp_sq_integrable 0 0 1) θ)
    (gp_sq_integrable 0 0 1) (fun x => proj_sq_le x θ)
  have hs := gp_second 0 0 1
  norm_num at hs
  rw [hs] at h
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg e)]

/-- The sole hypothesis here is canonical squared transport optimality,
    stated explicitly in its ENNReal form for arbitrary couplings of real laws. -/
def QuantileOptimality : Prop :=
  ∀ (μ ν : Measure ℝ), ∀ [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    ∀ γ : Measure (ℝ × ℝ), Measure.map Prod.fst γ = μ → Measure.map Prod.snd γ = ν →
      (∫⁻ u, ENNReal.ofReal ((quantile μ u-quantile ν u)^2) ∂uniform) ≤
      ∫⁻ x, ENNReal.ofReal ((x.1-x.2)^2) ∂γ

theorem projected_sq_bound (H : QuantileOptimality) (p e : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (θ : Angle) :
    (∫ u, (Q (raw p e) θ u-Q (source p) θ u)^2 ∂uniform) ≤ 2*e^2 := by
  letI := raw_prob p e
  letI := source_prob p
  letI := projected_prob (raw p e) θ
  letI := projected_prob (source p) θ
  have hm := (memLp_two_iff_integrable_sq (quantile_measurable (projected (raw p e) θ)).aestronglyMeasurable).mpr
    (Q_second_integrable (raw p e) (raw_sq_integrable p e hp) θ)
  have hn := (memLp_two_iff_integrable_sq (quantile_measurable (projected (source p) θ)).aestronglyMeasurable).mpr
    (Q_second_integrable (source p) (source_moment p) θ)
  have hi := (hm.sub hn).integrable_sq
  change Integrable (fun u => (quantile (projected (raw p e) θ) u-quantile (projected (source p) θ) u)^2) uniform
    at hi
  have hc := H (projected (raw p e) θ) (projected (source p) θ) (coupling p e θ)
    (coupling_fst p e θ) (coupling_snd p e θ)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (coupling_integrable p e θ) (ae_of_all _ fun _ => sq_nonneg _)] at hc
  have hc' := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun _ => sq_nonneg _))).mp hc
  exact hc'.trans (coupling_bound p e θ)

theorem joint_sq_bound (H : QuantileOptimality) (p e : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    (∫ x : Angle × ℝ, (Q (raw p e) x.1 x.2-Q (source p) x.1 x.2)^2 ∂(angleLaw.prod uniform)) ≤ 2*e^2 := by
  letI := raw_prob p e
  letI := source_prob p
  letI := angle_probability
  letI := uniform_prob
  have h₁ := (memLp_two_iff_integrable_sq (Q_joint (raw p e)).aestronglyMeasurable).mpr
    (Q_joint_second_integrable (raw p e) (raw_sq_integrable p e hp))
  have h₂ := (memLp_two_iff_integrable_sq (Q_joint (source p)).aestronglyMeasurable).mpr
    (Q_joint_second_integrable (source p) (source_moment p))
  have hi := (h₁.sub h₂).integrable_sq
  change Integrable (fun x : Angle × ℝ => (Q (raw p e) x.1 x.2-Q (source p) x.1 x.2)^2) (angleLaw.prod uniform) at hi
  rw [integral_prod _ hi]
  calc
    _ ≤ ∫ θ : Angle, 2*e^2 ∂angleLaw :=
      integral_mono hi.integral_prod_left (integrable_const _) (projected_sq_bound H p e hp)
    _ = _ := by simp

#print axioms coupling_fst
#print axioms coupling_snd
#print axioms coupling_bound
#print axioms joint_sq_bound
end SmoothCoupling
