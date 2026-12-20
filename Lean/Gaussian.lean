import TwoPoint
import Affine
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology ENNReal NNReal
noncomputable section
namespace GaussianApprox
open CanonicalQuantile AngularMoments TwoPoint AffineSource
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

abbrev gp (a b : ℝ) (v : ℝ≥0) : Measure Plane :=
  (gaussianReal a v).prod (gaussianReal b v)

def mix (p a b y : ℝ) (v : ℝ≥0) : Measure Plane :=
  ENNReal.ofReal (1-p) • gp a y v + ENNReal.ofReal p • gp b y v

theorem mix_prob (p a b y : ℝ) (v : ℝ≥0) (hp : p ∈ Ioo (0:ℝ) 1) :
    IsProbabilityMeasure (mix p a b y v) := by
  constructor
  rw [mix,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,measure_univ,measure_univ,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
    ← ENNReal.ofReal_add (by linarith [hp.2]) hp.1.le,show 1-p+p=1 by ring,ENNReal.ofReal_one]

def densityGP (a b : ℝ) (v : ℝ≥0) (x : Plane) : ℝ :=
  gaussianPDFReal a v x.1 * gaussianPDFReal b v x.2

def densityMix (p a b y : ℝ) (v : ℝ≥0) (x : Plane) : ℝ :=
  (1-p)*densityGP a y v x + p*densityGP b y v x

theorem densityGP_pos (a b : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (x : Plane) :
    0 < densityGP a b v x :=
  mul_pos (gaussianPDFReal_pos a v x.1 hv) (gaussianPDFReal_pos b v x.2 hv)

theorem densityMix_pos (p a b y : ℝ) (v : ℝ≥0) (hp : p ∈ Ioo (0:ℝ) 1) (hv : v ≠ 0) (x : Plane) :
    0 < densityMix p a b y v x := by
  unfold densityMix
  exact add_pos (mul_pos (by linarith [hp.2]) (densityGP_pos a y v hv x)) (mul_pos hp.1 (densityGP_pos b y v hv x))

theorem densityGP_smooth (a b : ℝ) (v : ℝ≥0) : ContDiff ℝ ⊤ (densityGP a b v) := by
  unfold densityGP gaussianPDFReal
  fun_prop

theorem densityMix_smooth (p a b y : ℝ) (v : ℝ≥0) : ContDiff ℝ ⊤ (densityMix p a b y v) := by
  unfold densityMix densityGP gaussianPDFReal
  fun_prop

theorem gp_density (a b : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    gp a b v = ((volume : Measure ℝ).prod volume).withDensity (fun x => ENNReal.ofReal (densityGP a b v x)) := by
  unfold gp
  rw [gaussianReal_of_var_ne_zero a hv,gaussianReal_of_var_ne_zero b hv,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  congr 1
  funext x
  rw [gaussianPDF_def,gaussianPDF_def, densityGP,ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

theorem mix_density (p a b y : ℝ) (v : ℝ≥0) (hp : p ∈ Ioo (0:ℝ) 1) (hv : v ≠ 0) :
    mix p a b y v = ((volume : Measure ℝ).prod volume).withDensity
      (fun x => ENNReal.ofReal (densityMix p a b y v x)) := by
  have hm₁ : Measurable (fun x => ENNReal.ofReal (densityGP a y v x)) :=
    (densityGP_smooth a y v).continuous.measurable.ennreal_ofReal
  have hm₂ : Measurable (fun x => ENNReal.ofReal (densityGP b y v x)) :=
    (densityGP_smooth b y v).continuous.measurable.ennreal_ofReal
  rw [mix,gp_density a y v hv,gp_density b y v hv,
    ← withDensity_smul _ hm₁,← withDensity_smul _ hm₂]
  change ((volume : Measure ℝ).prod volume).withDensity
    (fun x => ENNReal.ofReal (1-p) * ENNReal.ofReal (densityGP a y v x)) +
    ((volume : Measure ℝ).prod volume).withDensity
    (fun x => ENNReal.ofReal p * ENNReal.ofReal (densityGP b y v x)) = _
  rw [← withDensity_add_left (measurable_const.mul hm₁)]
  congr 1
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,densityMix]
  rw [← ENNReal.ofReal_mul (by linarith [hp.2] : 0 ≤ 1-p),← ENNReal.ofReal_mul hp.1.le,
    ← ENNReal.ofReal_add (mul_nonneg (by linarith [hp.2]) (densityGP_pos a y v hv x).le)
      (mul_nonneg hp.1.le (densityGP_pos b y v hv x).le)]

theorem normal_sq_integrable (a : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => x^2) (gaussianReal a v) := by
  have h : MemLp (fun x : ℝ => x) 2 (gaussianReal a v) := by
    exact memLp_id_gaussianReal 2
  exact h.integrable_sq

theorem normal_id_integrable (a : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => x) (gaussianReal a v) := by
  have h : MemLp (fun x : ℝ => x) 1 (gaussianReal a v) := by exact memLp_id_gaussianReal 1
  exact (memLp_one_iff_integrable.mp h)

theorem normal_second (a : ℝ) (v : ℝ≥0) :
    (∫ x, x^2 ∂gaussianReal a v) = a^2+v := by
  have h : MemLp (fun x : ℝ => x) 2 (gaussianReal a v) := by exact memLp_id_gaussianReal 2
  have hh := variance_eq_sub h
  rw [variance_fun_id_gaussianReal,integral_id_gaussianReal] at hh
  change (v:ℝ) = (∫ x, x^2 ∂gaussianReal a v)-a^2 at hh
  linarith

theorem gp_sq_integrable (a b : ℝ) (v : ℝ≥0) : Integrable sqNorm (gp a b v) := by
  have hi₁ : Integrable (fun x : Plane => x.1^2) (gp a b v) := by
    have hm : Measurable (fun x : ℝ => x^2) := by fun_prop
    apply (integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable).mp
    rw [gp,Measure.map_fst_prod,measure_univ,one_smul]
    exact normal_sq_integrable a v
  have hi₂ : Integrable (fun x : Plane => x.2^2) (gp a b v) := by
    have hm : Measurable (fun x : ℝ => x^2) := by fun_prop
    apply (integrable_map_measure hm.aestronglyMeasurable measurable_snd.aemeasurable).mp
    rw [gp,Measure.map_snd_prod,measure_univ,one_smul]
    exact normal_sq_integrable b v
  exact hi₁.add hi₂

theorem gp_second (a b : ℝ) (v : ℝ≥0) :
    (∫ x, sqNorm x ∂gp a b v) = a^2+b^2+2*v := by
  have hi₁ : Integrable (fun x : Plane => x.1^2) (gp a b v) := by
    have hm : Measurable (fun x : ℝ => x^2) := by fun_prop
    apply (integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable).mp
    rw [gp,Measure.map_fst_prod,measure_univ,one_smul]
    exact normal_sq_integrable a v
  have hi₂ : Integrable (fun x : Plane => x.2^2) (gp a b v) := by
    have hm : Measurable (fun x : ℝ => x^2) := by fun_prop
    apply (integrable_map_measure hm.aestronglyMeasurable measurable_snd.aemeasurable).mp
    rw [gp,Measure.map_snd_prod,measure_univ,one_smul]
    exact normal_sq_integrable b v
  unfold sqNorm
  rw [integral_add hi₁ hi₂]
  unfold gp
  rw [integral_fun_fst (fun x : ℝ => x^2),integral_fun_snd (fun x : ℝ => x^2)]
  simp [normal_second,Measure.real]
  ring

theorem mix_sq_integrable (p a b y : ℝ) (v : ℝ≥0) : Integrable sqNorm (mix p a b y v) :=
  ((gp_sq_integrable a y v).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((gp_sq_integrable b y v).smul_measure ENNReal.ofReal_ne_top)

theorem mix_integral (p a b y : ℝ) (v : ℝ≥0) (hp : p ∈ Ioo (0:ℝ) 1)
    (f : Plane → ℝ) (h₁ : Integrable f (gp a y v)) (h₂ : Integrable f (gp b y v)) :
    (∫ x, f x ∂mix p a b y v) =
      (1-p)*(∫ x, f x ∂gp a y v)+p*(∫ x, f x ∂gp b y v) := by
  rw [mix,integral_add_measure (h₁.smul_measure ENNReal.ofReal_ne_top) (h₂.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith [hp.2]),ENNReal.toReal_ofReal hp.1.le,smul_eq_mul,smul_eq_mul]

theorem mix_second (p a b y : ℝ) (v : ℝ≥0) (hp : p ∈ Ioo (0:ℝ) 1) :
    (∫ x, sqNorm x ∂mix p a b y v) =
      (1-p)*(a^2+y^2+2*v)+p*(b^2+y^2+2*v) := by
  rw [mix_integral p a b y v hp sqNorm (gp_sq_integrable a y v) (gp_sq_integrable b y v),gp_second,gp_second]

theorem gp_fst_integrable (a b : ℝ) (v : ℝ≥0) : Integrable (fun x : Plane => x.1) (gp a b v) := by
  apply (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable measurable_fst.aemeasurable).mp
  rw [gp,Measure.map_fst_prod,measure_univ,one_smul]
  exact normal_id_integrable a v

theorem gp_snd_integrable (a b : ℝ) (v : ℝ≥0) : Integrable (fun x : Plane => x.2) (gp a b v) := by
  apply (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable measurable_snd.aemeasurable).mp
  rw [gp,Measure.map_snd_prod,measure_univ,one_smul]
  exact normal_id_integrable b v

theorem mix_fst (p a b y : ℝ) (v : ℝ≥0) (hp : p ∈ Ioo (0:ℝ) 1) :
    (∫ x, x.1 ∂mix p a b y v) = (1-p)*a + p*b := by
  rw [mix_integral p a b y v hp Prod.fst (gp_fst_integrable a y v) (gp_fst_integrable b y v)]
  unfold gp
  rw [integral_fun_fst (fun x : ℝ => x),integral_fun_fst (fun x : ℝ => x)]
  simp [Measure.real]

theorem mix_snd (p a b y : ℝ) (v : ℝ≥0) (hp : p ∈ Ioo (0:ℝ) 1) :
    (∫ x, x.2 ∂mix p a b y v) = y := by
  rw [mix_integral p a b y v hp Prod.snd (gp_snd_integrable a y v) (gp_snd_integrable b y v)]
  unfold gp
  rw [integral_fun_snd (fun x : ℝ => x),integral_fun_snd (fun x : ℝ => x)]
  simp [Measure.real]
  ring

def scale (p e : ℝ) := (Real.sqrt (p*(1-p)+2*e^2))⁻¹

def variance (e : ℝ) : ℝ≥0 := ⟨e^2, sq_nonneg _⟩

def stdVar (p e : ℝ) : ℝ≥0 := variance (scale p e*e)

def standardized (p e : ℝ) : Measure Plane :=
  mix p (-(scale p e*p)) (scale p e*(1-p)) 0 (stdVar p e)

theorem scale_pos (p e : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) : 0 < scale p e := by
  unfold scale
  have h : 0 < p*(1-p) := mul_pos hp.1 (by linarith [hp.2])
  positivity

theorem stdVar_ne_zero (p e : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (he : 0 < e) :
    stdVar p e ≠ 0 := by
  intro h
  have hh := congrArg (fun x : ℝ≥0 => (x:ℝ)) h
  change (scale p e*e)^2 = 0 at hh
  have hp' := mul_pos (scale_pos p e hp) he
  nlinarith

theorem standardized_prob (p e : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) : IsProbabilityMeasure (standardized p e) := by
  unfold standardized
  exact mix_prob _ _ _ _ _ hp

theorem standardized_sq_integrable (p e : ℝ) : Integrable sqNorm (standardized p e) :=
  mix_sq_integrable _ _ _ _ _

theorem standardized_centered (p e : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    (∫ x, x.1 ∂standardized p e) = 0 ∧ (∫ x, x.2 ∂standardized p e) = 0 := by
  unfold standardized
  constructor
  · rw [mix_fst _ _ _ _ _ hp]; ring
  · exact mix_snd _ _ _ _ _ hp

theorem standardized_unit (p e : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    (∫ x, sqNorm x ∂standardized p e) = 1 := by
  unfold standardized
  rw [mix_second _ _ _ _ _ hp]
  change (1-p)*((-(scale p e*p))^2+0^2+2*(scale p e*e)^2)+p*((scale p e*(1-p))^2+0^2+2*(scale p e*e)^2)=1
  calc
    _ = (scale p e)^2*(p*(1-p)+2*e^2) := by ring
    _ = 1 := by
      have h : 0 < p*(1-p)+2*e^2 := by
        have h' := mul_pos hp.1 (by linarith [hp.2] : 0 < 1-p)
        positivity
      unfold scale
      rw [inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

theorem standardized_smooth_positive (p e : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (he : 0 < e) :
    ∃ d : Plane → ℝ, ContDiff ℝ ⊤ d ∧ (∀ x, 0 < d x) ∧
      standardized p e = ((volume : Measure ℝ).prod volume).withDensity (fun x => ENNReal.ofReal (d x)) := by
  refine ⟨densityMix p (-(scale p e*p)) (scale p e*(1-p)) 0 (stdVar p e),densityMix_smooth _ _ _ _ _,?_,?_⟩
  · exact densityMix_pos _ _ _ _ _ hp (stdVar_ne_zero p e hp he)
  · exact mix_density _ _ _ _ _ hp (stdVar_ne_zero p e hp he)

#print axioms standardized_prob
#print axioms standardized_centered
#print axioms standardized_unit
#print axioms standardized_smooth_positive
#print axioms standardized_sq_integrable
end GaussianApprox

namespace GaussianApprox
open CanonicalQuantile AngularMoments TwoPoint AffineSource

theorem aff_gaussian (s a m : ℝ) (v : ℝ≥0) :
    Measure.map (aff s a) (gaussianReal m v) = gaussianReal (s*m+a) (variance s*v) := by
  have he : aff s a = (fun x : ℝ => x+a) ∘ (fun x => s*x) := rfl
  rw [he,← Measure.map_map (by fun_prop : Measurable (fun x : ℝ => x+a))
    (by fun_prop : Measurable (fun x : ℝ => s*x)),gaussianReal_map_const_mul,gaussianReal_map_add_const]
  rfl

theorem planeAff_gp (s : ℝ) (a : Plane) (m n : ℝ) (v : ℝ≥0) :
    Measure.map (planeAff s a) (gp m n v) = gp (s*m+a.1) (s*n+a.2) (variance s*v) := by
  have he : planeAff s a = Prod.map (aff s a.1) (aff s a.2) := rfl
  rw [he,gp,← Measure.map_prod_map _ _ (aff_meas _ _) (aff_meas _ _),aff_gaussian,aff_gaussian]

def jointNoise : Measure (ℝ × Plane) := uniform.prod (gp 0 0 1)

def perturb (p e : ℝ) (t : ℝ × Plane) : Plane :=
  planeAff e (site p t.1) t.2

theorem perturb_meas (p e : ℝ) : Measurable (perturb p e) := by
  unfold perturb planeAff
  have hm := (site_measurable p).comp (measurable_fst : Measurable (Prod.fst : ℝ × Plane → ℝ))
  exact (((measurable_fst.comp measurable_snd).const_mul e).add (measurable_fst.comp hm)).prodMk
    (((measurable_snd.comp measurable_snd).const_mul e).add (measurable_snd.comp hm))

def raw (p e : ℝ) : Measure Plane := Measure.map (perturb p e) jointNoise

theorem jointNoise_prob : IsProbabilityMeasure jointNoise := by
  letI := uniform_prob
  unfold jointNoise
  infer_instance

theorem raw_prob (p e : ℝ) : IsProbabilityMeasure (raw p e) := by
  letI := jointNoise_prob
  constructor
  rw [raw,Measure.map_apply (perturb_meas p e) MeasurableSet.univ,preimage_univ,measure_univ]

theorem weight_left (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) : uniform (Iic (1-p)) = ENNReal.ofReal (1-p) := by
  rw [uniform,Measure.restrict_apply measurableSet_Iic]
  have he : Iic (1-p) ∩ Ioo (0:ℝ) 1 = Ioc 0 (1-p) := by
    ext x
    constructor
    · rintro ⟨hx,hx'⟩
      exact ⟨hx'.1,hx⟩
    · intro hx
      exact ⟨hx.2,⟨hx.1,by linarith [hx.2,hp.1]⟩⟩
  rw [he,Real.volume_Ioc,sub_zero]

theorem weight_right (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) : uniform (Ioi (1-p)) = ENNReal.ofReal p := by
  rw [uniform,Measure.restrict_apply measurableSet_Ioi]
  have he : Ioi (1-p) ∩ Ioo (0:ℝ) 1 = Ioo (1-p) 1 := by
    ext x
    constructor
    · rintro ⟨hx,hx'⟩
      exact ⟨hx,hx'.2⟩
    · intro hx
      exact ⟨hx.1,⟨by linarith [hx.1,hp.2],hx.2⟩⟩
  rw [he,Real.volume_Ioo,show 1-(1-p)=p by ring]

theorem raw_eq_mix (p e : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) : raw p e = mix p 0 1 0 (variance e) := by
  have h₀ : Measure.map (planeAff e (0,0)) (gp 0 0 1) = gp 0 0 (variance e) := by
    rw [planeAff_gp]
    simp
  have h₁ : Measure.map (planeAff e (1,0)) (gp 0 0 1) = gp 1 0 (variance e) := by
    rw [planeAff_gp]
    simp
  ext s hs
  rw [raw,Measure.map_apply (perturb_meas p e) hs, jointNoise]
  let A := Iic (1-p) ×ˢ (planeAff e (0,0) ⁻¹' s)
  let B := Ioi (1-p) ×ˢ (planeAff e (1,0) ⁻¹' s)
  have he : perturb p e ⁻¹' s = A ∪ B := by
    ext t
    rcases t with ⟨u,g⟩
    by_cases hu : u ≤ 1-p
    · simp [A,B,perturb,site,hu,not_lt_of_ge hu]
    · have hh := lt_of_not_ge hu
      simp [A,B,perturb,site,hu,hh]
  have hd : Disjoint A B := by
    rw [Set.disjoint_left]
    intro t htA htB
    exact (not_lt_of_ge (show t.1 ≤ 1-p from htA.1)) (show 1-p < t.1 from htB.1)
  have hB : MeasurableSet B := measurableSet_Ioi.prod ((planeAff_meas _ _) hs)
  rw [he,measure_union hd hB]
  unfold A B
  rw [Measure.prod_prod,Measure.prod_prod,weight_left _ hp,weight_right _ hp,
    ← Measure.map_apply (planeAff_meas _ _) hs, ← Measure.map_apply (planeAff_meas _ _) hs,
    h₀,h₁,mix,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]

theorem raw_sq_integrable (p e : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) : Integrable sqNorm (raw p e) := by
  rw [raw_eq_mix p e hp]
  exact mix_sq_integrable _ _ _ _ _

theorem standardized_eq_affine (p e : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    standardized p e = affineLaw (scale p e) (-(scale p e*p),0) (raw p e) := by
  rw [raw_eq_mix p e hp,affineLaw,mix,Measure.map_add _ _ (planeAff_meas _ _),
    Measure.map_smul,Measure.map_smul,planeAff_gp,planeAff_gp]
  unfold standardized mix
  have hv : variance (scale p e)*variance e = stdVar p e := by
    apply NNReal.eq
    change (scale p e)^2*e^2 = (scale p e*e)^2
    ring
  rw [hv]
  simp
  congr 4 <;> ring

theorem standardized_eval (p e : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (z : ℂ) :
    eval (standardized p e) z = (scale p e:ℂ)*eval (raw p e) z := by
  letI := raw_prob p e
  rw [standardized_eq_affine p e hp,eval_affine _ _ _ (raw_sq_integrable p e hp) (scale_pos p e hp)]

#print axioms raw_eq_mix
#print axioms standardized_eq_affine
#print axioms standardized_eval
end GaussianApprox
