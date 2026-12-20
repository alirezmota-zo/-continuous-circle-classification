import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace QuantileVariance
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable (μ : Measure α) [IsProbabilityMeasure μ]

theorem integrable_from_square (f : α → ℝ) (hf : AEStronglyMeasurable f μ)
    (hs : Integrable (fun x => f x^2) μ) : Integrable f μ :=
  ((memLp_two_iff_integrable_sq hf).mpr hs).integrable (by norm_num)

theorem centered_square (f : α → ℝ) (hf : Integrable f μ)
    (hs : Integrable (fun x => f x^2) μ) (c : ℝ) :
    (∫ x, (f x-c)^2 ∂μ) = (∫ x, f x^2 ∂μ) - 2*c*(∫ x, f x ∂μ) + c^2 := by
  have hi := hf.const_mul (2*c)
  have hi2 : Integrable (fun x => f x^2 - (2*c)*f x) μ := hs.sub hi
  calc
    _ = ∫ x, (f x^2 - (2*c)*f x) + c^2 ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by ring)
    _ = _ := by
      rw [integral_add hi2 (integrable_const _),
        integral_sub hs hi, integral_const_mul, integral_const]
      simp

theorem mean_square_le (f : α → ℝ) (hf : Integrable f μ)
    (hs : Integrable (fun x => f x^2) μ) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, f x^2 ∂μ := by
  have hp : 0 ≤ ∫ x, (f x - (∫ y, f y ∂μ))^2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg _)
  rw [centered_square μ f hf hs] at hp
  nlinarith

theorem pair_variance (f : α → ℝ) (hf : Integrable f μ)
    (hs : Integrable (fun x => f x^2) μ) :
    (∫ x, ∫ y, (f x-f y)^2 ∂μ ∂μ)
      = 2*(∫ x, f x^2 ∂μ) - 2*(∫ x, f x ∂μ)^2 := by
  have he (x : α) : (∫ y, (f x-f y)^2 ∂μ)
      = (∫ y, f y^2 ∂μ) - 2*f x*(∫ y, f y ∂μ)+f x^2 := by
    rw [show (fun y => (f x-f y)^2) = (fun y => (f y-f x)^2) by funext y; ring]
    exact centered_square μ f hf hs _
  simp_rw [he]
  have hi : Integrable (fun x => 2*f x*(∫ y, f y ∂μ)) μ := by
    exact (hf.const_mul 2).mul_const _
  have hi2 : Integrable (fun x => (∫ y, f y^2 ∂μ) - 2*f x*(∫ y, f y ∂μ)) μ := (integrable_const _).sub hi
  rw [integral_add hi2 hs,
    integral_sub (integrable_const _) hi, integral_const]
  simp only [integral_mul_const,integral_const_mul,probReal_univ,one_smul]
  ring

variable (ν : Measure β) [IsProbabilityMeasure ν]

def mean (q : α × β → ℝ) (y : β) : ℝ := ∫ x, q (x,y) ∂μ

theorem mean_measurable (q : α × β → ℝ) (hq : Measurable q) :
    Measurable (mean μ q) := hq.stronglyMeasurable.integral_prod_left'.measurable

theorem mean_integrable_square (q : α × β → ℝ) (hq : Measurable q)
    (hs : Integrable (fun p => q p ^ 2) (μ.prod ν)) :
    Integrable (fun y => mean μ q y ^ 2) ν := by
  apply hs.integral_prod_right.mono'
    ((mean_measurable μ q hq).pow_const 2).aestronglyMeasurable
  filter_upwards [hs.prod_left_ae] with y hy
  have hmeas : AEStronglyMeasurable (fun x => q (x,y)) μ :=
    (hq.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hi := integrable_from_square μ (fun x => q (x,y)) hmeas hy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact mean_square_le μ _ hi hy

theorem integrated_pair_variance (q : α × β → ℝ) (hq : Measurable q)
    (hs : Integrable (fun p => q p ^ 2) (μ.prod ν)) :
    (∫ y, ∫ x, ∫ x', (q (x,y)-q (x',y))^2 ∂μ ∂μ ∂ν)
      = 2*(∫ p, q p^2 ∂(μ.prod ν)) - 2*(∫ y, mean μ q y^2 ∂ν) := by
  have he : (fun y => ∫ x, ∫ x', (q (x,y)-q (x',y))^2 ∂μ ∂μ)
      =ᵐ[ν] fun y => 2*(∫ x, q (x,y)^2 ∂μ) - 2*(mean μ q y)^2 := by
    filter_upwards [hs.prod_left_ae] with y hy
    have hmeas : AEStronglyMeasurable (fun x => q (x,y)) μ :=
      (hq.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    exact pair_variance μ _ (integrable_from_square μ _ hmeas hy) hy
  rw [integral_congr_ae he,
    integral_sub (hs.integral_prod_right.const_mul 2)
      ((mean_integrable_square μ ν q hq hs).const_mul 2),
    integral_const_mul,integral_const_mul,← integral_prod_symm _ hs]

theorem pair_variance_swap (q : α × β → ℝ) (hq : Measurable q)
    (hs : Integrable (fun p => q p ^ 2) (μ.prod ν)) :
    (∫ x, ∫ x', ∫ y, (q (x,y)-q (x',y))^2 ∂ν ∂μ ∂μ)
      = ∫ y, ∫ x, ∫ x', (q (x,y)-q (x',y))^2 ∂μ ∂μ ∂ν := by
  have h1 : ∀ᵐ x ∂μ, Integrable (fun p : α × β => (q (x,p.2)-q p)^2) (μ.prod ν) := by
    filter_upwards [hs.prod_right_ae] with x hx
    have hb := ((hx.comp_snd μ).add hs).const_mul 2
    apply hb.mono'
    · exact (((hq.comp (measurable_const.prodMk measurable_snd)).sub hq).pow_const 2).aestronglyMeasurable
    · exact ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp
        nlinarith [sq_nonneg (q (x,p.2)+q p)]
  have he : (fun x => ∫ x', ∫ y, (q (x,y)-q (x',y))^2 ∂ν ∂μ)
      =ᵐ[μ] fun x => ∫ y, ∫ x', (q (x,y)-q (x',y))^2 ∂μ ∂ν := by
    filter_upwards [h1] with x hx
    exact integral_integral_swap hx
  rw [integral_congr_ae he]
  have hmeas : Measurable (fun p : (α × β) × α =>
      (q p.1-q (p.2,p.1.2))^2) := by
    apply Measurable.pow_const
    apply Measurable.sub
    · exact hq.comp measurable_fst
    · exact hq.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hbound : Integrable (fun p : α × β =>
      2*(q p^2 + ∫ x', q (x',p.2)^2 ∂μ)) (μ.prod ν) :=
    (hs.add (hs.integral_prod_right.comp_snd μ)).const_mul 2
  have h2 : Integrable (fun p : α × β =>
      ∫ x', (q p-q (x',p.2))^2 ∂μ) (μ.prod ν) := by
    apply hbound.mono' hmeas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    have hgood : ∀ᵐ p ∂μ.prod ν, Integrable (fun x' => q (x',p.2)^2) μ := by
      exact Measure.quasiMeasurePreserving_snd.ae hs.prod_left_ae
    filter_upwards [hgood] with p hp
    rw [Real.norm_of_nonneg (integral_nonneg fun x' => sq_nonneg _)]
    have hb : Integrable (fun x' : α => 2*(q p^2+q (x',p.2)^2)) μ :=
      ((integrable_const _).add hp).const_mul 2
    calc
      _ ≤ ∫ x', 2*(q p^2+q (x',p.2)^2) ∂μ := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun x' => sq_nonneg _)) hb
        exact ae_of_all _ fun x' => by nlinarith [sq_nonneg (q p+q (x',p.2))]
      _ = _ := by rw [integral_const_mul,integral_add (integrable_const _) hp,integral_const]; simp
  exact integral_integral_swap h2

#print axioms pair_variance_swap
#print axioms centered_square
#print axioms mean_square_le
#print axioms pair_variance
#print axioms mean_integrable_square
#print axioms integrated_pair_variance
end QuantileVariance
