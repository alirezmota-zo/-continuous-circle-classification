import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology
noncomputable section
namespace CanonicalQuantile

def uniform : Measure ℝ := volume.restrict (Ioo 0 1)

theorem uniform_prob : IsProbabilityMeasure uniform := by
  constructor
  rw [uniform, Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one]

def quantile (μ : Measure ℝ) (u : ℝ) : ℝ := if u ∈ Ioo (0:ℝ) 1 then sInf {x : ℝ | u ≤ cdf μ x} else 0

theorem level_nonempty (μ : Measure ℝ) {u : ℝ} (hu : u < 1) : {x : ℝ | u ≤ cdf μ x}.Nonempty := by
  obtain ⟨x,hx⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt hu).exists
  exact ⟨x,hx.le⟩

theorem level_bddBelow (μ : Measure ℝ) {u : ℝ} (hu : 0 < u) : BddBelow {x : ℝ | u ≤ cdf μ x} := by
  obtain ⟨x,hx⟩ := ((tendsto_cdf_atBot μ).eventually_lt_const hu).exists
  refine ⟨x,?_⟩
  intro y hy
  by_contra! h
  exact (not_le_of_gt hx) (le_trans hy (monotone_cdf μ h.le))

theorem quantile_le_iff (μ : Measure ℝ) {u x : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : quantile μ u ≤ x ↔ u ≤ cdf μ x := by
  rw [quantile,if_pos hu]
  constructor
  · intro h
    have hh : ∀ y > x, u ≤ cdf μ y := by
      intro y hy
      obtain ⟨a,ha,hay⟩ := exists_lt_of_csInf_lt (level_nonempty μ hu.2) (lt_of_le_of_lt h hy)
      exact le_trans ha (monotone_cdf μ hay.le)
    by_contra! hn
    have hc : ContinuousWithinAt (fun y => cdf μ y) (Ioi x) x := ((cdf μ).right_continuous x).mono Ioi_subset_Ici_self
    have he := hc.eventually_lt_const hn
    obtain ⟨y,hy,hy'⟩ := (he.and (self_mem_nhdsWithin : Ioi x ∈ 𝓝[Ioi x] x)).exists
    exact (not_le_of_gt hy) (hh y hy')
  · exact csInf_le (level_bddBelow μ hu.1)

theorem quantile_monotone (μ : Measure ℝ) : MonotoneOn (quantile μ) (Ioo 0 1) := by
  intro u hu v hv huv
  exact (quantile_le_iff μ hu).mpr (le_trans huv ((quantile_le_iff μ hv).mp le_rfl))

theorem cdf_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) : 0 ≤ cdf μ x ∧ cdf μ x ≤ 1 := by
  rw [cdf_eq_real]
  constructor
  · exact ENNReal.toReal_nonneg
  · change (μ (Iic x)).toReal ≤ 1
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (by simpa using (measure_mono (μ := μ) (subset_univ (Iic x))))

theorem quantile_joint_measurable {A : Type*} [MeasurableSpace A] (ν : A → Measure ℝ)
    (hν : Measurable ν) (hp : ∀ a, IsProbabilityMeasure (ν a)) : Measurable (fun p : A × ℝ => quantile (ν p.1) p.2) := by
  apply measurable_of_Iic
  intro x
  have hf : Measurable (fun a => cdf (ν a) x) := by
    have hm := (Measure.measurable_measure.mp hν) (Iic x) measurableSet_Iic
    have he : (fun a => cdf (ν a) x) = fun a => ((ν a) (Iic x)).toReal := by
      funext a
      letI := hp a
      exact cdf_eq_real (ν a) x
    rw [he]
    exact hm.ennreal_toReal
  have he : (fun p : A × ℝ => quantile (ν p.1) p.2) ⁻¹' Iic x =
      (Prod.snd ⁻¹' Ioo 0 1 ∩ {p | p.2 ≤ cdf (ν p.1) x}) ∪ ((Prod.snd ⁻¹' Ioo 0 1)ᶜ ∩ {p | (0:ℝ) ≤ x}) := by
    ext p
    simp only [mem_preimage,mem_Iic,mem_union,mem_inter_iff,mem_compl_iff]
    by_cases h : p.2 ∈ Ioo (0:ℝ) 1
    · simp [h,quantile_le_iff (ν p.1) h]
    · simp [h,quantile]
  rw [he]
  refine ((measurable_snd measurableSet_Ioo).inter (measurableSet_le measurable_snd (hf.comp measurable_fst))).union ((measurable_snd measurableSet_Ioo).compl.inter ?_)
  by_cases h : (0:ℝ) ≤ x <;> simp [h]

theorem quantile_measurable (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measurable (quantile μ) := by
  have h := quantile_joint_measurable (fun _ : Unit => μ) measurable_const (fun _ => inferInstance)
  exact h.comp (measurable_const.prodMk measurable_id : Measurable (fun u : ℝ => ((),u)))

theorem quantile_pushforward (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measure.map (quantile μ) uniform = μ := by
  letI := uniform_prob
  letI : IsProbabilityMeasure (Measure.map (quantile μ) uniform) := ⟨by rw [Measure.map_apply (quantile_measurable μ) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (quantile_measurable μ) measurableSet_Iic,uniform,Measure.restrict_apply ((quantile_measurable μ) measurableSet_Iic)]
  have he : quantile μ ⁻¹' Iic x ∩ Ioo 0 1 = Ioc 0 (cdf μ x) ∩ Ioo 0 1 := by
    ext u
    simp only [mem_inter_iff,mem_preimage,mem_Iic,mem_Ioc]
    constructor
    · rintro ⟨hu,hi⟩
      exact ⟨⟨hi.1,(quantile_le_iff μ hi).mp hu⟩,hi⟩
    · rintro ⟨hu,hi⟩
      exact ⟨(quantile_le_iff μ hi).mpr hu.2,hi⟩
  rw [he]
  have hB := cdf_bounds μ x
  have hl : Ioo 0 (cdf μ x) ⊆ Ioc 0 (cdf μ x) ∩ Ioo 0 1 := by
    intro u hu
    exact ⟨⟨hu.1,hu.2.le⟩,⟨hu.1,lt_of_lt_of_le hu.2 hB.2⟩⟩
  have hr : Ioc 0 (cdf μ x) ∩ Ioo 0 1 ⊆ Ioc 0 (cdf μ x) := inter_subset_left
  have hle := measure_mono (μ := volume) hl
  have hge := measure_mono (μ := volume) hr
  rw [Real.volume_Ioo,sub_zero,cdf_eq_real,Measure.real,ENNReal.ofReal_toReal (measure_ne_top μ _)] at hle
  rw [Real.volume_Ioc,sub_zero,cdf_eq_real,Measure.real,ENNReal.ofReal_toReal (measure_ne_top μ _)] at hge
  rw [cdf_eq_real,Measure.real]
  exact le_antisymm hge hle

#print axioms quantile_le_iff
#print axioms quantile_monotone
#print axioms quantile_joint_measurable
#print axioms quantile_pushforward
end CanonicalQuantile

namespace CanonicalQuantile
open MeasureTheory ProbabilityTheory Set Filter Function


theorem parameter_map_measurable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (f : A × X → Y) (hf : Measurable f) : Measurable (fun a => Measure.map (fun x => f (a,x)) μ) := by
  apply Measure.measurable_measure.mpr
  intro s hs
  let g : A × X → ENNReal := (f ⁻¹' s).indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator (hf hs)
  have he : (fun a => Measure.map (fun x => f (a,x)) μ s) = fun a => ∫⁻ x, g (a,x) ∂μ := by
    funext a
    have hfa : Measurable (fun x => f (a,x)) := hf.comp measurable_prodMk_left
    rw [Measure.map_apply hfa hs]
    have eq : (fun x => g (a,x)) = ((fun x => f (a,x)) ⁻¹' s).indicator (fun _ => 1) := by
      funext x
      by_cases h : f (a,x) ∈ s <;> simp [g,h]
    rw [eq,lintegral_indicator_const (hfa hs),one_mul]
  rw [he]
  exact hg.lintegral_prod_right'

theorem projected_quantile_measurable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : A × X → ℝ) (hf : Measurable f) :
    Measurable (fun p : A × ℝ => quantile (Measure.map (fun x => f (p.1,x)) μ) p.2) := by
  apply quantile_joint_measurable _ (parameter_map_measurable μ f hf)
  intro a
  constructor
  have hfa : Measurable (fun x => f (a,x)) := hf.comp measurable_prodMk_left
  rw [Measure.map_apply hfa MeasurableSet.univ,preimage_univ,measure_univ]

theorem quantile_moment (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ u, f (quantile μ u) ∂uniform) = ∫ x, f x ∂μ := by
  rw [← integral_map (quantile_measurable μ).aemeasurable hf.aestronglyMeasurable,quantile_pushforward]


end CanonicalQuantile
