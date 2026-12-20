import AngularMoments
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology
noncomputable section
namespace CanonicalQuantile
theorem monotone_profiles_ae (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hmf : MonotoneOn f (Ioo 0 1)) (hmg : MonotoneOn g (Ioo 0 1))
    (hmap : Measure.map f uniform = Measure.map g uniform) : f =ᵐ[uniform] g := by
  letI := uniform_prob
  have hA : ∀ r : ℚ, ((f ⁻¹' Iic (r:ℝ) ∩ Ioo 0 1):Set ℝ) =ᵐ[uniform] ((g ⁻¹' Iic (r:ℝ) ∩ Ioo 0 1):Set ℝ) := by
    intro r
    let A := f ⁻¹' Iic (r:ℝ) ∩ Ioo 0 1
    let B := g ⁻¹' Iic (r:ℝ) ∩ Ioo 0 1
    have hAm : MeasurableSet A := (hf measurableSet_Iic).inter measurableSet_Ioo
    have hBm : MeasurableSet B := (hg measurableSet_Iic).inter measurableSet_Ioo
    have he : uniform A = uniform B := by
      have h := congrArg (fun m : Measure ℝ => m (Iic (r:ℝ))) hmap
      change (Measure.map f uniform) (Iic (r:ℝ)) = (Measure.map g uniform) (Iic (r:ℝ)) at h
      rw [Measure.map_apply hf measurableSet_Iic,Measure.map_apply hg measurableSet_Iic,uniform,Measure.restrict_apply (hf measurableSet_Iic),Measure.restrict_apply (hg measurableSet_Iic)] at h
      change (volume.restrict (Ioo 0 1)) A = (volume.restrict (Ioo 0 1)) B
      rw [Measure.restrict_apply hAm,Measure.restrict_apply hBm]
      simp only [A,B,inter_assoc,inter_self]
      exact h
    have hab : A ⊆ B ∨ B ⊆ A := by
      by_cases h : A ⊆ B
      · exact Or.inl h
      · right
        obtain ⟨a,ha,han⟩ := not_subset.mp h
        intro b hb
        have ha' : f a ≤ (r:ℝ) ∧ a ∈ Ioo (0:ℝ) 1 := ha
        have hb' : g b ≤ (r:ℝ) ∧ b ∈ Ioo (0:ℝ) 1 := hb
        have hag : (r:ℝ) < g a := by
          by_contra! hle
          exact han ⟨hle,ha'.2⟩
        have hba : b ≤ a := by
          by_contra! hh
          exact (not_le_of_gt hag) (le_trans (hmg ha'.2 hb'.2 hh.le) hb'.1)
        exact ⟨le_trans (hmf hb'.2 ha'.2 hba) ha'.1,hb'.2⟩
    rw [ae_eq_set]
    rcases hab with h|h
    · exact ⟨by rw [diff_eq_empty.mpr h,measure_empty],by rw [measure_diff h hAm.nullMeasurableSet (measure_ne_top _ _),he,tsub_self]⟩
    · exact ⟨by rw [measure_diff h hBm.nullMeasurableSet (measure_ne_top _ _),he,tsub_self],by rw [diff_eq_empty.mpr h,measure_empty]⟩
  have hh : ∀ᵐ u ∂uniform, ∀ r : ℚ, u ∈ (f ⁻¹' Iic (r:ℝ) ∩ Ioo 0 1) ↔ u ∈ (g ⁻¹' Iic (r:ℝ) ∩ Ioo 0 1) := by
    rw [ae_all_iff]
    intro r
    filter_upwards [hA r] with u hu
    exact Iff.of_eq hu
  filter_upwards [hh,ae_restrict_mem (μ := volume) (s := Ioo (0:ℝ) 1) measurableSet_Ioo] with u hu hi
  apply le_antisymm
  · by_contra! hn
    obtain ⟨r,hr₁,hr₂⟩ := exists_rat_btwn hn
    exact (not_le_of_gt hr₂) ((hu r).mpr ⟨hr₁.le,hi⟩).1
  · by_contra! hn
    obtain ⟨r,hr₁,hr₂⟩ := exists_rat_btwn hn
    exact (not_le_of_gt hr₂) ((hu r).mp ⟨hr₁.le,hi⟩).1


theorem uniform_reflection : Measure.map (fun u : ℝ => 1-u) uniform = uniform := by
  have hm : Measurable (fun u : ℝ => 1-u) := by fun_prop
  ext s hs
  rw [Measure.map_apply hm hs,uniform,Measure.restrict_apply (hm hs),Measure.restrict_apply hs]
  have he : (fun u : ℝ => 1-u) ⁻¹' s ∩ Ioo 0 1 =
      (fun u : ℝ => 1-u) ⁻¹' (s ∩ Ioo 0 1) := by
    ext u
    simp only [mem_inter_iff,mem_preimage,mem_Ioo]
    constructor <;> rintro ⟨hu,h₁,h₂⟩ <;> exact ⟨hu,by linarith,by linarith⟩
  rw [he,← Measure.map_apply hm (hs.inter measurableSet_Ioo),
    Measure.map_sub_left_eq_self (volume:Measure ℝ) 1]

theorem neg_quantile_reflection (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    quantile (Measure.map (fun x : ℝ => -x) μ) =ᵐ[uniform] (fun u => -quantile μ (1-u)) := by
  have hm : Measurable (fun x : ℝ => -x) := by fun_prop
  have hr : Measurable (fun x : ℝ => 1-x) := by fun_prop
  let ν := Measure.map (fun x : ℝ => -x) μ
  letI : IsProbabilityMeasure ν := ⟨by rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hg : Measurable (fun u : ℝ => -quantile μ (1-u)) := hm.comp ((quantile_measurable μ).comp hr)
  have hmono : MonotoneOn (fun u : ℝ => -quantile μ (1-u)) (Ioo 0 1) := by
    intro u hu v hv huv
    apply neg_le_neg
    exact quantile_monotone μ (by constructor <;> linarith [hv.1,hv.2])
      (by constructor <;> linarith [hu.1,hu.2]) (by linarith)
  apply monotone_profiles_ae _ _ (quantile_measurable ν) hg (quantile_monotone ν) hmono
  rw [quantile_pushforward]
  have h1 : Measure.map (fun u : ℝ => quantile μ (1-u)) uniform = μ := by
    change Measure.map (quantile μ ∘ (fun u : ℝ => 1-u)) uniform = μ
    rw [← Measure.map_map (quantile_measurable μ) hr,uniform_reflection,quantile_pushforward]
  change ν = Measure.map ((fun x : ℝ => -x) ∘ (fun u : ℝ => quantile μ (1-u))) uniform
  rw [← Measure.map_map hm (show Measurable (fun u : ℝ => quantile μ (1-u)) from (quantile_measurable μ).comp hr),h1]

#print axioms monotone_profiles_ae
#print axioms uniform_reflection
#print axioms neg_quantile_reflection
end CanonicalQuantile
