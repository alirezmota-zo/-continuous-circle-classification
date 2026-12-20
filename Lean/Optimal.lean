import CanonicalQuantile
import Mathlib.Tactic
namespace QuantileOptimal
open MeasureTheory ProbabilityTheory Set Filter Function CanonicalQuantile
noncomputable section


abbrev Pair := ℝ × ℝ

def IsCoupling (γ : Measure Pair) (μ ν : Measure ℝ) : Prop :=
  Measure.map Prod.fst γ = μ ∧ Measure.map Prod.snd γ = ν

def sync (μ ν : Measure ℝ) : Measure Pair :=
  Measure.map (fun u => (quantile μ u, quantile ν u)) uniform

theorem sync_measurable (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Measurable (fun u => (quantile μ u, quantile ν u)) :=
  (quantile_measurable μ).prodMk (quantile_measurable ν)

theorem sync_prob (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (sync μ ν) := by
  letI := uniform_prob
  constructor
  rw [sync, Measure.map_apply (sync_measurable μ ν) MeasurableSet.univ, preimage_univ, measure_univ]

theorem sync_coupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsCoupling (sync μ ν) μ ν := by
  constructor
  · rw [sync, Measure.map_map measurable_fst (sync_measurable μ ν)]
    exact quantile_pushforward μ
  · rw [sync, Measure.map_map measurable_snd (sync_measurable μ ν)]
    exact quantile_pushforward ν

theorem coupling_prob (γ : Measure Pair) (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    (hγ : IsCoupling γ μ ν) : IsProbabilityMeasure γ := by
  constructor
  have h := congrArg (fun m : Measure ℝ => m univ) hγ.1
  change (Measure.map Prod.fst γ) univ = μ univ at h
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
  exact h.trans (measure_univ (μ := μ))

def cross (a b : ℝ) : Set Pair := {p | p.1 ≤ a ∧ b < p.2}
def crossR (a b : ℝ) : Set Pair := {p | p.2 ≤ a ∧ b < p.1}

theorem cross_measurable (a b : ℝ) : MeasurableSet (cross a b) :=
  (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const measurable_snd)

theorem crossR_measurable (a b : ℝ) : MeasurableSet (crossR a b) :=
  (measurableSet_le measurable_snd measurable_const).inter
    (measurableSet_lt measurable_const measurable_fst)

theorem sdiff_lower {X : Type*} [MeasurableSpace X] (m : Measure X) (A B : Set X) :
    m A - m B ≤ m (A \ B) := by
  rw [tsub_le_iff_right]
  calc
    m A ≤ m ((A \ B) ∪ B) := measure_mono (by
      intro x hx
      by_cases h : x ∈ B
      · exact Or.inr h
      · exact Or.inl ⟨hx,h⟩)
    _ ≤ m (A \ B) + m B := measure_union_le _ _

theorem cross_lower (γ : Measure Pair) (μ ν : Measure ℝ)
    (hγ : IsCoupling γ μ ν) (a b : ℝ) :
    μ (Iic a) - ν (Iic b) ≤ γ (cross a b) := by
  have h₁ : γ (Prod.fst ⁻¹' Iic a) = μ (Iic a) := by
    rw [← hγ.1, Measure.map_apply measurable_fst measurableSet_Iic]
  have h₂ : γ (Prod.snd ⁻¹' Iic b) = ν (Iic b) := by
    rw [← hγ.2, Measure.map_apply measurable_snd measurableSet_Iic]
  have he : Prod.fst ⁻¹' Iic a \ Prod.snd ⁻¹' Iic b = cross a b := by
    ext p
    simp [cross,not_le]
  rw [← h₁, ← h₂, ← he]
  exact sdiff_lower γ _ _

theorem crossR_lower (γ : Measure Pair) (μ ν : Measure ℝ)
    (hγ : IsCoupling γ μ ν) (a b : ℝ) :
    ν (Iic a) - μ (Iic b) ≤ γ (crossR a b) := by
  have h₁ : γ (Prod.snd ⁻¹' Iic a) = ν (Iic a) := by
    rw [← hγ.2, Measure.map_apply measurable_snd measurableSet_Iic]
  have h₂ : γ (Prod.fst ⁻¹' Iic b) = μ (Iic b) := by
    rw [← hγ.1, Measure.map_apply measurable_fst measurableSet_Iic]
  have he : Prod.snd ⁻¹' Iic a \ Prod.fst ⁻¹' Iic b = crossR a b := by
    ext p
    simp [crossR,not_le]
  rw [← h₁, ← h₂, ← he]
  exact sdiff_lower γ _ _

theorem uniform_inter (s : Set ℝ) (hs : MeasurableSet s) :
    uniform (s ∩ Ioo 0 1) = uniform s := by
  rw [uniform, Measure.restrict_apply (hs.inter measurableSet_Ioo), Measure.restrict_apply hs]
  simp [inter_assoc]

theorem quantile_sdiff (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a b : ℝ) :
    uniform ((quantile μ ⁻¹' Iic a) \ (quantile ν ⁻¹' Iic b)) =
      μ (Iic a) - ν (Iic b) := by
  letI := uniform_prob
  let A := (quantile μ ⁻¹' Iic a) ∩ Ioo 0 1
  let B := (quantile ν ⁻¹' Iic b) ∩ Ioo 0 1
  have hAm : MeasurableSet A := ((quantile_measurable μ) measurableSet_Iic).inter measurableSet_Ioo
  have hBm : MeasurableSet B := ((quantile_measurable ν) measurableSet_Iic).inter measurableSet_Ioo
  have hA : uniform A = μ (Iic a) := by
    dsimp only [A]
    rw [uniform_inter _ ((quantile_measurable μ) measurableSet_Iic),
        ← Measure.map_apply (quantile_measurable μ) measurableSet_Iic, quantile_pushforward μ]
  have hB : uniform B = ν (Iic b) := by
    dsimp only [B]
    rw [uniform_inter _ ((quantile_measurable ν) measurableSet_Iic),
        ← Measure.map_apply (quantile_measurable ν) measurableSet_Iic, quantile_pushforward ν]
  have he : ((quantile μ ⁻¹' Iic a) \ (quantile ν ⁻¹' Iic b)) ∩ Ioo 0 1 = A \ B := by
    ext u
    change ((quantile μ u ≤ a ∧ ¬ quantile ν u ≤ b) ∧ u ∈ Ioo 0 1) ↔ ((quantile μ u ≤ a ∧ u ∈ Ioo 0 1) ∧ ¬ (quantile ν u ≤ b ∧ u ∈ Ioo 0 1))
    tauto
  rw [← uniform_inter _ (((quantile_measurable μ) measurableSet_Iic).diff ((quantile_measurable ν) measurableSet_Iic)), he, ← hA, ← hB]
  rcases le_total (cdf μ a) (cdf ν b) with h | h
  · have hAB : A ⊆ B := by
      rintro u ⟨hu,hi⟩
      exact ⟨(quantile_le_iff ν hi).mpr (le_trans ((quantile_le_iff μ hi).mp hu) h), hi⟩
    have he : A \ B = ∅ := by ext u; simp only [Set.mem_diff,Set.mem_empty_iff_false,iff_false]; exact fun h => h.2 (hAB h.1)
    rw [he, measure_empty, tsub_eq_zero_of_le (measure_mono hAB)]
  · have hBA : B ⊆ A := by
      rintro u ⟨hu,hi⟩
      exact ⟨(quantile_le_iff μ hi).mpr (le_trans ((quantile_le_iff ν hi).mp hu) h), hi⟩
    exact measure_diff hBA hBm.nullMeasurableSet (measure_ne_top _ _)

theorem sync_cross (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a b : ℝ) :
    sync μ ν (cross a b) = μ (Iic a) - ν (Iic b) := by
  rw [sync,Measure.map_apply (sync_measurable μ ν) (cross_measurable a b)]
  have he : (fun u => (quantile μ u,quantile ν u)) ⁻¹' cross a b =
      (quantile μ ⁻¹' Iic a) \ (quantile ν ⁻¹' Iic b) := by
    ext u
    simp [cross,not_le]
  rw [he]
  exact quantile_sdiff μ ν a b

theorem sync_crossR (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a b : ℝ) :
    sync μ ν (crossR a b) = ν (Iic a) - μ (Iic b) := by
  rw [sync,Measure.map_apply (sync_measurable μ ν) (crossR_measurable a b)]
  have he : (fun u => (quantile μ u,quantile ν u)) ⁻¹' crossR a b =
      (quantile ν ⁻¹' Iic a) \ (quantile μ ⁻¹' Iic b) := by
    ext u
    simp [crossR,not_le]
  rw [he]
  exact quantile_sdiff ν μ a b

def thresholds : Set (Pair × Pair) :=
    {r | r.1 ∈ cross (min r.2.1 r.2.2) (max r.2.1 r.2.2) ∨
         r.1 ∈ crossR (min r.2.1 r.2.2) (max r.2.1 r.2.2)}

def layer : Pair × Pair → ENNReal := thresholds.indicator (fun _ => 1)

theorem thresholds_measurable : MeasurableSet thresholds := by
  have h1 : Measurable (fun r : Pair × Pair => r.1.1) := by fun_prop
  have h2 : Measurable (fun r : Pair × Pair => r.1.2) := by fun_prop
  have h3 : Measurable (fun r : Pair × Pair => min r.2.1 r.2.2) := by fun_prop
  have h4 : Measurable (fun r : Pair × Pair => max r.2.1 r.2.2) := by fun_prop
  exact ((measurableSet_le h1 h3).inter (measurableSet_lt h4 h2)).union ((measurableSet_le h2 h3).inter (measurableSet_lt h4 h1))

theorem layer_measurable : Measurable layer :=
  measurable_const.indicator thresholds_measurable

theorem cross_disjoint (a b : ℝ) (hab : a ≤ b) : Disjoint (cross a b) (crossR a b) := by
  rw [Set.disjoint_left]
  intro p h₁ h₂
  have h₁' : p.1 ≤ a ∧ b < p.2 := h₁
  have h₂' : p.2 ≤ a ∧ b < p.1 := h₂
  linarith [h₁'.1,h₂'.2]

theorem thresholds_iff (p t : Pair) :
    (p,t) ∈ thresholds ↔
      t ∈ Ico (min p.1 p.2) (max p.1 p.2) ×ˢ Ico (min p.1 p.2) (max p.1 p.2) := by
  change (p.1 ≤ min t.1 t.2 ∧ max t.1 t.2 < p.2) ∨
    (p.2 ≤ min t.1 t.2 ∧ max t.1 t.2 < p.1) ↔ _
  rcases le_total p.1 p.2 with h | h
  · rw [min_eq_left h,max_eq_right h]
    simp only [le_min_iff,max_lt_iff,mem_prod,mem_Ico]
    constructor
    · rintro ((⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩) | (⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩))
      · exact ⟨⟨h₁,h₃⟩,⟨h₂,h₄⟩⟩
      · exfalso; linarith
    · rintro ⟨⟨h₁,h₃⟩,⟨h₂,h₄⟩⟩
      exact Or.inl ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
  · rw [min_eq_right h,max_eq_left h]
    simp only [le_min_iff,max_lt_iff,mem_prod,mem_Ico]
    constructor
    · rintro ((⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩) | (⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩))
      · exfalso; linarith
      · exact ⟨⟨h₁,h₃⟩,⟨h₂,h₄⟩⟩
    · rintro ⟨⟨h₁,h₃⟩,⟨h₂,h₄⟩⟩
      exact Or.inr ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩

def area : Measure Pair := (volume : Measure ℝ).prod volume

theorem layer_area (p : Pair) :
    (∫⁻ t, layer (p,t) ∂area) = ENNReal.ofReal ((p.1-p.2)^2) := by
  let S := Ico (min p.1 p.2) (max p.1 p.2)
  have he : (fun t : Pair => layer (p,t)) = (S ×ˢ S).indicator (fun _ => 1) := by
    funext t
    by_cases h : (p,t) ∈ thresholds
    · have hh : t ∈ S ×ˢ S := (thresholds_iff p t).mp h
      simp [layer,h,hh]
    · have hh : t ∉ S ×ˢ S := fun hh => h ((thresholds_iff p t).mpr hh)
      simp [layer,h,hh]
  have hS : MeasurableSet S := measurableSet_Ico
  rw [he,lintegral_indicator_const (hS.prod hS),one_mul,area,Measure.prod_prod,Real.volume_Ico,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr (le_trans (min_le_left _ _) (le_max_left _ _)))]
  congr 1
  rcases le_total p.1 p.2 with h|h
  · rw [min_eq_left h,max_eq_right h]; ring
  · rw [min_eq_right h,max_eq_left h]; ring

theorem layer_mass (γ : Measure Pair) (t : Pair) :
    (∫⁻ p, layer (p,t) ∂γ) =
      γ (cross (min t.1 t.2) (max t.1 t.2)) +
      γ (crossR (min t.1 t.2) (max t.1 t.2)) := by
  let A := cross (min t.1 t.2) (max t.1 t.2)
  let B := crossR (min t.1 t.2) (max t.1 t.2)
  have he : (fun p : Pair => layer (p,t)) = (A ∪ B).indicator (fun _ => 1) := by
    funext p
    by_cases h : (p,t) ∈ thresholds
    · have hh : p ∈ A ∪ B := h
      simp [layer,h,hh]
    · have hh : p ∉ A ∪ B := h
      simp [layer,h,hh]
  have hA : MeasurableSet A := cross_measurable _ _
  have hB : MeasurableSet B := crossR_measurable _ _
  rw [he,lintegral_indicator_const (hA.union hB),one_mul]
  exact measure_union (cross_disjoint _ _ (le_trans (min_le_left _ _) (le_max_left _ _))) hB

def cost (γ : Measure Pair) : ENNReal :=
    ∫⁻ p, ENNReal.ofReal ((p.1-p.2)^2) ∂γ

theorem cost_layers (γ : Measure Pair) [SFinite γ] :
    cost γ = ∫⁻ t, (γ (cross (min t.1 t.2) (max t.1 t.2)) +
      γ (crossR (min t.1 t.2) (max t.1 t.2))) ∂area := by
  unfold cost
  haveI : SFinite area := by unfold area; infer_instance
  calc
    _ = ∫⁻ p, ∫⁻ t, layer (p,t) ∂area ∂γ := by
      apply lintegral_congr
      intro p
      exact (layer_area p).symm
    _ = ∫⁻ z, layer z ∂(γ.prod area) := (lintegral_prod _ layer_measurable.aemeasurable).symm
    _ = ∫⁻ t, ∫⁻ p, layer (p,t) ∂γ ∂area := lintegral_prod_symm _ layer_measurable.aemeasurable
    _ = _ := lintegral_congr (layer_mass γ)

theorem sync_minimizes (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (γ : Measure Pair) (hγ : IsCoupling γ μ ν) :
    cost (sync μ ν) ≤ cost γ := by
  letI := coupling_prob γ μ ν hγ
  letI := sync_prob μ ν
  rw [cost_layers,cost_layers]
  apply lintegral_mono
  intro t
  dsimp only
  rw [sync_cross,sync_crossR]
  exact add_le_add (cross_lower γ μ ν hγ _ _) (crossR_lower γ μ ν hγ _ _)

def W2sq (μ ν : Measure ℝ) : ENNReal := ⨅ (γ : Measure Pair) (_ : IsCoupling γ μ ν), cost γ

theorem W2sq_eq_sync (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    W2sq μ ν = cost (sync μ ν) := by
  apply le_antisymm
  · unfold W2sq
    exact le_trans (iInf_le _ (sync μ ν)) (iInf_le _ (sync_coupling μ ν))
  · unfold W2sq
    exact le_iInf fun γ => le_iInf fun hγ => sync_minimizes μ ν γ hγ

theorem quantile_cost (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    W2sq μ ν = ∫⁻ u, ENNReal.ofReal ((quantile μ u-quantile ν u)^2) ∂uniform := by
  rw [W2sq_eq_sync,cost,sync,lintegral_map (by fun_prop) (sync_measurable μ ν)]

#print axioms sync_coupling
#print axioms sync_cross
#print axioms sync_crossR
#print axioms layer_area
#print axioms cost_layers
#print axioms sync_minimizes
#print axioms W2sq_eq_sync
#print axioms quantile_cost
end
end QuantileOptimal
