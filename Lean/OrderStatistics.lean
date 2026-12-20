import CanonicalQuantile
noncomputable section
namespace OrderStatistics
open MeasureTheory ProbabilityTheory Set Filter Function CanonicalQuantile
open scoped BigOperators

def iid (μ : Measure ℝ) (m : ℕ) : Measure (Fin (m+1) → ℝ) := Measure.pi (fun _ : Fin (m+1) => μ)

def maximum (m : ℕ) (x : Fin (m+1) → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty x

def minimum (m : ℕ) (x : Fin (m+1) → ℝ) : ℝ := - maximum m (fun i => -x i)

theorem max_meas (m : ℕ) : Measurable (maximum m) := by
  have he : maximum m = Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin (m+1))).Nonempty) (fun i (x : Fin (m+1) → ℝ) => x i) := by
    funext x
    rw [Finset.sup'_apply]
    rfl
  rw [he]
  exact Finset.measurable_sup' (s := (Finset.univ : Finset (Fin (m+1)))) Finset.univ_nonempty (f := fun i (x : Fin (m+1) → ℝ) => x i) (fun i _ => measurable_pi_apply i)

theorem min_meas (m : ℕ) : Measurable (minimum m) := by
  have h : Measurable (fun x : Fin (m+1) → ℝ => fun i => -x i) := by fun_prop
  exact ((max_meas m).comp h).neg

theorem max_le (m : ℕ) (x : Fin (m+1) → ℝ) (t : ℝ) : maximum m x ≤ t ↔ ∀ i, x i ≤ t := by
  simp [maximum,Finset.sup'_le_iff]

theorem le_min (m : ℕ) (x : Fin (m+1) → ℝ) (t : ℝ) : t ≤ minimum m x ↔ ∀ i, t ≤ x i := by
  unfold minimum
  rw [le_neg, max_le]
  simp only [neg_le_neg_iff]

theorem min_gt (m : ℕ) (x : Fin (m+1) → ℝ) (t : ℝ) : t < minimum m x ↔ ∀ i, t < x i := by
  unfold minimum
  rw [lt_neg]
  have he : maximum m (fun i => -x i) < -t ↔ ∀ i, -x i < -t := by
    unfold maximum
    rw [Finset.sup'_lt_iff]
    simp
  rw [he]
  simp only [neg_lt_neg_iff]

theorem iid_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) : IsProbabilityMeasure (iid μ m) := by
  constructor
  rw [iid,Measure.pi_univ]
  simp

theorem maximum_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) (t : ℝ) :
    Measure.map (maximum m) (iid μ m) (Iic t) = (μ (Iic t))^(m+1) := by
  rw [Measure.map_apply (max_meas m) measurableSet_Iic]
  have he : maximum m ⁻¹' Iic t = univ.pi (fun _ : Fin (m+1) => Iic t) := by
    ext x
    simp [max_le,Pi.le_def]
  rw [he,iid,Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem minimum_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) (t : ℝ) :
    Measure.map (minimum m) (iid μ m) (Ioi t) = (μ (Ioi t))^(m+1) := by
  rw [Measure.map_apply (min_meas m) measurableSet_Ioi]
  have he : minimum m ⁻¹' Ioi t = univ.pi (fun _ : Fin (m+1) => Ioi t) := by
    ext x
    simp [min_gt]
  rw [he,iid,Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem uniform_max_cdf (m : ℕ) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    Measure.map (maximum m) (iid uniform m) (Iic t) = ENNReal.ofReal (t^(m+1)) := by
  letI := uniform_prob
  rw [maximum_cdf,uniform,Measure.restrict_apply measurableSet_Iic]
  have he : Iic t ∩ Ioo (0:ℝ) 1 = Ioc 0 t := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Ioo,mem_Ioc]
    constructor
    · exact fun h => ⟨h.2.1,h.1⟩
    · exact fun h => ⟨h.2,h.1,lt_of_le_of_lt h.2 ht.2⟩
  rw [he,Real.volume_Ioc,sub_zero,ENNReal.ofReal_pow ht.1.le]

theorem iid_quantile_map (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) :
    Measure.map (fun x : Fin (m+1) → ℝ => fun i => quantile μ (x i)) (iid uniform m) = iid μ m := by
  letI := uniform_prob
  haveI : ∀ i : Fin (m+1), SigmaFinite (Measure.map (quantile μ) uniform) := fun _ => by rw [quantile_pushforward]; infer_instance
  rw [iid,Measure.pi_map_pi (fun i => (quantile_measurable μ).aemeasurable)]
  simp only [quantile_pushforward,iid]

theorem max_monotone (f : ℝ → ℝ) (hm : MonotoneOn f (Ioo 0 1)) (m : ℕ) (x : Fin (m+1) → ℝ) (hx : ∀ i, x i ∈ Ioo (0:ℝ) 1) :
    maximum m (fun i => f (x i)) = f (maximum m x) := by
  have hmem : maximum m x ∈ Set.range x := by
    unfold maximum
    apply Finset.sup'_mem (range x) _ Finset.univ Finset.univ_nonempty x (fun i _ => mem_range_self i)
    intro a ha b hb
    rcases le_total a b with h|h
    · simpa [sup_eq_right.mpr h] using hb
    · simpa [sup_eq_left.mpr h] using ha
  obtain ⟨i,hi⟩ := hmem
  apply le_antisymm
  · apply (max_le _ _ _).mpr
    intro j
    rw [← hi]
    exact hm (hx j) (hx i) (by rw [hi]; exact (max_le m x (maximum m x)).mp le_rfl j)
  · rw [← hi]
    exact (max_le m (fun i => f (x i)) _).mp le_rfl i

#print axioms maximum_cdf
#print axioms minimum_tail
#print axioms uniform_max_cdf
#print axioms iid_quantile_map
#print axioms max_monotone
end OrderStatistics

namespace OrderStatistics
open MeasureTheory ProbabilityTheory Set Filter Function CanonicalQuantile

def maxDensity (m : ℕ) (u : ℝ) : ENNReal := ENNReal.ofReal ((m+1:ℝ)*u^m)

theorem max_density_interval (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫⁻ u in Ioc a b, maxDensity m u) = ENNReal.ofReal (b^(m+1)-a^(m+1)) := by
  have hi : IntervalIntegrable (fun u : ℝ => (m+1:ℝ)*u^m) volume a b := (continuous_const.mul (continuous_id.pow m)).intervalIntegrable a b
  have hn : ∀ᵐ u ∂volume.restrict (Ioc a b), 0 ≤ (m+1:ℝ)*u^m := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc a b) measurableSet_Ioc] with u hu
    exact mul_nonneg (by positivity) (pow_nonneg (le_trans ha hu.1.le) _)
  unfold maxDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hn,← intervalIntegral.integral_of_le hab,intervalIntegral.integral_const_mul,integral_pow]
  congr 1
  field_simp

theorem max_density_open (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫⁻ u in Ioo a b, maxDensity m u) = ENNReal.ofReal (b^(m+1)-a^(m+1)) := by
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo a b =ᵐ[(volume : Measure ℝ)] Ioc a b),max_density_interval m a b ha hab]

theorem maximum_density (m : ℕ) : Measure.map (maximum m) (iid uniform m) = uniform.withDensity (maxDensity m) := by
  letI := uniform_prob
  letI := iid_prob uniform m
  letI : IsProbabilityMeasure (Measure.map (maximum m) (iid uniform m)) := ⟨by rw [Measure.map_apply (max_meas m) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  apply Measure.ext_of_Iic
  intro t
  rw [maximum_cdf,withDensity_apply _ measurableSet_Iic,uniform,Measure.restrict_apply measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
  by_cases h0 : t ≤ 0
  · have he : Iic t ∩ Ioo (0:ℝ) 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hx'⟩
      exact (not_lt_of_ge (le_trans hx h0)) hx'.1
    rw [he,measure_empty,Measure.restrict_empty,lintegral_zero_measure,zero_pow (Nat.succ_ne_zero m)]
  by_cases h1 : t < 1
  · have ht : 0 < t := lt_of_not_ge h0
    have he : Iic t ∩ Ioo (0:ℝ) 1 = Ioc 0 t := by
      ext x
      simp only [mem_inter_iff,mem_Iic,mem_Ioo,mem_Ioc]
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,lt_of_le_of_lt h.2 h1⟩⟩
    rw [he,Real.volume_Ioc,sub_zero,max_density_interval m 0 t (by norm_num) ht.le,zero_pow (Nat.succ_ne_zero m),sub_zero,ENNReal.ofReal_pow ht.le]
  · have he : Iic t ∩ Ioo (0:ℝ) 1 = Ioo 0 1 := inter_eq_right.mpr (fun x hx => le_trans hx.2.le (le_of_not_gt h1))
    rw [he,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,one_pow,max_density_open m 0 1 (by norm_num) (by norm_num)]
    simp

#print axioms maximum_density
end OrderStatistics

namespace OrderStatistics
open MeasureTheory ProbabilityTheory Set Filter Function CanonicalQuantile

def minDensity (m : ℕ) (u : ℝ) : ENNReal := ENNReal.ofReal ((m+1:ℝ)*(1-u)^m)

theorem min_density_interval (m : ℕ) (a b : ℝ) (hb : b ≤ 1) (hab : a ≤ b) :
    (∫⁻ u in Ioc a b, minDensity m u) = ENNReal.ofReal ((1-a)^(m+1)-(1-b)^(m+1)) := by
  have hi : IntervalIntegrable (fun u : ℝ => (m+1:ℝ)*(1-u)^m) volume a b := (continuous_const.mul ((continuous_const.sub continuous_id).pow m)).intervalIntegrable a b
  have hn : ∀ᵐ u ∂volume.restrict (Ioc a b), 0 ≤ (m+1:ℝ)*(1-u)^m := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc a b) measurableSet_Ioc] with u hu
    exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr (le_trans hu.2 hb)) _)
  unfold minDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hn,← intervalIntegral.integral_of_le hab,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^m) 1,integral_pow]
  congr 1
  field_simp

theorem min_density_open (m : ℕ) (a b : ℝ) (hb : b ≤ 1) (hab : a ≤ b) :
    (∫⁻ u in Ioo a b, minDensity m u) = ENNReal.ofReal ((1-a)^(m+1)-(1-b)^(m+1)) := by
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo a b =ᵐ[(volume : Measure ℝ)] Ioc a b),min_density_interval m a b hb hab]


theorem minimum_density (m : ℕ) : Measure.map (minimum m) (iid uniform m) = uniform.withDensity (minDensity m) := by
  letI := uniform_prob
  letI := iid_prob uniform m
  let M := Measure.map (minimum m) (iid uniform m)
  let N := uniform.withDensity (minDensity m)
  letI : IsProbabilityMeasure M := ⟨by dsimp only [M]; rw [Measure.map_apply (min_meas m) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  letI : IsProbabilityMeasure N := ⟨by dsimp only [N]; rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,uniform,min_density_open m 0 1 (by norm_num) (by norm_num)]; simp⟩
  change M = N
  have htail (t : ℝ) : M (Ioi t) = N (Ioi t) := by
    dsimp only [M,N]
    rw [minimum_tail,withDensity_apply _ measurableSet_Ioi,uniform,Measure.restrict_apply measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
    by_cases h0 : t ≤ 0
    · have he : Ioi t ∩ Ioo (0:ℝ) 1 = Ioo 0 1 := inter_eq_right.mpr (fun x hx => lt_of_le_of_lt h0 hx.1)
      rw [he,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,one_pow,min_density_open m 0 1 (by norm_num) (by norm_num)]
      simp
    by_cases h1 : t < 1
    · have he : Ioi t ∩ Ioo (0:ℝ) 1 = Ioo t 1 := by
        ext x
        simp only [mem_inter_iff,mem_Ioi,mem_Ioo]
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,lt_trans (lt_of_not_ge h0) h.1,h.2⟩⟩
      rw [he,Real.volume_Ioo,min_density_open m t 1 (by norm_num) h1.le,sub_self,zero_pow (Nat.succ_ne_zero m),sub_zero,ENNReal.ofReal_pow (sub_nonneg.mpr h1.le)]
    · have he : Ioi t ∩ Ioo (0:ℝ) 1 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx,hx'⟩
        exact (not_lt_of_ge (le_trans (le_of_not_gt h1) hx.le)) hx'.2
      rw [he,measure_empty,Measure.restrict_empty,lintegral_zero_measure,zero_pow (Nat.succ_ne_zero m)]
  apply Measure.ext_of_Iic
  intro t
  have hM := measure_compl (μ := M) (s := Ioi t) measurableSet_Ioi (measure_ne_top M _)
  have hN := measure_compl (μ := N) (s := Ioi t) measurableSet_Ioi (measure_ne_top N _)
  rw [compl_Ioi,measure_univ] at hM hN
  rw [hM,hN,htail]

theorem iid_uniform_ae (m : ℕ) : ∀ᵐ x ∂iid uniform m, ∀ i, x i ∈ Ioo (0:ℝ) 1 := by
  letI := uniform_prob
  letI := iid_prob uniform m
  have he : {x : Fin (m+1) → ℝ | ¬ ∀ i, x i ∈ Ioo (0:ℝ) 1} = (univ.pi (fun _ : Fin (m+1) => Ioo (0:ℝ) 1))ᶜ := by ext x; simp
  have hm : MeasurableSet (univ.pi (fun _ : Fin (m+1) => Ioo (0:ℝ) 1)) := by exact MeasurableSet.pi (to_countable _) (fun _ _ => measurableSet_Ioo)
  rw [ae_iff,he,measure_compl hm (measure_ne_top (iid uniform m) _),measure_univ,iid,Measure.pi_pi]
  simp [uniform,Measure.restrict_apply measurableSet_Ioo,Real.volume_Ioo]

theorem minimum_monotone (f : ℝ → ℝ) (hm : MonotoneOn f (Ioo 0 1)) (m : ℕ) (x : Fin (m+1) → ℝ) (hx : ∀ i, x i ∈ Ioo (0:ℝ) 1) :
    minimum m (fun i => f (x i)) = f (minimum m x) := by
  have hmem : maximum m (fun i => -x i) ∈ Set.range (fun i => -x i) := by
    unfold maximum
    apply Finset.sup'_mem _ _ Finset.univ Finset.univ_nonempty _ (fun i _ => mem_range_self i)
    intro a ha b hb
    rcases le_total a b with h|h
    · simpa [sup_eq_right.mpr h] using hb
    · simpa [sup_eq_left.mpr h] using ha
  obtain ⟨i,hi⟩ := hmem
  have hi' : x i = minimum m x := by unfold minimum; rw [← hi,neg_neg]
  apply le_antisymm
  · rw [← hi']; exact (le_min m (fun j => f (x j)) _).mp le_rfl i
  · apply (le_min _ _ _).mpr
    intro j
    rw [← hi']
    exact hm (hx i) (hx j) (by rw [hi']; exact (le_min m x (minimum m x)).mp le_rfl j)

theorem max_quantile_law (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) :
    Measure.map (maximum m) (iid μ m) = Measure.map (quantile μ) (uniform.withDensity (maxDensity m)) := by
  have hm : Measurable (fun x : Fin (m+1) → ℝ => fun i => quantile μ (x i)) := measurable_pi_lambda _ (fun i => (quantile_measurable μ).comp (measurable_pi_apply i))
  rw [← iid_quantile_map μ m,← maximum_density,Measure.map_map (max_meas m) hm,Measure.map_map (quantile_measurable μ) (max_meas m)]
  apply Measure.map_congr
  filter_upwards [iid_uniform_ae m] with x hx
  exact max_monotone _ (quantile_monotone μ) m x hx

theorem min_quantile_law (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) :
    Measure.map (minimum m) (iid μ m) = Measure.map (quantile μ) (uniform.withDensity (minDensity m)) := by
  have hm : Measurable (fun x : Fin (m+1) → ℝ => fun i => quantile μ (x i)) := measurable_pi_lambda _ (fun i => (quantile_measurable μ).comp (measurable_pi_apply i))
  rw [← iid_quantile_map μ m,← minimum_density,Measure.map_map (min_meas m) hm,Measure.map_map (quantile_measurable μ) (min_meas m)]
  apply Measure.map_congr
  filter_upwards [iid_uniform_ae m] with x hx
  exact minimum_monotone _ (quantile_monotone μ) m x hx

#print axioms minimum_density
#print axioms iid_uniform_ae
#print axioms minimum_monotone
#print axioms max_quantile_law
#print axioms min_quantile_law
end OrderStatistics

namespace OrderStatistics
open MeasureTheory ProbabilityTheory Set Filter Function CanonicalQuantile

theorem max_expectation (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) :
    (∫ x, maximum m x ∂iid μ m) = ∫ u, (m+1:ℝ)*u^m*quantile μ u ∂uniform := by
  rw [← integral_map (max_meas m).aemeasurable (by fun_prop : StronglyMeasurable (fun x : ℝ => x)).aestronglyMeasurable,max_quantile_law,integral_map (quantile_measurable μ).aemeasurable (by fun_prop : StronglyMeasurable (fun x : ℝ => x)).aestronglyMeasurable]
  have hm : Measurable (maxDensity m) := by unfold maxDensity; fun_prop
  have hf : ∀ᵐ u ∂uniform, maxDensity m u < ⊤ := ae_of_all _ fun u => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm hf (quantile μ)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0:ℝ) 1) measurableSet_Ioo] with u hu
  simp [maxDensity,ENNReal.toReal_ofReal (mul_nonneg (by positivity : 0 ≤ (m+1:ℝ)) (pow_nonneg hu.1.le _)),smul_eq_mul]

theorem min_expectation (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) :
    (∫ x, minimum m x ∂iid μ m) = ∫ u, (m+1:ℝ)*(1-u)^m*quantile μ u ∂uniform := by
  rw [← integral_map (min_meas m).aemeasurable (by fun_prop : StronglyMeasurable (fun x : ℝ => x)).aestronglyMeasurable,min_quantile_law,integral_map (quantile_measurable μ).aemeasurable (by fun_prop : StronglyMeasurable (fun x : ℝ => x)).aestronglyMeasurable]
  have hm : Measurable (minDensity m) := by unfold minDensity; fun_prop
  have hf : ∀ᵐ u ∂uniform, minDensity m u < ⊤ := ae_of_all _ fun u => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm hf (quantile μ)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0:ℝ) 1) measurableSet_Ioo] with u hu
  simp [minDensity,ENNReal.toReal_ofReal (mul_nonneg (by positivity : 0 ≤ (m+1:ℝ)) (pow_nonneg (sub_nonneg.mpr hu.2.le) _)),smul_eq_mul]

#print axioms max_expectation
#print axioms min_expectation
end OrderStatistics
