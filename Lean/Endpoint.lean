import Planar
import Existence
noncomputable section
namespace CircleEndpoint
open MeasureTheory Set Filter Function Real PlanarTarget
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

abbrev AAngle := AddCircle (2*Real.pi)

def angleLaw : Measure AAngle := ENNReal.ofReal (1/(2*Real.pi)) • volume

def point (L : ℝ) (θ : AAngle) : Plane := (L*Real.Angle.cos θ,L*Real.Angle.sin θ)
theorem point_measurable (L : ℝ) : Measurable (point L) := by
  have hc : Continuous (point L) := (continuous_const.mul Real.Angle.continuous_cos).prodMk (continuous_const.mul Real.Angle.continuous_sin)
  exact hc.measurable

def circleLaw (L : ℝ) : Measure Plane := Measure.map (point L) angleLaw

theorem angle_pull : Measure.map (fun x : ℝ => (x : AAngle)) (volume.restrict (Ioc 0 (2*Real.pi))) = volume := by
  simpa using (AddCircle.measurePreserving_mk (2*Real.pi) 0).map_eq

theorem circle_volume : (volume : Measure AAngle) univ = ENNReal.ofReal (2*Real.pi) := by
  rw [← angle_pull, Measure.map_apply (AddCircle.measurePreserving_mk (2*Real.pi) 0).measurable MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero]

theorem angle_probability : IsProbabilityMeasure angleLaw := by
  constructor
  rw [angleLaw, Measure.smul_apply, smul_eq_mul, circle_volume, ← ENNReal.ofReal_mul (by positivity)]
  have h : 1/(2*Real.pi)*(2*Real.pi)=1 := by field_simp [Real.pi_ne_zero]
  rw [h, ENNReal.ofReal_one]

theorem circle_probability (L : ℝ) : IsProbabilityMeasure (circleLaw L) := by
  letI := angle_probability
  constructor
  rw [circleLaw, Measure.map_apply (point_measurable L) MeasurableSet.univ, preimage_univ, measure_univ]

theorem point_norm (L : ℝ) (θ : AAngle) : sqNorm (point L θ) = L^2 := by
  induction θ using Real.Angle.induction_on
  rename_i x
  simp only [sqNorm, point, Real.Angle.cos_coe, Real.Angle.sin_coe]
  linear_combination L^2 * Real.sin_sq_add_cos_sq x

theorem circle_norm (L : ℝ) : ∀ᵐ p ∂circleLaw L, sqNorm p = L^2 := by
  rw [circleLaw, ae_map_iff (point_measurable L).aemeasurable (by exact measurableSet_eq_fun (by unfold sqNorm; fun_prop) measurable_const)]
  exact ae_of_all _ (point_norm L)

theorem circle_moment (L : ℝ) : Integrable sqNorm (circleLaw L) := by
  letI := circle_probability L
  exact (integrable_const (L^2)).congr (show sqNorm =ᵐ[circleLaw L] (fun _ => L^2) from circle_norm L).symm

theorem angle_translation (φ : AAngle) : Measure.map (fun θ : AAngle => θ+φ) angleLaw = angleLaw := by
  unfold angleLaw
  rw [Measure.map_smul, (measurePreserving_add_right (volume : Measure AAngle) φ).map_eq]

theorem choose_angle (a b : ℝ) (h : a^2+b^2=1) : ∃ φ : ℝ, Real.cos φ=a ∧ Real.sin φ= -b := by
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
  have hs : Real.sqrt (1-a^2)=|b| := by rw [show 1-a^2=b^2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hb : b ≤ 0
  · exact ⟨Real.arccos a, Real.cos_arccos ha.1 ha.2, by rw [Real.sin_arccos, hs, abs_of_nonpos hb]⟩
  · exact ⟨-Real.arccos a, by rw [Real.cos_neg, Real.cos_arccos ha.1 ha.2], by rw [Real.sin_neg, Real.sin_arccos, hs, abs_of_pos (lt_of_not_ge hb)]⟩

theorem circle_rotation (L : ℝ) : RotationInvariant (circleLaw L) := by
  intro a b h
  obtain ⟨φ,hc,hs⟩ := choose_angle a b h
  have hp : (rot a b) ∘ point L = point L ∘ (fun θ : AAngle => θ+(φ : AAngle)) := by
    funext θ
    simp only [Function.comp_apply, rot_apply, point]
    change (a*(L*Real.Angle.cos θ)+b*(L*Real.Angle.sin θ),-b*(L*Real.Angle.cos θ)+a*(L*Real.Angle.sin θ)) = (L*Real.Angle.cos ((show Real.Angle from θ)+(φ : Real.Angle)),L*Real.Angle.sin ((show Real.Angle from θ)+(φ : Real.Angle)))
    rw [Real.Angle.cos_add, Real.Angle.sin_add, Real.Angle.cos_coe, Real.Angle.sin_coe, hc, hs]
    congr 1 <;> ring
  unfold circleLaw
  rw [Measure.map_map (rot a b).continuous.measurable (point_measurable L), hp, ← Measure.map_map (point_measurable L) (by fun_prop), angle_translation]

#print axioms circle_rotation
#print axioms circle_moment
end CircleEndpoint

namespace CircleEndpoint
open MeasureTheory Set Filter Function PlanarTarget TargetExistence
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
theorem cos_le_iff (x y : ℝ) (hx : x ∈ Icc 0 Real.pi) (hy : y ∈ Icc 0 Real.pi) : Real.cos x ≤ Real.cos y ↔ y ≤ x := by
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge h) (Real.strictAntiOn_cos hx hy hn)
  · exact fun h => Real.strictAntiOn_cos.antitoneOn hy hx h

theorem circle_cdf (L u : ℝ) (hL : 0 < L) (hu : u ∈ Icc (0:ℝ) 1) :
    Measure.map Prod.fst (circleLaw L) (Iic (qI L Real.pi u)) = ENNReal.ofReal u := by
  let A := Real.pi*(1-u)
  let B := 2*Real.pi-A
  have hA : A ∈ Icc 0 Real.pi := by constructor <;> dsimp [A] <;> nlinarith [Real.pi_pos,hu.1,hu.2,mul_nonneg Real.pi_pos.le hu.1,mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hu.2)]
  have hB : Real.pi ≤ B ∧ B ≤ 2*Real.pi := by dsimp [B]; constructor <;> linarith [hA.1,hA.2]
  have hq : qI L Real.pi u = L*Real.cos A := by rw [qI_endpoint]; unfold A; rw [show Real.pi*(1-u)=Real.pi-Real.pi*u by ring, Real.cos_pi_sub]; ring
  have hm : Measurable (fun x : ℝ => (x : AAngle)) := (AddCircle.measurePreserving_mk (2*Real.pi) 0).measurable
  have hset : (fun x : ℝ => L*Real.cos x) ⁻¹' Iic (L*Real.cos A) ∩ Ioc 0 (2*Real.pi) = Icc A B ∩ Ioc 0 (2*Real.pi) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨hx,hx0,hx2⟩
      have hc : Real.cos x ≤ Real.cos A := (mul_le_mul_iff_right₀ hL).mp hx
      by_cases hxp : x ≤ Real.pi
      · exact ⟨⟨(cos_le_iff x A ⟨hx0.le,hxp⟩ hA).mp hc,le_trans hxp hB.1⟩,hx0,hx2⟩
      · have hxx : 2*Real.pi-x ∈ Icc 0 Real.pi := by constructor <;> linarith
        have hca : Real.cos (2*Real.pi-x) ≤ Real.cos A := by rw [Real.cos_two_pi_sub]; exact hc
        have hh := (cos_le_iff _ A hxx hA).mp hca
        exact ⟨⟨by linarith [hA.2],by dsimp [B]; linarith⟩,hx0,hx2⟩
    · rintro ⟨⟨hxA,hxB⟩,hx0,hx2⟩
      refine ⟨(mul_le_mul_iff_right₀ hL).mpr ?_,hx0,hx2⟩
      by_cases hxp : x ≤ Real.pi
      · exact (cos_le_iff x A ⟨hx0.le,hxp⟩ hA).mpr hxA
      · have hxx : 2*Real.pi-x ∈ Icc 0 Real.pi := by constructor <;> linarith
        rw [← Real.cos_two_pi_sub x]
        exact (cos_le_iff _ A hxx hA).mpr (by dsimp [B] at hxB; linarith)
  have hmeasure : volume (Icc A B ∩ Ioc 0 (2*Real.pi)) = ENNReal.ofReal (B-A) := by
    have he : (Icc A B ∩ Ioc 0 (2*Real.pi) : Set ℝ) =ᵐ[(volume : Measure ℝ)] Icc A B := by
      filter_upwards [(show ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 from by rw [ae_iff]; simp)] with x hx
      apply propext
      change (x ∈ Icc A B ∩ Ioc 0 (2*Real.pi)) ↔ x ∈ Icc A B
      simp only [mem_inter_iff, mem_Icc, mem_Ioc]
      constructor
      · exact And.left
      · intro h
        exact ⟨h,lt_of_le_of_ne (le_trans hA.1 h.1) (Ne.symm hx),le_trans h.2 hB.2⟩
    rw [measure_congr he, Real.volume_Icc]
  have hf : (Prod.fst ∘ point L) ∘ (fun x : ℝ => (x : AAngle)) = fun x : ℝ => L*Real.cos x := by
    funext x
    change L*Real.Angle.cos (x : Real.Angle)=L*Real.cos x
    rw [Real.Angle.cos_coe]
  have hfm : Measurable (fun x : ℝ => L*Real.cos x) := by fun_prop
  rw [circleLaw, Measure.map_map measurable_fst (point_measurable L), angleLaw, ← angle_pull, Measure.map_smul, Measure.smul_apply, smul_eq_mul, Measure.map_map (measurable_fst.comp (point_measurable L)) hm, hf, Measure.map_apply hfm measurableSet_Iic, Measure.restrict_apply (hfm measurableSet_Iic), hq]
  rw [hset,hmeasure, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp [A,B]
  field_simp [Real.pi_ne_zero]
  ring

#print axioms circle_cdf
end CircleEndpoint

namespace CircleEndpoint
open MeasureTheory Set Filter Function PlanarTarget TargetExistence


theorem endpoint_cont (L : ℝ) : Continuous (qI L Real.pi) := by
  have he : qI L Real.pi = fun u => -L*Real.cos (Real.pi*u) := funext (qI_endpoint L)
  rw [he]
  fun_prop

theorem endpoint_strict (L : ℝ) (hL : 0 < L) : StrictMonoOn (qI L Real.pi) (Icc 0 1) := by
  intro x hx y hy hxy
  rw [qI_endpoint,qI_endpoint]
  have hx' : Real.pi*x ∈ Icc 0 Real.pi := ⟨mul_nonneg Real.pi_pos.le hx.1,by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx.2)]⟩
  have hy' : Real.pi*y ∈ Icc 0 Real.pi := ⟨mul_nonneg Real.pi_pos.le hy.1,by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hy.2)]⟩
  exact mul_lt_mul_of_neg_left (Real.strictAntiOn_cos hx' hy' (mul_lt_mul_of_pos_left hxy Real.pi_pos)) (by linarith)

theorem uniform_profile_cdf {q : ℝ → ℝ} (hc : Continuous q) (hm : StrictMonoOn q (Icc 0 1)) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    Measure.map q Uniform01 (Iic (q u)) = ENNReal.ofReal u := by
  rw [Measure.map_apply hc.measurable measurableSet_Iic,Uniform01,Measure.restrict_apply (hc.measurable measurableSet_Iic)]
  have hsub : Ioo (0:ℝ) u ⊆ q ⁻¹' Iic (q u) ∩ Ioo 0 1 := by
    intro x hx
    have hx1 : x < 1 := lt_of_lt_of_le hx.2 hu.2
    exact ⟨hm.monotoneOn ⟨hx.1.le,hx1.le⟩ hu hx.2.le,⟨hx.1,hx1⟩⟩
  have hsup : q ⁻¹' Iic (q u) ∩ Ioo 0 1 ⊆ Ioc (0:ℝ) u := by
    rintro x ⟨hx,hx1⟩
    refine ⟨hx1.1,?_⟩
    by_contra! h
    exact (not_lt_of_ge hx) (hm hu (Ioo_subset_Icc_self hx1) h)
  apply le_antisymm
  · calc _ ≤ volume (Ioc (0:ℝ) u) := measure_mono hsup
         _ = _ := by rw [Real.volume_Ioc,sub_zero]
  · calc ENNReal.ofReal u = volume (Ioo (0:ℝ) u) := by rw [Real.volume_Ioo,sub_zero]
         _ ≤ _ := measure_mono hsub

theorem circle_endpoint_map (L : ℝ) (hL : 0 < L) : Measure.map Prod.fst (circleLaw L) = Measure.map (qI L Real.pi) Uniform01 := by
  letI := circle_probability L
  letI := uniform01_probability
  let μ := Measure.map Prod.fst (circleLaw L)
  let ν := Measure.map (qI L Real.pi) Uniform01
  have hμ : IsProbabilityMeasure μ := ⟨by dsimp [μ]; rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hν : IsProbabilityMeasure ν := ⟨by dsimp [ν]; rw [Measure.map_apply (endpoint_cont L).measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  letI := hμ
  letI := hν
  have h0 : qI L Real.pi 0 = -L := by rw [qI_endpoint,mul_zero,Real.cos_zero,mul_one]
  have h1 : qI L Real.pi 1 = L := by rw [qI_endpoint,mul_one,Real.cos_pi]; ring
  have hc : ∀ u ∈ Icc (0:ℝ) 1, μ (Iic (qI L Real.pi u)) = ENNReal.ofReal u ∧ ν (Iic (qI L Real.pi u)) = ENNReal.ofReal u := by
    intro u hu
    exact ⟨circle_cdf L u hL hu,uniform_profile_cdf (endpoint_cont L) (endpoint_strict L hL) u hu⟩
  change μ = ν
  apply Measure.ext_of_Iic
  intro x
  by_cases hx : x < -L
  · have hp := hc 0 (by norm_num)
    rw [h0,ENNReal.ofReal_zero] at hp
    have hsub : Iic x ⊆ Iic (-L) := Iic_subset_Iic.mpr hx.le
    have hm := measure_mono (μ := μ) hsub
    have hn := measure_mono (μ := ν) hsub
    rw [hp.1] at hm
    rw [hp.2] at hn
    exact (le_antisymm hm bot_le).trans (le_antisymm hn bot_le).symm
  by_cases hy : L < x
  · have hp := hc 1 (by norm_num)
    rw [h1,ENNReal.ofReal_one] at hp
    have hsub : Iic L ⊆ Iic x := Iic_subset_Iic.mpr hy.le
    have hm := measure_mono (μ := μ) hsub
    have hn := measure_mono (μ := ν) hsub
    rw [hp.1] at hm
    rw [hp.2] at hn
    have hm' : μ (Iic x) ≤ 1 := calc
      _ ≤ μ univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
    have hn' : ν (Iic x) ≤ 1 := calc
      _ ≤ ν univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
    exact (le_antisymm hm' hm).trans (le_antisymm hn' hn).symm
  · have hx' : x ∈ Icc (qI L Real.pi 0) (qI L Real.pi 1) := by rw [h0,h1]; exact ⟨le_of_not_gt hx,le_of_not_gt hy⟩
    obtain ⟨u,hu,hue⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) (endpoint_cont L).continuousOn hx'
    rw [← hue]
    exact (hc u hu).1.trans (hc u hu).2.symm

theorem endpoint_exists_unique (L : ℝ) (hL : 0 < L) :
    ∃! μ : Measure Plane, IsProbabilityMeasure μ ∧ RotationInvariant μ ∧ Measure.map Prod.fst μ = Measure.map (qI L Real.pi) Uniform01 ∧ Integrable sqNorm μ := by
  letI := circle_probability L
  refine ⟨circleLaw L,⟨circle_probability L,circle_rotation L,circle_endpoint_map L hL,circle_moment L⟩,?_⟩
  intro ν hν
  letI := hν.1
  exact rotation_unique ν (circleLaw L) hν.2.1 (circle_rotation L) (hν.2.2.1.trans (circle_endpoint_map L hL).symm)

#print axioms uniform_profile_cdf
#print axioms circle_endpoint_map
#print axioms endpoint_exists_unique
end CircleEndpoint

namespace CircleEndpoint
open MeasureTheory Set PlanarTarget TargetExistence

theorem endpoint_negative_exists_unique (L : ℝ) (hL : 0 < L) :
    ∃! μ : Measure Plane, IsProbabilityMeasure μ ∧ RotationInvariant μ ∧ Measure.map Prod.fst μ = Measure.map (qI L (-Real.pi)) Uniform01 ∧ Integrable sqNorm μ := by
  have he : qI L (-Real.pi) = qI L Real.pi := by
    funext u
    unfold qI
    rw [show -Real.pi*(u-1/2)= -(Real.pi*(u-1/2)) by ring,show -Real.pi/2= -(Real.pi/2) by ring,Real.sin_neg,Real.sin_neg]
    ring
  rw [he]
  exact endpoint_exists_unique L hL
#print axioms endpoint_negative_exists_unique
end CircleEndpoint
