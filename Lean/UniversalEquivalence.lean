import UniversalCore
import UniversalScalar
import TwoPoint
import QuantileSymmetry
import CanonicalSeparation
open MeasureTheory ProbabilityTheory Set Filter Function
open AngularMoments CanonicalQuantile UniversalCore QuantileBridge
open scoped Topology
noncomputable section
namespace UniversalEquivalence
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 1000000

def radial (ν : Measure Plane) : Prop := ∀ φ : Angle, rotLaw φ ν=ν
def q (ν : Measure Plane) : ℝ → ℝ := Q ν 0

theorem radial_Q (ν : Measure Plane) (hν : radial ν) (θ : Angle) (u : ℝ) :
    Q ν θ u = q ν u := by
  have h := Q_rot θ 0 ν u
  rw [hν θ,zero_add] at h
  exact h.symm

theorem q_integrable (ν : Measure Plane) [IsProbabilityMeasure ν] (hν : Integrable sqNorm ν) :
    Integrable (q ν) uniform := by
  letI := uniform_prob
  have hm : Measurable (q ν) := (Q_joint ν).comp (measurable_const.prodMk measurable_id)
  have h := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (Q_second_integrable ν hν 0)
  exact h.integrable (by norm_num)

theorem q_complex_interval (ν : Measure Plane) [IsProbabilityMeasure ν] (hν : Integrable sqNorm ν) :
    IntervalIntegrable (fun u => (q ν u : ℂ)) volume 0 1 := by
  have h := q_integrable ν hν
  rw [uniform,Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo (0:ℝ) 1 =ᵐ[volume] Ioc 0 1)] at h
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ)≤1)).mpr (Complex.ofRealCLM.integrable_comp h)

theorem cross_radial (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable sqNorm μ) (hν : Integrable sqNorm ν) (hr : radial ν) :
    cross μ ν = ∫ u, meanQ μ u*q ν u ∂uniform := by
  letI := angle_probability
  letI := uniform_prob
  unfold cross
  rw [integral_prod_symm _ (cross_integrable μ ν hμ hν)]
  apply integral_congr_ae
  exact ae_of_all _ fun u => by simp_rw [radial_Q ν hr,integral_mul_const,meanQ]

theorem radial_q_symmetric (ν : Measure Plane) [IsProbabilityMeasure ν] (hr : radial ν) :
    q ν =ᵐ[uniform] (fun u => -q ν (1-u)) := by
  letI := projected_prob ν 0
  have H := neg_quantile_reflection (projected ν 0)
  have he : Measure.map (fun x : ℝ => -x) (projected ν 0) = projected ν 0 := by
    have hpr : projected ν (((Real.pi:ℝ):Angle)) = projected ν 0 := by
      calc projected ν (((Real.pi:ℝ):Angle)) = projected (rotLaw (((Real.pi:ℝ):Angle)) ν) 0 := by
             unfold projected rotLaw
             rw [Measure.map_map (proj_meas 0) (rot_meas _)]
             congr 1
             funext p
             change proj (((Real.pi:ℝ):Angle)) p = proj 0 (rot (((Real.pi:ℝ):Angle)) p)
             rw [proj_rot,zero_add]
           _ = projected ν 0 := by rw [hr]
    have hp : (fun x : ℝ => -x) ∘ proj (0:Angle) = proj (((Real.pi:ℝ):Angle)) := by
      funext p
      change -(Real.Angle.cos 0*p.1+Real.Angle.sin 0*p.2) = Real.Angle.cos ((Real.pi:ℝ):Real.Angle)*p.1+Real.Angle.sin ((Real.pi:ℝ):Real.Angle)*p.2
      simp [Real.Angle.cos_coe,Real.Angle.sin_coe]
    calc
      _ = projected ν (((Real.pi:ℝ):Angle)) := by unfold projected; rw [Measure.map_map (by fun_prop : Measurable (fun x:ℝ => -x)) (proj_meas _),hp]
      _ = _ := hpr
  rw [he] at H
  exact H

theorem radial_cross_kernel (ν : Measure Plane) [IsProbabilityMeasure ν] (hν : Integrable sqNorm ν)
    (hr : radial ν) (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    2*cross (TwoPoint.source p) ν = (4/Real.pi)*(∫ u in (1-p)..1,q ν u) := by
  letI := TwoPoint.source_prob p
  have hq := q_integrable ν hν
  let f : ℝ → ℝ := fun u => (q ν u-q ν (1-u))/2
  have hf : f =ᵐ[uniform] q ν := by
    filter_upwards [radial_q_symmetric ν hr] with u hu
    change q ν u = -q ν (1-u) at hu
    dsimp [f]
    linarith
  have hfi : Integrable f uniform := hq.congr hf.symm
  have hs : ∀ u ∈ Icc (0:ℝ) 1, f (1-u)=-f u := by
    intro u _
    unfold f
    rw [show 1-(1-u)=u by ring]
    ring
  have hk := TwoPoint.cross_kernel p hp f hfi hs
  rw [cross_radial _ _ (TwoPoint.source_moment p) hν hr]
  have hmul : (fun u => meanQ (TwoPoint.source p) u*f u) =ᵐ[uniform] fun u => meanQ (TwoPoint.source p) u*q ν u := by
    filter_upwards [hf] with u hu
    rw [hu]
  have hsub : Ioo (1-p) 1 ⊆ Ioo (0:ℝ) 1 := fun x hx => ⟨by linarith [hx.1,hp.2],hx.2⟩
  have he : (∫ u in (1-p)..1, f u) = ∫ u in (1-p)..1, q ν u := by
    rw [intervalIntegral.integral_of_le (by linarith [hp.1] : 1-p≤1),intervalIntegral.integral_of_le (by linarith [hp.1] : 1-p≤1)]
    rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    exact ae_mono (Measure.restrict_mono hsub le_rfl) hf
  rw [he] at hk
  change 2*(∫ u, meanQ (TwoPoint.source p) u*f u ∂uniform)=_ at hk
  rwa [integral_congr_ae hmul] at hk

theorem two_point_eval (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (z : ℂ) (hz : z≠0) :
    Evaluation (TwoPoint.source p) z = TargetKernel.K z p :=
  TwoPoint.evaluation_kernel p hp z hz

theorem necessity_given_radial (ν : Measure Plane) [IsProbabilityMeasure ν] (hν : Integrable sqNorm ν)
    (hr : radial ν) (z b : ℂ) (hz : z≠0) (hb : b≠0)
    (H : ∀ μ : Measure Plane, ∀ [IsProbabilityMeasure μ], Integrable sqNorm μ →
        (↑((moment μ+moment ν)/2-cost μ ν) : ℂ)=b*Evaluation μ z) :
    UniversalScalar.admissible z ∧ ∃ L : ℝ, 0<L ∧ b=multiplier z L ∧
       ∀ u ∈ Ioo (0:ℝ) 1, (q ν u : ℂ)=normalizedProfile z L u := by
  apply UniversalScalar.kernel_classification (q ν) z b hz hb (quantile_monotone _) (q_complex_interval ν hν)
  intro u hu
  let p := 1-u
  have hp : p ∈ Ioo (0:ℝ) 1 := ⟨by dsimp [p]; linarith [hu.2],by dsimp [p]; linarith [hu.1]⟩
  letI := TwoPoint.source_prob p
  have h := H (TwoPoint.source p) (TwoPoint.source_moment p)
  rw [cross_deficit _ _ (TwoPoint.source_moment p) hν,radial_cross_kernel ν hν hr p hp,two_point_eval p hp z hz] at h
  have hk : TargetKernel.K z p = TargetKernel.K z u := by unfold p TargetKernel.K; push_cast; rw [show (1:ℂ)-(1-(u:ℂ))=(u:ℂ) by ring];ring
  have hupper : 1-p=u := by dsimp [p]; ring
  rw [hupper,hk,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,← intervalIntegral.integral_ofReal] at h
  exact h.symm

theorem admissible_nonzero (z : ℂ) (h : UniversalScalar.admissible z) : z ≠ 0 ∧ Complex.sinh (z/2)≠0 := by
  rcases h with ⟨hz,hn⟩|⟨hz,hn,hp⟩
  · have he : z=(z.re:ℂ) := by apply Complex.ext <;> simp [hz]
    have hsin : Complex.sinh (z/2)=(Real.sinh (z.re/2):ℂ) := by
      calc Complex.sinh (z/2)=Complex.sinh ((z.re:ℂ)/2) := by rw [← he]
           _ = _ := by rw [Complex.ofReal_sinh,Complex.ofReal_div,Complex.ofReal_ofNat]
    constructor
    · intro h; exact hn (by rw [h]; simp)
    · rw [hsin]
      apply Complex.ofReal_ne_zero.mpr
      exact Real.sinh_ne_zero.mpr (div_ne_zero hn (by norm_num))
  · have he : z=(z.im:ℂ)*Complex.I := by apply Complex.ext <;> simp [hz]
    have hsin : Complex.sinh (z/2)=(Real.sin (z.im/2):ℂ)*Complex.I := by
      calc Complex.sinh (z/2)=Complex.sinh ((z.im:ℂ)*Complex.I/2) := by rw [← he]
           _ = _ := by rw [show (z.im:ℂ)*Complex.I/2=(↑(z.im/2):ℂ)*Complex.I by push_cast; ring,Complex.sinh_mul_I,← Complex.ofReal_sin]
    have hne := abs_pos.mp hn
    constructor
    · intro h; exact hne (by rw [h]; simp)
    · rw [hsin]
      apply mul_ne_zero _ Complex.I_ne_zero
      apply Complex.ofReal_ne_zero.mpr
      rcases lt_or_gt_of_ne hne with h|h
      · have hpos : 0 < Real.sin (-z.im/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by rw [abs_of_neg h] at hp; linarith [Real.pi_pos])
        rw [show z.im/2 = -(-z.im/2) by ring,Real.sin_neg]
        exact neg_ne_zero.mpr hpos.ne'
      · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < z.im/2) (by rw [abs_of_pos h] at hp; linarith [Real.pi_pos])).ne'

theorem sufficiency (ν : Measure Plane) [IsProbabilityMeasure ν] (hν : Integrable sqNorm ν)
    (hr : radial ν) (z b : ℂ) (ha : UniversalScalar.admissible z)
    (L : ℝ) (hB : b=multiplier z L) (hQ : ∀ u ∈ Ioo (0:ℝ) 1, (q ν u:ℂ)=normalizedProfile z L u) :
    ∀ μ : Measure Plane, ∀ [IsProbabilityMeasure μ], Integrable sqNorm μ →
      (↑((moment μ+moment ν)/2-cost μ ν) : ℂ)=b*Evaluation μ z := by
  intro μ _ hμ
  obtain ⟨hz,hs⟩ := admissible_nonzero z ha
  rw [hB,Evaluation,scalar_sufficiency _ z L hz hs,cross_deficit μ ν hμ hν,cross_radial μ ν hμ hν hr,Complex.ofReal_mul]
  norm_num
  congr 1
  unfold uniform
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),← intervalIntegral.integral_ofReal]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0:ℝ) 1) measurableSet_Ioo] with u hu
  rw [Complex.ofReal_mul,hQ u hu]

theorem universal_equivalence (ν : Measure Plane) [IsProbabilityMeasure ν] (hν : Integrable sqNorm ν)
    (hne : ν ≠ Measure.dirac (0,0)) (z b : ℂ) :
    (∀ μ : Measure Plane, ∀ [IsProbabilityMeasure μ], Integrable sqNorm μ →
      (↑((moment μ+moment ν)/2-cost μ ν) : ℂ)=b*Evaluation μ z) ↔
    (radial ν ∧ UniversalScalar.admissible z ∧ ∃ L : ℝ, 0<L ∧ b=multiplier z L ∧
      ∀ u ∈ Ioo (0:ℝ) 1, (q ν u:ℂ)=normalizedProfile z L u) := by
  constructor
  · intro H
    obtain ⟨hz,hb⟩ := universal_nonzero ν hν hne z b H
    have hr : radial ν := by
      intro φ
      letI := rot_prob φ ν
      exact CanonicalSeparation.slicedCost_zero_determines (rotLaw φ ν) ν (rot_integrable φ ν hν) hν (universal_rotation ν hν z b H φ)
    exact ⟨hr,necessity_given_radial ν hν hr z b hz hb H⟩
  · rintro ⟨hr,had,L,hL,hb,hq⟩
    exact sufficiency ν hν hr z b had L hb hq

#print axioms universal_equivalence
#print axioms radial_cross_kernel
#print axioms necessity_given_radial
#print axioms admissible_nonzero
#print axioms sufficiency
end UniversalEquivalence
