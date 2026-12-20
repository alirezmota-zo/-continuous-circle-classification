import AngularMoments
import QuantileBridge
noncomputable section
namespace UniversalCore
open MeasureTheory ProbabilityTheory Set Filter Function
open AngularMoments CanonicalQuantile
open scoped Topology
set_option maxHeartbeats 1000000

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def moment (μ : Measure Plane) := ∫ p, sqNorm p ∂μ
def cost (μ ν : Measure Plane) := ∫ θ, ∫ u, (Q μ θ u-Q ν θ u)^2 ∂uniform ∂angleLaw
def cross (μ ν : Measure Plane) := ∫ p : Angle × ℝ, Q μ p.1 p.2 * Q ν p.1 p.2 ∂(angleLaw.prod uniform)
def meanQ (μ : Measure Plane) (u : ℝ) : ℝ := ∫ θ, Q μ θ u ∂angleLaw

theorem Q_L2 (μ : Measure Plane) [IsProbabilityMeasure μ] (h : Integrable sqNorm μ) :
    MemLp (fun p : Angle × ℝ => Q μ p.1 p.2) 2 (angleLaw.prod uniform) :=
  (memLp_two_iff_integrable_sq (Q_joint μ).aestronglyMeasurable).mpr (Q_joint_second_integrable μ h)

theorem cost_integrable (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable sqNorm μ) (hν : Integrable sqNorm ν) :
    Integrable (fun p : Angle × ℝ => (Q μ p.1 p.2-Q ν p.1 p.2)^2) (angleLaw.prod uniform) :=
  (memLp_two_iff_integrable_sq ((Q_joint μ).sub (Q_joint ν)).aestronglyMeasurable).mp ((Q_L2 μ hμ).sub (Q_L2 ν hν))

theorem cross_integrable (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable sqNorm μ) (hν : Integrable sqNorm ν) :
    Integrable (fun p : Angle × ℝ => Q μ p.1 p.2*Q ν p.1 p.2) (angleLaw.prod uniform) :=
  (Q_L2 μ hμ).integrable_mul (Q_L2 ν hν)

theorem cross_deficit (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable sqNorm μ) (hν : Integrable sqNorm ν) :
    (moment μ+moment ν)/2-cost μ ν=2*cross μ ν := by
  letI := angle_probability
  letI := uniform_prob
  unfold cost cross moment
  rw [← integral_prod _ (cost_integrable μ ν hμ hν)]
  have he : (fun p : Angle × ℝ => (Q μ p.1 p.2-Q ν p.1 p.2)^2) =
      fun p => Q μ p.1 p.2^2+Q ν p.1 p.2^2-2*(Q μ p.1 p.2*Q ν p.1 p.2) := by funext p; ring
  have hsum := integral_sub ((Q_joint_second_integrable μ hμ).add (Q_joint_second_integrable ν hν)) ((cross_integrable μ ν hμ hν).const_mul 2)
  have hadd := integral_add (Q_joint_second_integrable μ hμ) (Q_joint_second_integrable ν hν)
  simp only [Pi.add_apply,Pi.sub_apply] at hsum hadd
  rw [he,hsum,hadd,integral_const_mul,
      integral_prod _ (Q_joint_second_integrable μ hμ),integral_prod _ (Q_joint_second_integrable ν hν),
      integrated_second_moment μ hμ,integrated_second_moment ν hν]
  ring

theorem moment_positive (ν : Measure Plane) [IsProbabilityMeasure ν] (hν : Integrable sqNorm ν)
    (hne : ν ≠ Measure.dirac (0,0)) : 0 < moment ν := by
  have hn : 0 ≤ moment ν := integral_nonneg fun p => by unfold sqNorm; positivity
  by_contra! h
  have he : moment ν = 0 := le_antisymm h hn
  have ha := (integral_eq_zero_iff_of_nonneg (fun p : Plane => by unfold sqNorm; positivity) hν).mp he
  have hz : ∀ᵐ p ∂ν, p = (0,0) := by
    filter_upwards [ha] with p hp
    change p.1^2+p.2^2=0 at hp
    apply Prod.ext <;> dsimp <;> nlinarith [sq_nonneg p.1,sq_nonneg p.2]
  have hm : (fun p : Plane => p) =ᵐ[ν] fun _ => (0,0) := hz
  apply hne
  have heq : Measure.map (fun p : Plane => p) ν = Measure.map (fun _ : Plane => ((0,0) : Plane)) ν := Measure.map_congr hm
  change Measure.map id ν = _ at heq
  rw [Measure.map_id] at heq
  rw [Measure.map_const,measure_univ,one_smul] at heq
  exact heq

theorem cross_self (ν : Measure Plane) [IsProbabilityMeasure ν] (hν : Integrable sqNorm ν) :
    2*cross ν ν=moment ν := by
  have h := cross_deficit ν ν hν hν
  have hz : cost ν ν=0 := by simp [cost]
  rw [hz] at h
  linarith

def rot (φ : Angle) (p : Plane) : Plane :=
    (Real.Angle.cos φ*p.1+Real.Angle.sin φ*p.2,-Real.Angle.sin φ*p.1+Real.Angle.cos φ*p.2)
def rotLaw (φ : Angle) (μ : Measure Plane) : Measure Plane := Measure.map (rot φ) μ

theorem rot_meas (φ : Angle) : Measurable (rot φ) := by unfold rot; fun_prop
theorem rot_prob (φ : Angle) (μ : Measure Plane) [IsProbabilityMeasure μ] : IsProbabilityMeasure (rotLaw φ μ) := by
  constructor
  rw [rotLaw,Measure.map_apply (rot_meas φ) MeasurableSet.univ,preimage_univ,measure_univ]

theorem rot_sq (φ : Angle) (p : Plane) : sqNorm (rot φ p)=sqNorm p := by
  unfold rot sqNorm
  dsimp
  linear_combination (p.1^2+p.2^2)*trig_norm φ

theorem rot_integrable (φ : Angle) (μ : Measure Plane) (h : Integrable sqNorm μ) : Integrable sqNorm (rotLaw φ μ) := by
  have hm : Measurable sqNorm := by unfold sqNorm; fun_prop
  apply (integrable_map_measure hm.aestronglyMeasurable (rot_meas φ).aemeasurable).mpr
  simpa only [Function.comp_def,rot_sq] using h

theorem moment_rot (φ : Angle) (μ : Measure Plane) : moment (rotLaw φ μ)=moment μ := by
  have hm : Measurable sqNorm := by unfold sqNorm; fun_prop
  rw [moment,rotLaw,integral_map (rot_meas φ).aemeasurable hm.aestronglyMeasurable,moment]
  simp_rw [rot_sq]

theorem proj_rot (φ θ : Angle) (p : Plane) : proj θ (rot φ p)=proj (θ+φ) p := by
  unfold proj rot
  change _ = Real.Angle.cos ((show Real.Angle from θ)+(show Real.Angle from φ))*p.1+Real.Angle.sin ((show Real.Angle from θ)+(show Real.Angle from φ))*p.2
  rw [Real.Angle.cos_add,Real.Angle.sin_add]
  ring

theorem Q_rot (φ θ : Angle) (μ : Measure Plane) (u : ℝ) : Q (rotLaw φ μ) θ u=Q μ (θ+φ) u := by
  unfold Q projected rotLaw
  rw [Measure.map_map (proj_meas θ) (rot_meas φ)]
  congr 2
  funext p
  exact proj_rot φ θ p

theorem meanQ_rot (φ : Angle) (μ : Measure Plane) [IsProbabilityMeasure μ] (u : ℝ) :
    meanQ (rotLaw φ μ) u=meanQ μ u := by
  letI := angle_probability
  unfold meanQ
  simp_rw [Q_rot]
  have hm : Measurable (fun θ => Q μ θ u) := (Q_joint μ).comp measurable_prodMk_right
  rw [← integral_map (by fun_prop : Measurable (fun θ : Angle => θ+φ)).aemeasurable hm.aestronglyMeasurable,angle_translation]

def Evaluation (μ : Measure Plane) (z : ℂ) : ℂ := QuantileBridge.profileEvaluation (fun u => (meanQ μ u : ℂ)) z

theorem eval_rot (φ : Angle) (μ : Measure Plane) [IsProbabilityMeasure μ] (z : ℂ) :
    Evaluation (rotLaw φ μ) z=Evaluation μ z := by unfold Evaluation; simp_rw [meanQ_rot]

theorem eval_zero (μ : Measure Plane) : Evaluation μ 0=0 := by simp [Evaluation,QuantileBridge.profileEvaluation]

theorem universal_rotation (ν : Measure Plane) [IsProbabilityMeasure ν] (hν : Integrable sqNorm ν)
    (z b : ℂ) (H : ∀ μ : Measure Plane, ∀ [IsProbabilityMeasure μ], Integrable sqNorm μ →
        (↑((moment μ+moment ν)/2-cost μ ν) : ℂ)=b*Evaluation μ z) :
    ∀ φ : Angle, cost (rotLaw φ ν) ν=0 := by
  intro φ
  letI := rot_prob φ ν
  have h1 := H ν hν
  have h2 := H (rotLaw φ ν) (rot_integrable φ ν hν)
  rw [moment_rot,eval_rot] at h2
  have h := Complex.ofReal_inj.mp (h2.trans h1.symm)
  have hz : cost ν ν=0 := by simp [cost]
  rw [hz] at h
  linarith

theorem universal_nonzero (ν : Measure Plane) [IsProbabilityMeasure ν] (hν : Integrable sqNorm ν)
    (hne : ν ≠ Measure.dirac (0,0)) (z b : ℂ)
    (H : ∀ μ : Measure Plane, ∀ [IsProbabilityMeasure μ], Integrable sqNorm μ →
        (↑((moment μ+moment ν)/2-cost μ ν) : ℂ)=b*Evaluation μ z) : z ≠ 0 ∧ b ≠ 0 := by
  have h := H ν hν
  have hp := moment_positive ν hν hne
  have hh : (↑((moment ν+moment ν)/2-cost ν ν) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have hz : cost ν ν=0 := by simp [cost]
    rw [hz]
    linarith
  constructor
  · intro hz
    rw [hz,eval_zero,mul_zero] at h
    exact hh h
  · intro hb
    rw [hb,zero_mul] at h
    exact hh h

#print axioms cross_deficit
#print axioms moment_positive
#print axioms cross_self
#print axioms cost_integrable
#print axioms Q_rot
#print axioms meanQ_rot
#print axioms universal_rotation
#print axioms universal_nonzero
end UniversalCore
