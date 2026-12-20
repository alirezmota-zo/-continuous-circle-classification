import UniversalExistence
open MeasureTheory Set Filter
open AngularMoments CanonicalQuantile UniversalEquivalence UniversalExistence
noncomputable section
namespace LimitDisk
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def profile (L u : ℝ) := L*(2*u-1)
def law (L : ℝ) := PlanarTarget.diskLaw ((2*L)^2) 0 L

theorem profile_continuous (L : ℝ) : Continuous (profile L) := by unfold profile; fun_prop

theorem profile_strict (L : ℝ) (hL : 0 < L) : StrictMono (profile L) := by
  intro a b hab; unfold profile
  apply mul_lt_mul_of_pos_left _ hL
  linarith

theorem profile_deriv (L u : ℝ) : HasDerivAt (profile L) (2*L) u := by
  unfold profile
  convert (((hasDerivAt_id u).const_mul 2).sub_const 1).const_mul L using 1; ring

theorem line_map (L : ℝ) (hL : 0<L) : Measure.map (profile L) PlanarTarget.Uniform01 =
    PlanarTarget.lineLaw ((2*L)^2) 0 L := by
  apply PlanarTarget.profile_map_density (profile_continuous L) ((profile_strict L hL).strictMonoOn _)
  · unfold profile; ring
  · unfold profile; ring
  · intro x hx; exact profile_deriv L x
  · intro x hx; positivity
  · intro x hx; ring

theorem fst_map (L : ℝ) (hL : 0<L) :
    Measure.map Prod.fst (law L) = Measure.map (profile L) PlanarTarget.Uniform01 := by
  unfold law
  rw [line_map L hL]
  exact PlanarTarget.disk_fst_map _ _ _ (by positivity) (by simpa using (sq_pos_of_pos (show 0 < 2*L by positivity))) hL

theorem probability (L : ℝ) (hL : 0 < L) : IsProbabilityMeasure (law L) := by
  letI := PlanarTarget.uniform01_probability
  have H := congrArg (fun m : Measure ℝ => m univ) (fst_map L hL)
  change (Measure.map Prod.fst (law L)) univ = (Measure.map (profile L) PlanarTarget.Uniform01) univ at H
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, Measure.map_apply (profile_continuous L).measurable MeasurableSet.univ,preimage_univ,preimage_univ] at H
  exact ⟨H.trans measure_univ⟩

theorem radial_law (L : ℝ) : radial (law L) :=
  (radial_iff _).mpr (PlanarTarget.disk_rotation_invariant _ _ _)

theorem moment_integrable (L : ℝ) (hL : 0<L) : Integrable sqNorm (law L) := by
  letI : IsProbabilityMeasure (PlanarTarget.diskLaw ((2*L)^2) 0 L) := probability L hL
  exact PlanarTarget.disk_second_moment _ _ _

theorem marginal_quantile (L : ℝ) (hL : 0 < L) : q (law L) =ᵐ[uniform] profile L := by
  letI := probability L hL
  have hq := Q_push (law L) 0
  rw [projected_zero,fst_map L hL] at hq
  exact CanonicalQuantile.monotone_profiles_ae (q (law L)) (profile L)
    ((Q_joint _).comp (measurable_const.prodMk measurable_id)) (profile_continuous L).measurable
    (quantile_monotone _) ((profile_strict L hL).monotone.monotoneOn _) hq

theorem projected_quantile (L : ℝ) (hL : 0<L) (θ : Angle) :
    Q (law L) θ =ᵐ[uniform] profile L := by
  have he : Q (law L) θ =ᵐ[uniform] q (law L) := ae_of_all _ (radial_Q _ (radial_law L) θ)
  exact he.trans (marginal_quantile L hL)

theorem density (L : ℝ) (hL : 0<L) (p : Plane) :
    PlanarTarget.diskDensity ((2*L)^2) 0 L p =
    if sqNorm p < L^2 then ENNReal.ofReal (1/(2*Real.pi*L*Real.sqrt (L^2-sqNorm p))) else 0 := by
  unfold PlanarTarget.diskDensity
  change (if sqNorm p < L^2 then _ else _) = _
  by_cases hp : sqNorm p < L^2
  · rw [if_pos hp,if_pos hp]
    simp only [zero_mul,add_zero,Real.sqrt_sq_eq_abs,abs_of_pos (show 0<2*L by positivity)]
    congr 1
    change (2*L)/(Real.pi*(2*L)^2*Real.sqrt (L^2-sqNorm p)) = _
    field_simp [ne_of_gt hL,Real.pi_ne_zero,ne_of_gt (Real.sqrt_pos.2 (sub_pos.2 hp))]
  · rw [if_neg hp,if_neg hp]

#print axioms density
#print axioms projected_quantile
#print axioms probability
end LimitDisk
