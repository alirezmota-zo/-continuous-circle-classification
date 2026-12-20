import BoundaryFrontier
import HullSeriesFirst
import UniversalTargets
import SmoothPaper
import PaperResults

open MeasureTheory Set Filter
open AngularMoments CanonicalQuantile UniversalCore UniversalEquivalence QuantileBridge HullGeometry ConvexSweep FullClassification
open scoped BigOperators

noncomputable section
namespace BoundarySeries

set_option maxHeartbeats 1000000

/-- Ordinary semiperimeter described using the Euclidean length of a
segment, or half the sum of the Euclidean lengths of the supporting
convex polygon's consecutive edges. This definition contains no angular
integrals and assumes no relation to the intrinsic-volume formula. -/
def IsOrdinarySemiperimeter (m : ℕ) (x : Fin (m+1) → Plane) (s : ℝ) : Prop :=
  (∃ p ∈ range x, ∃ q ∈ range x,
    convexHull ℝ (range x) = segment ℝ p q ∧ s = euclidLen (p-q)) ∨
  (∃ N : ℕ, ∃ v : ℕ → Plane, 3 ≤ N ∧ StrictConvexCycle N v ∧
    range v ⊆ range x ∧ convexHull ℝ (range x)=convexHull ℝ (range v) ∧
    frontier (convexHull ℝ (range x)) = ⋃ i : Fin N, segment ℝ (v i.val) (v (i.val+1)) ∧
    s = (∑ i ∈ Finset.range N, euclidLen (v (i+1)-v i))/2)

/-- The ordinary and intrinsic semiperimeter coincide for every finite
nonempty sample, with no generic-position or noncollinearity assumption. -/
theorem ordinary_iff_intrinsic (m : ℕ) (x : Fin (m+1) → Plane) (s : ℝ) :
    IsOrdinarySemiperimeter m x s ↔ s = intrinsicSemiperimeter m x := by
  constructor
  · intro h
    rcases h with ⟨p,hp,q,hq,hh,hs⟩|⟨N,v,hN,hv,hsub,hh,hfront,hs⟩
    · exact hs.trans (CollinearHull.semiperimeter_segment_of_hull m x p q hh).symm
    · have he : N=(N-1)+1 := by omega
      have hv' : StrictConvexCycle ((N-1)+1) v := he ▸ hv
      have h := StrictCauchy.exact_semiperimeter_of_strict_convex_cycle m (N-1) x v hv' hh
      rw [← he] at h
      exact hs.trans h
  · intro hs
    subst s
    exact BoundaryFrontier.ordinary_semiperimeter_frontier m x

theorem ordinary_exists_unique (m : ℕ) (x : Fin (m+1) → Plane) :
    ∃! s : ℝ, IsOrdinarySemiperimeter m x s := by
  refine ⟨intrinsicSemiperimeter m x,(ordinary_iff_intrinsic m x _).mpr rfl,?_⟩
  intro s hs
  exact (ordinary_iff_intrinsic m x s).mp hs

/-- Canonical value of the Euclidean boundary length divided by two,
defined by choosing its uniquely existing ordinary edge-length value. -/
def semiperimeter (m : ℕ) (x : Fin (m+1) → Plane) : ℝ :=
  Classical.choose (ExistsUnique.exists (ordinary_exists_unique m x))

theorem semiperimeter_spec (m : ℕ) (x : Fin (m+1) → Plane) :
    IsOrdinarySemiperimeter m x (semiperimeter m x) :=
  Classical.choose_spec (ExistsUnique.exists (ordinary_exists_unique m x))

theorem semiperimeter_eq (m : ℕ) (x : Fin (m+1) → Plane) :
    semiperimeter m x = intrinsicSemiperimeter m x :=
  (ordinary_iff_intrinsic m x _).mp (semiperimeter_spec m x)

theorem semiperimeter_measurable (m : ℕ) : Measurable (semiperimeter m) := by
  have h : semiperimeter m = intrinsicSemiperimeter m := funext (semiperimeter_eq m)
  rw [h]
  exact intrinsicSemiperimeter_meas m

/-- Expected ordinary semiperimeter of m+1 independent samples. -/
def expected (μ : Measure Plane) (m : ℕ) : ℝ :=
  ∫ x, semiperimeter m x ∂HullSeries.samples μ m

/-- The exponential generating series of actual Euclidean boundary
semiperimeters of independent convex hulls. -/
def F (μ : Measure Plane) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (expected μ (n+1):ℂ)*z^(n+2)/((n+2).factorial:ℂ)

theorem expected_eq (μ : Measure Plane) (m : ℕ) :
    expected μ m = HullSeries.expected μ m := by
  unfold expected HullSeries.expected
  simp_rw [semiperimeter_eq]

theorem F_eq (μ : Measure Plane) (z : ℂ) : F μ z = HullSeries.F μ z := by
  unfold F HullSeries.F
  simp_rw [expected_eq]

theorem F_eq_evaluation (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hμ : Integrable euclidLen μ) (z : ℂ) :
    F μ z = UniversalCore.Evaluation μ z := by
  rw [F_eq]
  exact HullSeriesFirst.F_eq μ hμ z

theorem hull_hasSum (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hμ : Integrable euclidLen μ) (z : ℂ) :
    HasSum (fun n : ℕ => (expected μ (n+1):ℂ)*z^(n+2)/((n+2).factorial:ℂ)) (UniversalCore.Evaluation μ z) := by
  simp_rw [expected_eq]
  exact HullSeriesFirst.hull_hasSum μ hμ z

theorem theorem_5_1 (ν : Measure Plane) [IsProbabilityMeasure ν] (hν : Integrable sqNorm ν)
    (hne : ν ≠ Measure.dirac (0,0)) (z b : ℂ) :
    (∀ μ : Measure Plane, ∀ [IsProbabilityMeasure μ], Integrable sqNorm μ →
      (↑((moment μ+moment ν)/2-slicedW2sq μ ν):ℂ)=b*F μ z) ↔
    (radial ν ∧ UniversalScalar.admissible z ∧ ∃ L : ℝ, 0<L ∧ b=multiplier z L ∧
      ∀ u ∈ Ioo (0:ℝ) 1, (q ν u:ℂ)=normalizedProfile z L u) := by
  simp_rw [F_eq]
  exact FullClassification.theorem_5_1 ν hν hne z b

theorem universal_target_exists_unique (z : ℂ) (L : ℝ) (hL : 0<L) (hz : UniversalScalar.admissible z) :
    ∃! ν : Measure Plane, ∃ _ : IsProbabilityMeasure ν, Integrable sqNorm ν ∧ ν ≠ Measure.dirac (0,0) ∧
      ∀ μ : Measure Plane, ∀ [IsProbabilityMeasure μ], Integrable sqNorm μ →
        (↑((moment μ+moment ν)/2-slicedW2sq μ ν):ℂ)=multiplier z L*F μ z := by
  simp_rw [F_eq]
  exact UniversalTargets.universal_target_exists_unique z L hL hz

theorem circle_identity_actual :
    HasSum (fun n : ℕ => 2*Complex.I*((expected PaperResults.σ (n+1):ℂ)*((Real.pi:ℂ)*Complex.I)^(n+2)/((n+2).factorial:ℂ))) ((Real.pi:ℂ)^2) := by
  simp_rw [expected_eq]
  exact PaperResults.circle_identity_actual

theorem circle_transform (z : ℂ) : F PaperResults.σ z = CircleEGF.circleF z := by
  rw [F_eq]
  exact PaperResults.circle_transform z

theorem circle_entire (z : ℂ) : (z^2+(Real.pi:ℂ)^2)*F PaperResults.σ z =
    (Real.pi:ℂ)*z^2*(Complex.exp z+1) := by
  rw [circle_transform]
  exact CircleEGF.entire_circle z

theorem exact_deficit (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : Integrable sqNorm μ) :
    (slicedW2sq μ PaperResults.σ:ℂ)+(2*Complex.I/(Real.pi:ℂ)^2)*F μ ((Real.pi:ℂ)*Complex.I)
      = ((moment μ+1)/2:ℝ) := by
  rw [F_eq]
  exact PaperResults.exact_deficit μ hμ

theorem smooth_paper_iff (z b : ℂ) :
    (∀ μ : Measure Plane, ∀ [IsProbabilityMeasure μ], SmoothReduction.SmoothTest μ →
      b*F μ z=(↑((moment μ+1)/2-slicedW2sq μ (CircleEndpoint.circleLaw 1)):ℂ)) ↔
    (z=(Real.pi:ℂ)*Complex.I ∧ b=2*Complex.I/(Real.pi:ℂ)^2) ∨
      (z=-((Real.pi:ℂ)*Complex.I) ∧ b=-(2*Complex.I/(Real.pi:ℂ)^2)) := by
  simp_rw [F_eq]
  exact SmoothPaper.smooth_paper_iff z b

theorem all_source_paper_iff (z b : ℂ) :
    (∀ μ : Measure Plane, ∀ [IsProbabilityMeasure μ], Integrable sqNorm μ →
      b*F μ z=(↑((moment μ+1)/2-slicedW2sq μ (CircleEndpoint.circleLaw 1)):ℂ)) ↔
    (z=(Real.pi:ℂ)*Complex.I ∧ b=2*Complex.I/(Real.pi:ℂ)^2) ∨
      (z=-((Real.pi:ℂ)*Complex.I) ∧ b=-(2*Complex.I/(Real.pi:ℂ)^2)) := by
  simp_rw [F_eq]
  exact SmoothPaper.all_source_paper_iff z b

#print axioms ordinary_iff_intrinsic
#print axioms ordinary_exists_unique
#print axioms semiperimeter_eq
#print axioms F_eq
#print axioms hull_hasSum
#print axioms theorem_5_1
#print axioms universal_target_exists_unique
#print axioms circle_identity_actual
#print axioms circle_entire
#print axioms exact_deficit
#print axioms smooth_paper_iff
#print axioms all_source_paper_iff
end BoundarySeries
