import HullGeometry
import ConvexSweep

open MeasureTheory Set Filter Function
open scoped BigOperators
noncomputable section
namespace StrictCauchy
open AngularMoments HullGeometry OrderStatistics ConvexSweep
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem periodic_vertex_range (k : ℕ) (v : ℕ → Plane)
    (hper : ∀ i, v (i+(k+1))=v i) :
    range v = range (fun i : Fin (k+1) => v i.val) := by
  apply Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    refine ⟨⟨i%(k+1),Nat.mod_lt _ (by omega)⟩,?_⟩
    exact periodic_nat_mod v (k+1) (by omega) hper i
  · rintro _ ⟨i,rfl⟩
    exact ⟨i.val,rfl⟩

theorem strict_projection_range (k : ℕ) (v : ℕ → Plane)
    (h : StrictConvexCycle (k+1) v) (θ : Angle) :
    range (fun i => proj θ (v i)) = range (fun i : Fin (k+1) => proj θ (v i.val)) := by
  apply Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    refine ⟨⟨i%(k+1),Nat.mod_lt _ (by omega)⟩,?_⟩
    change proj θ (v (i%(k+1))) = proj θ (v i)
    rw [periodic_nat_mod v (k+1) (by omega) h.2.1 i]
  · rintro _ ⟨i,rfl⟩
    exact ⟨i.val,rfl⟩

theorem strict_projection_sSup (k : ℕ) (v : ℕ → Plane) (h : StrictConvexCycle (k+1) v) (θ : Angle) :
    sSup (range (fun i => proj θ (v i))) = maximum k (fun i => proj θ (v i.val)) := by
  rw [strict_projection_range k v h θ]
  apply IsGreatest.csSup_eq
  constructor
  · exact maximum_attained k _
  · rintro _ ⟨i,rfl⟩
    exact (max_le k (fun j => proj θ (v j.val)) _).mp le_rfl i

theorem strict_projection_sInf (k : ℕ) (v : ℕ → Plane) (h : StrictConvexCycle (k+1) v) (θ : Angle) :
    sInf (range (fun i => proj θ (v i))) = minimum k (fun i => proj θ (v i.val)) := by
  rw [strict_projection_range k v h θ]
  apply IsLeast.csInf_eq
  constructor
  · exact minimum_attained k _
  · rintro _ ⟨i,rfl⟩
    exact (le_min k (fun j => proj θ (v j.val)) _).mp le_rfl i

theorem projectedWidth_of_same_hull (m k : ℕ) (x : Fin (m+1) → Plane) (y : Fin (k+1) → Plane)
    (hHull : convexHull ℝ (range x) = convexHull ℝ (range y)) (θ : Angle) :
    projectedWidth m x θ = projectedWidth k y θ := by
  have hI := congrArg (fun s : Set Plane => proj θ '' s) hHull
  change proj θ '' convexHull ℝ (range x) = proj θ '' convexHull ℝ (range y) at hI
  rw [projected_convex_hull,projected_convex_hull] at hI
  have hm := min_le_max m (fun i => proj θ (x i))
  have hk := min_le_max k (fun i => proj θ (y i))
  have hmin : minimum m (fun i => proj θ (x i)) = minimum k (fun i => proj θ (y i)) := by
    apply le_antisymm
    · have hy : minimum k (fun i => proj θ (y i)) ∈ Icc (minimum k (fun i => proj θ (y i))) (maximum k (fun i => proj θ (y i))) := ⟨le_rfl,hk⟩
      rw [← hI] at hy
      exact hy.1
    · have hx : minimum m (fun i => proj θ (x i)) ∈ Icc (minimum m (fun i => proj θ (x i))) (maximum m (fun i => proj θ (x i))) := ⟨le_rfl,hm⟩
      rw [hI] at hx
      exact hx.1
  have hmax : maximum m (fun i => proj θ (x i)) = maximum k (fun i => proj θ (y i)) := by
    apply le_antisymm
    · have hx : maximum m (fun i => proj θ (x i)) ∈ Icc (minimum m (fun i => proj θ (x i))) (maximum m (fun i => proj θ (x i))) := ⟨hm,le_rfl⟩
      rw [hI] at hx
      exact hx.2
    · have hy : maximum k (fun i => proj θ (y i)) ∈ Icc (minimum k (fun i => proj θ (y i))) (maximum k (fun i => proj θ (y i))) := ⟨hk,le_rfl⟩
      rw [← hI] at hy
      exact hy.2
  unfold projectedWidth
  rw [hmin,hmax]

/-- Cauchy's exact perimeter formula for arbitrary finite samples,
    once their hull has been presented as a positively oriented convex
    polygonal circuit by a geometric certificate. The certificate consists
    of period, distinct vertices, strict turns, supporting edges, and hull
    equality. The monotone traversal of each projected boundary is proved,
    not assumed. -/
theorem exact_semiperimeter_of_strict_convex_cycle (m k : ℕ) (x : Fin (m+1) → Plane)
    (v : ℕ → Plane) (hv : StrictConvexCycle (k+1) v)
    (hHull : convexHull ℝ (range x) = convexHull ℝ (range v)) :
    (∑ i ∈ Finset.range (k+1), euclidLen (v (i+1)-v i))/2 = intrinsicSemiperimeter m x := by
  have hHull' : convexHull ℝ (range x) = convexHull ℝ (range (fun i : Fin (k+1) => v i.val)) := by
    rw [← periodic_vertex_range k v hv.2.1]
    exact hHull
  have hae : ∀ᵐ θ ∂angleLaw,
      (∑ i ∈ Finset.range (k+1), |proj θ (v (i+1)-v i)|) = 2*projectedWidth m x θ := by
    filter_upwards [supporting_cycle_variation_ae (k+1) v hv] with θ hθ
    rw [strict_projection_sSup k v hv θ,strict_projection_sInf k v hv θ] at hθ
    rw [projectedWidth_of_same_hull m k x _ hHull' θ]
    unfold projectedWidth
    simp_rw [proj_sub]
    exact hθ
  have hInt := integral_congr_ae hae
  first
  | rw [integral_finsetSum (Finset.range (k+1)) (fun i _ => proj_integrable_abs (v (i+1)-v i))] at hInt
  | rw [integral_finset_sum (Finset.range (k+1)) (fun i _ => proj_integrable_abs (v (i+1)-v i))] at hInt
  simp_rw [angular_abs_projection] at hInt
  rw [← Finset.mul_sum,integral_const_mul] at hInt
  unfold intrinsicSemiperimeter
  field_simp [Real.pi_ne_zero] at hInt ⊢
  nlinarith

#print axioms periodic_vertex_range
#print axioms projectedWidth_of_same_hull
#print axioms exact_semiperimeter_of_strict_convex_cycle
end StrictCauchy
