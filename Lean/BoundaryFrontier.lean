import FiniteHull
import CycleFrontier
import CycleEdges

open Set Function AngularMoments ConvexSweep HullGeometry
open scoped BigOperators
noncomputable section
namespace BoundaryFrontier
set_option maxHeartbeats 1000000

theorem frontier_eq_segments (T : Finset Plane) (N : ℕ) (v : ℕ → Plane)
    (he : ∀ p ∈ T, p ∉ convexHull ℝ (↑(T.erase p) : Set Plane))
    (hv : StrictConvexCycle N v) (hrange : range v = (↑T : Set Plane)) :
    frontier (convexHull ℝ (range v)) =
      ⋃ i : Fin N, segment ℝ (v i.val) (v (i.val+1)) := by
  rw [CycleFrontier.frontier_eq_supportingFaces N v hv]
  apply iUnion_congr
  intro i
  have hmem (j : ℕ) : v j ∈ T := by
    have h := mem_range_self j (f := v)
    rw [hrange] at h
    exact h
  have hne : v i.val ≠ v (i.val+1) := by
    intro h
    have ht := hv.2.2.2.1 i.val
    rw [← h,sub_self] at ht
    simp [det] at ht
  have hs (y : Plane) (hy : y ∈ T) : 0 ≤ det (v (i.val+1)-v i.val) (y-v i.val) := by
    have hy' : y ∈ range v := by rw [hrange]; exact hy
    obtain ⟨j,rfl⟩ := hy'
    exact hv.2.2.2.2 i.val j
  change convexHull ℝ (range v) ∩ {x | det (v (i.val+1)-v i.val) (x-v i.val)=0} = _
  rw [hrange]
  exact ExtremeFinite.support_line_hull T he (hmem _) (hmem _) hne hs

theorem noncollinear_frontier (S : Finset Plane)
    (h : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, det (b-a) (c-a) ≠ 0) :
    ∃ T : Finset Plane, ∃ N : ℕ, ∃ v : ℕ → Plane,
      T ⊆ S ∧ (∀ t ∈ T, t ∉ convexHull ℝ (↑(T.erase t) : Set Plane)) ∧
      3 ≤ N ∧ StrictConvexCycle N v ∧ range v = (↑T : Set Plane) ∧
      convexHull ℝ (↑S : Set Plane) = convexHull ℝ (range v) ∧
      frontier (convexHull ℝ (↑S : Set Plane)) =
        ⋃ i : Fin N, segment ℝ (v i.val) (v (i.val+1)) := by
  obtain ⟨T,N,v,hTS,he,hN,hv,hrange,hh⟩ := FiniteHull.noncollinear_hull_cycle S h
  exact ⟨T,N,v,hTS,he,hN,hv,hrange,hh,hh ▸ frontier_eq_segments T N v he hv hrange⟩

theorem ordinary_semiperimeter_frontier (m : ℕ) (x : Fin (m+1) → Plane) :
    (∃ p ∈ range x, ∃ q ∈ range x, convexHull ℝ (range x)=segment ℝ p q ∧
      intrinsicSemiperimeter m x=euclidLen (p-q)) ∨
    (∃ N : ℕ, ∃ v : ℕ → Plane, 3 ≤ N ∧ StrictConvexCycle N v ∧
      range v ⊆ range x ∧ convexHull ℝ (range x)=convexHull ℝ (range v) ∧
      frontier (convexHull ℝ (range x)) = ⋃ i : Fin N, segment ℝ (v i.val) (v (i.val+1)) ∧
      intrinsicSemiperimeter m x =
        (∑ i ∈ Finset.range N, euclidLen (v (i+1)-v i))/2) := by
  classical
  let S := Finset.univ.image x
  have hS : (↑S : Set Plane) = range x := by simp [S,Finset.coe_image]
  have hs : S.Nonempty := ⟨x 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  rcases FiniteHull.finite_hull_representation S hs with ⟨p,hp,q,hq,hh⟩|⟨T,N,v,hTS,he,hN,hv,hrange,hh⟩
  · left
    rw [hS] at hh
    exact ⟨p,hS ▸ hp,q,hS ▸ hq,hh,CollinearHull.semiperimeter_segment_of_hull m x p q hh⟩
  · right
    rw [hS] at hh
    have hsub : range v ⊆ range x := by rw [hrange,← hS]; exact hTS
    refine ⟨N,v,hN,hv,hsub,hh,?_,?_⟩
    · rw [hh]
      exact frontier_eq_segments T N v he hv hrange
    · have heq : N = (N-1)+1 := by omega
      have hh' : StrictConvexCycle ((N-1)+1) v := heq ▸ hv
      have hsum := StrictCauchy.exact_semiperimeter_of_strict_convex_cycle m (N-1) x v hh' hh
      rw [← heq] at hsum
      exact hsum.symm

#print axioms frontier_eq_segments
#print axioms noncollinear_frontier
#print axioms ordinary_semiperimeter_frontier
end BoundaryFrontier
