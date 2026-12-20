import StrictCauchy
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

open Set Function
open AngularMoments ConvexSweep
open scoped BigOperators

noncomputable section
namespace CycleHull
set_option maxHeartbeats 1000000

/-- Determinant coordinates work for every real continuous linear functional,
not only the normalized angular projections. -/
theorem det_linear (l : Plane →L[ℝ] ℝ) (e f w : Plane) :
    det e f * l w = det e w * l f - det f w * l e := by
  have hv : det e f • w = det e w • f - det f w • e := by
    apply Prod.ext <;> simp [det] <;> ring
  have h := congrArg l hv
  simpa only [map_smul, map_sub,smul_eq_mul] using h

theorem local_max_linear (l : Plane →L[ℝ] ℝ) (a b c x : Plane)
    (hturn : 0 < det (b-a) (c-b))
    (hin : 0 ≤ det (b-a) (x-a)) (hout : 0 ≤ det (c-b) (x-b))
    (h₁ : l a ≤ l b) (h₂ : l c ≤ l b) : l x ≤ l b := by
  have hd : 0 ≤ det (b-a) (x-b) := by
    have h : det (b-a) (x-a) = det (b-a) (x-b) := by unfold det; simp; ring
    rwa [← h]
  have he : 0 ≤ l (b-a) := by rw [map_sub]; linarith
  have hf : l (c-b) ≤ 0 := by rw [map_sub]; linarith
  have hr : det (b-a) (c-b) * l (x-b) ≤ 0 := by
    rw [det_linear]
    exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos hd hf) (mul_nonneg hout he))
  have hx := nonpos_of_mul_nonpos_right hr hturn
  rw [map_sub] at hx
  linarith

theorem cycle_max_linear (N : ℕ) (v : ℕ → Plane) (hcycle : StrictConvexCycle N v)
    (x : Plane) (hx : ∀ i, 0 ≤ det (v (i+1)-v i) (x-v i))
    (l : Plane →L[ℝ] ℝ) : ∃ j, l x ≤ l (v j) := by
  obtain ⟨hN,hper,hvertices,hturn,hsupp⟩ := hcycle
  let f : ℕ → ℝ := fun i => l (v i)
  have hfper (i : ℕ) : f (i+N)=f i := by simp [f,hper]
  obtain ⟨s,hs0,hsN,hs⟩ := finite_max_attained f 0 (N-1) (by omega)
  have hmax (i : ℕ) : f i ≤ f s := by
    have hh := hs (i%N) (by omega) (Nat.le_sub_one_of_lt (Nat.mod_lt i (by omega)))
    rw [periodic_nat_mod f N (by omega) hfper] at hh
    exact hh
  let t := s+N-1
  have hts : t+1=s+N := by dsimp [t]; omega
  have hmid : f (t+1)=f s := by rw [hts,hfper]
  refine ⟨t+1,local_max_linear l (v t) (v (t+1)) (v (t+2)) x (hturn t) (hx t) (hx (t+1)) ?_ ?_⟩
  · change f t ≤ f (t+1)
    rw [hmid]
    exact hmax t
  · change f (t+2) ≤ f (t+1)
    rw [hmid]
    exact hmax _

/-- All points on the inner side of every directed edge of a strict
supporting cycle lie in its convex hull. -/
theorem mem_hull_of_support (N : ℕ) (v : ℕ → Plane) (hcycle : StrictConvexCycle N v)
    (x : Plane) (hx : ∀ i, 0 ≤ det (v (i+1)-v i) (x-v i)) :
    x ∈ convexHull ℝ (range v) := by
  have hfinite : (range v).Finite := by
    have hper := hcycle.2.1
    have h : range v = range (fun i : Fin N => v i.val) := by
      ext p
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨⟨i%N,Nat.mod_lt _ (by have := hcycle.1; omega)⟩,periodic_nat_mod v N (by have := hcycle.1; omega) hper i⟩
      · rintro ⟨i,rfl⟩
        exact ⟨i.val,rfl⟩
    rw [h]
    exact finite_range _
  by_contra hn
  obtain ⟨l,u,hu,hx'⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (range v)) hfinite.isCompact_convexHull.isClosed hn
  obtain ⟨j,hj⟩ := cycle_max_linear N v hcycle x hx l
  have hlt := hu (v j) (subset_convexHull ℝ (range v) (mem_range_self j))
  linarith

theorem hull_eq_of_support (T : Finset Plane) (N : ℕ) (v : ℕ → Plane)
    (hcycle : StrictConvexCycle N v) (hv : ∀ i, v i ∈ T)
    (hs : ∀ i x, x ∈ T → 0 ≤ det (v (i+1)-v i) (x-v i)) :
    convexHull ℝ (↑T : Set Plane) = convexHull ℝ (range v) := by
  apply Subset.antisymm
  · exact convexHull_min (fun x hx => mem_hull_of_support N v hcycle x (fun i => hs i x hx))
      (convex_convexHull _ _)
  · apply convexHull_mono
    rintro _ ⟨i,rfl⟩
    exact hv i

#print axioms det_linear
#print axioms mem_hull_of_support
#print axioms hull_eq_of_support

end CycleHull
