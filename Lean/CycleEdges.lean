import SupportingNeighbor
import Mathlib.Analysis.Convex.Hull

noncomputable section
open Set AngularMoments ConvexSweep SupportingNeighbor
namespace CycleEdges

theorem det_segment_zero {p q x : Plane} (hx : x ∈ segment ℝ p q) :
    det (q-p) (x-p) = 0 := by
  obtain ⟨a,b,ha,hb,hsum,rfl⟩ := hx
  unfold det
  simp
  linear_combination ((q.1-p.1)*p.2 - (q.2-p.2)*p.1)*hsum

theorem det_affine_segment (p q r s : Plane) (a b : ℝ) (hab : a+b=1) :
    det (q-p) (a • r+b • s-p) = a*det (q-p) (r-p)+b*det (q-p) (s-p) := by
  unfold det
  simp
  linear_combination ((q.1-p.1)*p.2 - (q.2-p.2)*p.1)*hab

/-- A supporting edge is strictly supporting on every other vertex of
a strictly exposed finite planar set. -/
theorem strict_supporting_edge (T : Finset Plane) (hS : StrictSupport T)
    (p q r : Plane) (hp : p∈T) (hq : q∈T) (hr : r∈T)
    (hpq : p≠q) (hrp : r≠p) (hrq : r≠q)
    (h : 0 ≤ det (q-p) (r-p)) :
    0 < det (q-p) (r-p) := by
  exact lt_of_le_of_ne h (Ne.symm (no_three_collinear T hS p q r hp hq hr hpq hrp.symm hrq.symm))

/-- If two pairs of distinct points are different as unordered pairs, at
least one point of the second pair is outside the first pair. -/
theorem outside_pair (p q r s : Plane) (hrs : r≠s)
    (hne : ({p,q} : Set Plane) ≠ {r,s}) :
    (r≠p ∧ r≠q) ∨ (s≠p ∧ s≠q) := by
  by_contra hn
  have hr : r=p ∨ r=q := by
    by_contra! hr
    exact hn (Or.inl hr)
  have hs : s=p ∨ s=q := by
    by_contra! hs
    exact hn (Or.inr hs)
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl
  · exact hrs rfl
  · exact hne rfl
  · exact hne (Set.pair_comm _ _)
  · exact hrs rfl

/-- A segment formed by a different pair of vertices can meet the supporting
edge only at one of its endpoints. -/
theorem endpoint_on_support (T : Finset Plane) (hS : StrictSupport T)
    (p q r s x : Plane) (hp : p∈T) (hq : q∈T) (hr : r∈T) (hs : s∈T)
    (hpq : p≠q) (hrs : r≠s) (hne : ({p,q} : Set Plane) ≠ {r,s})
    (hsupp : ∀ y∈T, 0≤det (q-p) (y-p))
    (hx1 : x∈segment ℝ p q) (hx2 : x∈segment ℝ r s) :
    x∈({r,s} : Set Plane) := by
  have hz := det_segment_zero hx1
  rcases hx2 with ⟨a,b,ha,hb,hab,rfl⟩
  rw [det_affine_segment p q r s a b hab] at hz
  have hR := hsupp r hr
  have hS' := hsupp s hs
  have hR' : 0 ≤ a * det (q-p) (r-p) := mul_nonneg ha hR
  have hS'' : 0 ≤ b * det (q-p) (s-p) := mul_nonneg hb hS'
  rcases outside_pair p q r s hrs hne with ⟨hrp,hrq⟩|⟨hsp,hsq⟩
  · have hp' := strict_supporting_edge T hS p q r hp hq hr hpq hrp hrq hR
    have hzero : a*det (q-p) (r-p)=0 := by linarith
    have hAzero := (mul_eq_zero.mp hzero).resolve_right hp'.ne'
    have hBone : b=1 := by linarith
    right
    simp [hAzero,hBone]
  · have hp' := strict_supporting_edge T hS p q s hp hq hs hpq hsp hsq hS'
    have hzero : b*det (q-p) (s-p)=0 := by linarith
    have hBzero := (mul_eq_zero.mp hzero).resolve_right hp'.ne'
    have hAone : a=1 := by linarith
    left
    simp [hAone,hBzero]

/-- Distinct supporting edges intersect exactly in their common endpoints.
This simultaneously excludes intersections of nonadjacent edges and
overlaps between adjacent edges of the strictly convex boundary cycle. -/
theorem supporting_edges_intersection (T : Finset Plane) (hS : StrictSupport T)
    (p q r s : Plane) (hp : p∈T) (hq : q∈T) (hr : r∈T) (hs : s∈T)
    (hpq : p≠q) (hrs : r≠s) (hne : ({p,q} : Set Plane) ≠ {r,s})
    (h1 : ∀ y∈T, 0≤det (q-p) (y-p))
    (h2 : ∀ y∈T, 0≤det (s-r) (y-r)) :
    segment ℝ p q ∩ segment ℝ r s = {p,q} ∩ {r,s} := by
  ext x
  constructor
  · rintro ⟨hx1,hx2⟩
    exact ⟨endpoint_on_support T hS r s p q x hr hs hp hq hrs hpq hne.symm h2 hx2 hx1,
      endpoint_on_support T hS p q r s x hp hq hr hs hpq hrs hne h1 hx1 hx2⟩
  · rintro ⟨hx1,hx2⟩
    constructor
    · rcases hx1 with hx1|hx1
      · subst x
        exact left_mem_segment ℝ p q
      · simp only [Set.mem_singleton_iff] at hx1
        subst x
        exact right_mem_segment ℝ p q
    · rcases hx2 with hx2|hx2
      · subst x
        exact left_mem_segment ℝ r s
      · simp only [Set.mem_singleton_iff] at hx2
        subst x
        exact right_mem_segment ℝ r s

/-- A supporting segment is contained in the topological frontier of the
actual finite convex hull, even at its endpoints. -/
theorem supporting_edge_subset_frontier (T : Finset Plane)
    (p q : Plane) (hp : p∈T) (hq : q∈T) (hpq : p≠q)
    (hsupp : ∀ y∈T, 0≤det (q-p) (y-p)) :
    segment ℝ p q ⊆ frontier (convexHull ℝ (T:Set Plane)) := by
  let H := convexHull ℝ (T:Set Plane)
  have hhalf : Convex ℝ {y : Plane | 0≤det (q-p) (y-p)} := by
    intro u hu v hv a b ha hb hab
    change 0 ≤ det (q-p) (a • u+b • v-p)
    rw [det_affine_segment p q u v a b hab]
    exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
  have hsub : H ⊆ {y | 0≤det (q-p) (y-p)} :=
    convexHull_min (fun y hy => hsupp y hy) hhalf
  have hseg : segment ℝ p q ⊆ H := (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq)
  intro x hx
  have hz := det_segment_zero hx
  change x∈closure H \ interior H
  refine ⟨subset_closure (hseg hx),?_⟩
  intro hxi
  let n : Plane := (q.2-p.2,-(q.1-p.1))
  let f (t : ℝ) : Plane := x + t • n
  have hf : Continuous f := by dsimp [f]; fun_prop
  have ho : IsOpen (f ⁻¹' interior H) := isOpen_interior.preimage hf
  have h0 : (0:ℝ) ∈ f ⁻¹' interior H := by simpa [f] using hxi
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  have ht : ε/2 ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
    linarith
  have hh := hsub (interior_subset (hball ht))
  change 0 ≤ det (q-p) (f (ε/2)-p) at hh
  have hid (t : ℝ) : det (q-p) (f t-p) =
      det (q-p) (x-p) - t*((q.1-p.1)^2+(q.2-p.2)^2) := by
    unfold f n det
    simp
    ring
  rw [hid,hz] at hh
  have hpos : 0 < (q.1-p.1)^2+(q.2-p.2)^2 := by
    by_contra! hn
    apply hpq
    apply Prod.ext
    · nlinarith [sq_nonneg (q.1-p.1),sq_nonneg (q.2-p.2)]
    · nlinarith [sq_nonneg (q.1-p.1),sq_nonneg (q.2-p.2)]
  linarith [mul_pos (show 0<ε/2 by positivity) hpos]

#print axioms supporting_edge_subset_frontier
#print axioms det_segment_zero
#print axioms strict_supporting_edge
#print axioms endpoint_on_support
#print axioms supporting_edges_intersection
end CycleEdges
