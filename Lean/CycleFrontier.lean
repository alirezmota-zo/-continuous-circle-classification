import CycleHull

open Set
open AngularMoments ConvexSweep
noncomputable section
namespace CycleFrontier

/-- Signed inward edge coordinate. -/
def edgeValue (v : ℕ → Plane) (i : ℕ) (x : Plane) : ℝ :=
  det (v (i+1)-v i) (x-v i)

def supportingHalfplane (v : ℕ → Plane) (i : ℕ) : Set Plane :=
  {x | 0 ≤ edgeValue v i x}

def inwardHalfplane (v : ℕ → Plane) (i : ℕ) : Set Plane :=
  {x | 0 < edgeValue v i x}

def supportingFace (v : ℕ → Plane) (i : ℕ) : Set Plane :=
  {x ∈ convexHull ℝ (range v) | edgeValue v i x = 0}

theorem edgeValue_continuous (v : ℕ → Plane) (i : ℕ) :
    Continuous (edgeValue v i) := by
  unfold edgeValue det
  fun_prop

theorem supportingHalfplane_convex (v : ℕ → Plane) (i : ℕ) :
    Convex ℝ (supportingHalfplane v i) := by
  intro x hx y hy a b ha hb hab
  have hlin : edgeValue v i (a • x+b • y) =
      a*edgeValue v i x + b*edgeValue v i y := by
    unfold edgeValue det
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination ((v (i+1)).1-(v i).1) * (v i).2 * hab -
      ((v (i+1)).2-(v i).2) * (v i).1 * hab
  change 0 ≤ edgeValue v i x at hx
  change 0 ≤ edgeValue v i y at hy
  change 0 ≤ edgeValue v i (a • x+b • y)
  rw [hlin]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

theorem edgeValue_periodic (N : ℕ) (v : ℕ → Plane)
    (hcycle : StrictConvexCycle N v) (x : Plane) (i : ℕ) :
    edgeValue v (i+N) x = edgeValue v i x := by
  unfold edgeValue
  rw [show i+N+1=i+1+N by omega,hcycle.2.1,hcycle.2.1]

/-- The actual hull equals the intersection of the supporting closed
halfplanes indexed by one period of its ordered polygon. -/
theorem hull_eq_closedHalfplanes (N : ℕ) (v : ℕ → Plane) (hcycle : StrictConvexCycle N v) :
    convexHull ℝ (range v) = ⋂ i : Fin N, supportingHalfplane v i := by
  ext x
  constructor
  · intro hx
    apply mem_iInter.mpr
    intro i
    exact convexHull_min (by
      rintro _ ⟨j,rfl⟩
      exact hcycle.2.2.2.2 i j) (supportingHalfplane_convex v i) hx
  · intro hx
    apply CycleHull.mem_hull_of_support N v hcycle x
    intro i
    have hi := periodic_nat_mod (fun j => edgeValue v j x) N (by have := hcycle.1; omega)
      (edgeValue_periodic N v hcycle x) i
    change 0 ≤ edgeValue v i x
    rw [← hi]
    exact mem_iInter.mp hx ⟨i%N,Nat.mod_lt _ (by have := hcycle.1; omega)⟩

theorem hull_closed (N : ℕ) (v : ℕ → Plane) (hcycle : StrictConvexCycle N v) :
    IsClosed (convexHull ℝ (range v)) := by
  rw [hull_eq_closedHalfplanes N v hcycle]
  apply isClosed_iInter
  intro i
  exact isClosed_le continuous_const (edgeValue_continuous v i)

/-- All strict halfplane inequalities imply interior membership. -/
theorem mem_interior_of_strict (N : ℕ) (v : ℕ → Plane) (hcycle : StrictConvexCycle N v)
    (x : Plane) (hx : ∀ i : Fin N, 0 < edgeValue v i x) :
    x ∈ interior (convexHull ℝ (range v)) := by
  let U := ⋂ i : Fin N, inwardHalfplane v i
  have hU : IsOpen U := isOpen_iInter_of_finite (fun i =>
    isOpen_lt continuous_const (edgeValue_continuous v i))
  have hSub : U ⊆ convexHull ℝ (range v) := by
    rw [hull_eq_closedHalfplanes N v hcycle]
    intro y hy
    apply mem_iInter.mpr
    intro i
    have hyi := mem_iInter.mp hy i
    change 0 < edgeValue v i y at hyi
    change 0 ≤ edgeValue v i y
    exact le_of_lt hyi
  exact interior_maximal hSub hU (mem_iInter.mpr hx)

/-- A point on a supporting line is not an interior point: moving by
an arbitrarily short positive multiple of the outward normal makes the
corresponding inequality strictly negative. -/
theorem not_mem_interior_of_edge_zero (N : ℕ) (v : ℕ → Plane)
    (hcycle : StrictConvexCycle N v) (x : Plane) (i : Fin N)
    (hx : edgeValue v i x = 0) :
    x ∉ interior (convexHull ℝ (range v)) := by
  intro hxint
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
  let e : Plane := v (i.val+1)-v i.val
  let n : Plane := (e.2,-e.1)
  have he : e ≠ 0 := by
    intro hz
    have ht := hcycle.2.2.2.1 i.val
    change 0 < det e (v (i.val+2)-v (i.val+1)) at ht
    rw [hz] at ht
    simp [det] at ht
  have hsq : 0 < e.1^2+e.2^2 := by
    by_contra! h
    have h1 : e.1 = 0 := by nlinarith [sq_nonneg e.1,sq_nonneg e.2]
    have h2 : e.2 = 0 := by nlinarith [sq_nonneg e.1,sq_nonneg e.2]
    exact he (Prod.ext h1 h2)
  let δ := ε/(2*(‖n‖+1))
  have hnorm : 0 < ‖n‖+1 := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : δ*‖n‖ < ε := by
    dsimp [δ]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (mul_pos (by norm_num) hnorm)]
    nlinarith [mul_nonneg hε.le (norm_nonneg n)]
  let y := x + δ • n
  have hyball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball,dist_eq_norm]
    dsimp only [y]
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hδ.le]
    exact hsmall
  have hyint := hball hyball
  have hyHull : y ∈ convexHull ℝ (range v) := interior_subset hyint
  have hyv : 0 ≤ edgeValue v i y := by
    rw [hull_eq_closedHalfplanes N v hcycle] at hyHull
    exact mem_iInter.mp hyHull i
  have heq : edgeValue v i y = edgeValue v i x-δ*(e.1^2+e.2^2) := by
    change det e (x+δ • n-v i.val) = det e (x-v i.val)-δ*(e.1^2+e.2^2)
    dsimp only [n]
    unfold det
    simp
    ring
  rw [heq,hx,zero_sub] at hyv
  linarith [mul_pos hδ hsq]

/-- A point is on the polygon frontier exactly when it belongs to the
hull and one edge coordinate vanishes. -/
theorem frontier_eq_supportingFaces (N : ℕ) (v : ℕ → Plane) (hcycle : StrictConvexCycle N v) :
    frontier (convexHull ℝ (range v)) = ⋃ i : Fin N, supportingFace v i := by
  rw [(hull_closed N v hcycle).frontier_eq]
  ext x
  constructor
  · rintro ⟨hx,hni⟩
    have hh : ∀ i : Fin N, 0 ≤ edgeValue v i x := by
      rw [hull_eq_closedHalfplanes N v hcycle] at hx
      exact mem_iInter.mp hx
    by_contra! hc
    have hstrict : ∀ i : Fin N, 0 < edgeValue v i x := by
      intro i
      apply lt_of_le_of_ne (hh i)
      intro he
      exact hc (mem_iUnion.mpr ⟨i,⟨hx,he.symm⟩⟩)
    exact hni (mem_interior_of_strict N v hcycle x hstrict)
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨hi.1,not_mem_interior_of_edge_zero N v hcycle x i hi.2⟩

#print axioms hull_eq_closedHalfplanes
#print axioms frontier_eq_supportingFaces
end CycleFrontier
