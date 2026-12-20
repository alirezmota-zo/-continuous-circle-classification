import ConvexSweep
import Mathlib.Dynamics.PeriodicPts.Lemmas

open Function Set
noncomputable section
namespace FiniteCycle
open AngularMoments ConvexSweep

/-- An injective successor map on a nonempty finite set, with no fixed
points, gives a periodic orbit. Strict left turns and a supporting
half-plane condition at every successor edge pass to the orbit. -/
theorem exists_supporting_cycle (T : Finset Plane) (hT : T.Nonempty)
    (f : ↥T → ↥T) (hf : Function.Injective f) (hne : ∀ p, f p ≠ p)
    (hturn : ∀ p, 0 < det ((f p : Plane)-(p : Plane))
      ((f (f p) : Plane)-(f p : Plane)))
    (hsupp : ∀ p x : ↥T, 0 ≤ det ((f p : Plane)-(p : Plane))
      ((x : Plane)-(p : Plane))) :
    ∃ (N : ℕ) (v : ℕ → Plane), StrictConvexCycle N v ∧
      (∀ i, v i ∈ T) ∧
      (∀ i x, x ∈ T → 0 ≤ det (v (i+1)-v i) (x-v i)) := by
  obtain ⟨p,hp⟩ := hT
  let p₀ : ↥T := ⟨p,hp⟩
  let N := minimalPeriod f p₀
  let v : ℕ → Plane := fun n => ((f^[n] p₀ : ↥T) : Plane)
  have hNpos : 0 < N := minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts p₀)
  have hNt : 2 ≤ N := by
    by_contra! h
    have h1 : N = 1 := by omega
    have he : f^[N] p₀ = p₀ := iterate_minimalPeriod
    rw [h1,iterate_one] at he
    exact hne p₀ he
  have hvper (i : ℕ) : v (i+N) = v i := by
    unfold v
    exact congrArg Subtype.val iterate_add_minimalPeriod_eq
  have hvinj (i j : ℕ) (hi : i<N) (hj : j<N) (he : v i=v j) : i=j :=
    iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj |>.mp (Subtype.ext he)
  have hvsucc (n : ℕ) : v (n+1) = (f (f^[n] p₀) : Plane) := by
    unfold v
    rw [iterate_succ_apply']
  have hvturn (i : ℕ) : 0 < det (v (i+1)-v i) (v (i+2)-v (i+1)) := by
    have h := hturn (f^[i] p₀)
    rw [show i+2=(i+1)+1 by omega,hvsucc (i+1),iterate_succ_apply',hvsucc i]
    exact h
  have hvmem (i : ℕ) : v i ∈ T := (f^[i] p₀).property
  have hvsupp (i : ℕ) (x : Plane) (hx : x ∈ T) :
      0 ≤ det (v (i+1)-v i) (x-v i) := by
    rw [hvsucc]
    exact hsupp (f^[i] p₀) ⟨x,hx⟩
  exact ⟨N,v,⟨hNt,hvper,hvinj,hvturn,
    fun i j => hvsupp i (v j) (hvmem j)⟩,hvmem,hvsupp⟩

/-- A strict supporting cycle cannot have period two, because its first
turn would be the determinant of an edge and its negative. -/
theorem strictCycle_three_le (N : ℕ) (v : ℕ → Plane)
    (hcycle : StrictConvexCycle N v) : 3 ≤ N := by
  by_contra! h
  have hN : 2 ≤ N := hcycle.1
  have h2 : N=2 := by omega
  have hper := hcycle.2.1 0
  have ht := hcycle.2.2.2.1 0
  rw [h2,zero_add] at hper
  simp only [zero_add] at ht
  rw [hper] at ht
  have he : det (v 1-v 0) (v 0-v 1) = 0 := by unfold det; simp; ring
  rw [he] at ht
  exact (lt_irrefl 0) ht

#print axioms strictCycle_three_le
#print axioms exists_supporting_cycle
end FiniteCycle
