import ExtremeFinite
import SupportingNeighbor
import FiniteCycle
import CycleHull
import CollinearHull

open Set Function
open AngularMoments ConvexSweep HullGeometry
open scoped BigOperators
noncomputable section
namespace FiniteHull
set_option maxHeartbeats 1000000

theorem cycle_length_ge_three (N : ℕ) (v : ℕ → Plane) (hv : StrictConvexCycle N v) : 3 ≤ N := by
  by_contra! h
  have hN : N=2 := by have := hv.1; omega
  have hper := hv.2.1 0
  rw [hN] at hper
  simp only [zero_add] at hper
  have ht := hv.2.2.2.1 0
  simp only [zero_add] at ht
  rw [hper] at ht
  unfold det at ht
  simp at ht
  nlinarith

/-- Minimal finite generators form one ordered strictly turning supporting
boundary cycle whenever at least three generators are needed. -/
theorem minimal_generators_cycle (T : Finset Plane)
    (he : ∀ p ∈ T, p ∉ convexHull ℝ (↑(T.erase p) : Set Plane))
    (hcard : 3 ≤ T.card) :
    ∃ (N : ℕ) (v : ℕ → Plane), 3 ≤ N ∧ StrictConvexCycle N v ∧
      range v = (↑T : Set Plane) ∧
      ∀ i x, x ∈ T → 0 ≤ det (v (i+1)-v i) (x-v i) := by
  classical
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  have hS : SupportingNeighbor.StrictSupport T :=
    fun p hp => ExtremeFinite.strict_support T p hp (he p hp)
  obtain ⟨f,hf,hne,hsupp,hturn⟩ := SupportingNeighbor.successor_exists T hS hcard
  obtain ⟨N,v,hv,hvmem,hvsupp⟩ := FiniteCycle.exists_supporting_cycle T hT f hf hne hturn hsupp
  have hhull := CycleHull.hull_eq_of_support T N v hv hvmem hvsupp
  refine ⟨N,v,cycle_length_ge_three N v hv,hv,?_,hvsupp⟩
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    exact hvmem i
  · intro hp
    by_contra hpnot
    have hsub : range v ⊆ (↑(T.erase p) : Set Plane) := by
      rintro _ ⟨i,rfl⟩
      exact Finset.mem_erase.mpr ⟨fun h => hpnot ⟨i,h⟩,hvmem i⟩
    have hp' : p ∈ convexHull ℝ (range v) := by
      rw [← hhull]
      exact subset_convexHull ℝ _ hp
    exact he p hp (convexHull_mono hsub hp')

/-- Exact finite-hull dichotomy. The polygon case includes the minimal set
of extreme generators, its complete ordered traversal, and the hull equality. -/
theorem finite_hull_representation (S : Finset Plane) (hS : S.Nonempty) :
    (∃ p ∈ S, ∃ q ∈ S, convexHull ℝ (↑S : Set Plane) = segment ℝ p q) ∨
    (∃ T : Finset Plane, ∃ N : ℕ, ∃ v : ℕ → Plane,
      T ⊆ S ∧ (∀ t ∈ T, t ∉ convexHull ℝ (↑(T.erase t) : Set Plane)) ∧
      3 ≤ N ∧ StrictConvexCycle N v ∧ range v = (↑T : Set Plane) ∧
      convexHull ℝ (↑S : Set Plane) = convexHull ℝ (range v)) := by
  classical
  obtain ⟨T,hTS,hH,he⟩ := ExtremeFinite.minimal_generators S
  have hT : T.Nonempty := by
    by_contra h
    have ht := Finset.not_nonempty_iff_eq_empty.mp h
    obtain ⟨p,hp⟩ := hS
    have hh := subset_convexHull ℝ (↑S : Set Plane) hp
    rw [← hH,ht,Finset.coe_empty,convexHull_empty] at hh
    exact hh
  by_cases hcard : T.card ≤ 2
  · left
    obtain ⟨p,hp,q,hq,hh⟩ := CollinearHull.hull_of_card_le_two T hT hcard
    exact ⟨p,hTS hp,q,hTS hq,hH.symm.trans hh⟩
  · right
    obtain ⟨N,v,hN,hv,hrange,hsupp⟩ := minimal_generators_cycle T he (by omega)
    exact ⟨T,N,v,hTS,he,hN,hv,hrange,by rw [hrange,hH]⟩

theorem segment_collinear {p q a b c : Plane} (ha : a ∈ segment ℝ p q)
    (hb : b ∈ segment ℝ p q) (hc : c ∈ segment ℝ p q) :
    det (b-a) (c-a) = 0 := by
  rw [segment_eq_image] at ha hb hc
  obtain ⟨s,hs,rfl⟩ := ha
  obtain ⟨t,ht,rfl⟩ := hb
  obtain ⟨u,hu,rfl⟩ := hc
  unfold det
  simp
  ring

/-- The last open geometric obligation: every finite planar set with
a noncollinear triple has an ordered strict supporting boundary cycle
generating exactly its convex hull. No polygon is assumed in advance. -/
theorem noncollinear_hull_cycle (S : Finset Plane)
    (h : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, det (b-a) (c-a) ≠ 0) :
    ∃ T : Finset Plane, ∃ N : ℕ, ∃ v : ℕ → Plane,
      T ⊆ S ∧ (∀ t ∈ T, t ∉ convexHull ℝ (↑(T.erase t) : Set Plane)) ∧
      3 ≤ N ∧ StrictConvexCycle N v ∧ range v = (↑T : Set Plane) ∧
      convexHull ℝ (↑S : Set Plane) = convexHull ℝ (range v) := by
  obtain ⟨a,ha,b,hb,c,hc,hdet⟩ := h
  rcases finite_hull_representation S ⟨a,ha⟩ with hseg|hcyc
  · obtain ⟨p,hp,q,hq,hh⟩ := hseg
    have hmem (z : Plane) (hz : z ∈ S) : z ∈ segment ℝ p q :=
      hh ▸ subset_convexHull ℝ (↑S : Set Plane) hz
    exact False.elim (hdet (segment_collinear (hmem a ha) (hmem b hb) (hmem c hc)))
  · exact hcyc

/-- Exact ordinary edge-length formula for every nonempty finite sample.
The collinear case includes all multiplicities and a singleton, with
the usual twice-traversed segment convention. The noncollinear case
supplies a genuine strict supporting convex cycle, not a certificate
assumed by the caller. -/
theorem ordinary_semiperimeter (m : ℕ) (x : Fin (m+1) → Plane) :
    (∃ p ∈ range x, ∃ q ∈ range x, convexHull ℝ (range x)=segment ℝ p q ∧
      intrinsicSemiperimeter m x=euclidLen (p-q)) ∨
    (∃ N : ℕ, ∃ v : ℕ → Plane, 3 ≤ N ∧ StrictConvexCycle N v ∧
      range v ⊆ range x ∧ convexHull ℝ (range x)=convexHull ℝ (range v) ∧
      intrinsicSemiperimeter m x =
        (∑ i ∈ Finset.range N, euclidLen (v (i+1)-v i))/2) := by
  classical
  let S := Finset.univ.image x
  have hS : (↑S : Set Plane) = range x := by
    simp [S,Finset.coe_image]
  have hs : S.Nonempty := ⟨x 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  rcases finite_hull_representation S hs with ⟨p,hp,q,hq,hh⟩|⟨T,N,v,hTS,he,hN,hv,hrange,hh⟩
  · left
    rw [hS] at hh
    exact ⟨p,hS ▸ hp,q,hS ▸ hq,hh,CollinearHull.semiperimeter_segment_of_hull m x p q hh⟩
  · right
    rw [hS] at hh
    have hsub : range v ⊆ range x := by
      rw [hrange,← hS]
      exact hTS
    refine ⟨N,v,hN,hv,hsub,hh,?_⟩
    have heq : N = (N-1)+1 := by omega
    have hh' : StrictConvexCycle ((N-1)+1) v := heq ▸ hv
    have hsum := StrictCauchy.exact_semiperimeter_of_strict_convex_cycle m (N-1) x v hh' hh
    rw [← heq] at hsum
    exact hsum.symm

#print axioms minimal_generators_cycle
#print axioms finite_hull_representation
#print axioms noncollinear_hull_cycle
#print axioms ordinary_semiperimeter
end FiniteHull
