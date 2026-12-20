import ConvexSweep

noncomputable section
open Set Function
open AngularMoments ConvexSweep
namespace SupportingNeighbor

def StrictSupport (T : Finset Plane) : Prop :=
  ∀ p ∈ T, ∃ a b : ℝ, ∀ q ∈ T, q ≠ p →
    0 < a*(q.1-p.1)+b*(q.2-p.2)

def dot (a b : ℝ) (v : Plane) : ℝ := a*v.1+b*v.2

theorem dot_sub (a b : ℝ) (v w : Plane) :
    dot a b (v-w) = dot a b v - dot a b w := by
  unfold dot
  simp
  ring

theorem dot_diff_identity (a b c d : ℝ) (p q r : Plane) :
    dot a b (q-p)*dot c d (r-p) - dot a b (r-p)*dot c d (q-p) =
      (a*d-b*c)*det (q-p) (r-p) := by
  unfold dot det
  simp
  ring

theorem no_three_collinear (T : Finset Plane) (hS : StrictSupport T)
    (p q r : Plane) (hp : p ∈ T) (hq : q ∈ T) (hr : r ∈ T)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    det (q-p) (r-p) ≠ 0 := by
  intro hz
  obtain ⟨a,b,hab⟩ := hS p hp
  obtain ⟨c,d,hcd⟩ := hS q hq
  obtain ⟨e,f,hef⟩ := hS r hr
  let A := dot a b (q-p)
  let B := dot a b (r-p)
  have hA : 0 < A := hab q hq hpq.symm
  have hB : 0 < B := hab r hr hpr.symm
  let C := dot c d (q-p)
  let D := dot c d (r-p)
  have hCp : 0 < dot c d (p-q) := hcd p hp hpq
  have hCd : 0 < dot c d (r-q) := hcd r hr hqr.symm
  have hC : C < 0 := by
    dsimp [C]
    rw [dot_sub] at hCp ⊢
    linarith
  have hDC : 0 < D-C := by
    dsimp [C,D]
    simp_rw [dot_sub] at hCd ⊢
    linarith
  have h1 : A*D - B*C = 0 := by
    dsimp [A,B,C,D]
    rw [dot_diff_identity,hz,mul_zero]
  have hBA : B < A := by
    by_contra! hle
    have hnon := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) hC.le
    have hpos := mul_pos hA hDC
    linarith only [show A*(D-C)=(B-A)*C by linarith only [h1],hnon,hpos]
  let E := dot e f (q-p)
  let F := dot e f (r-p)
  have hFp : 0 < dot e f (p-r) := hef p hp hpr
  have hFe : 0 < dot e f (q-r) := hef q hq hqr
  have hF : F < 0 := by
    dsimp [F]
    rw [dot_sub] at hFp ⊢
    linarith
  have hEF : 0 < E-F := by
    dsimp [E,F]
    simp_rw [dot_sub] at hFe ⊢
    linarith
  have h2 : A*F - B*E = 0 := by
    dsimp [A,B,E,F]
    rw [dot_diff_identity,hz,mul_zero]
  have hnot := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hBA.le) hF.le
  have hpos := mul_pos hB hEF
  linarith only [show B*(E-F)=(A-B)*F by linarith only [h2],hnot,hpos]

theorem outgoing_exists (T : Finset Plane) (hS : StrictSupport T)
    (hcard : 3 ≤ T.card) (p : Plane) (hp : p ∈ T) :
    ∃ q ∈ T, q ≠ p ∧ ∀ x ∈ T, 0 ≤ det (q-p) (x-p) := by
  classical
  obtain ⟨a,b,hs⟩ := hS p hp
  have hne : (T.erase p).Nonempty := by
    rw [← Finset.card_pos,Finset.card_erase_of_mem hp]
    omega
  let slope (x : Plane) := det (a,b) (x-p) / dot a b (x-p)
  obtain ⟨q,hq,hmin⟩ := Finset.exists_min_image (T.erase p) slope hne
  obtain ⟨hqp,hqT⟩ := Finset.mem_erase.mp hq
  have hdq : 0 < dot a b (q-p) := hs q hqT hqp
  refine ⟨q,hqT,hqp,?_⟩
  intro x hx
  by_cases hxp : x = p
  · subst x
    simp [det]
  have hdx : 0 < dot a b (x-p) := hs x hx hxp
  have hineq := hmin x (Finset.mem_erase.mpr ⟨hxp,hx⟩)
  dsimp [slope] at hineq
  have hineq' := (div_le_div_iff₀ hdq hdx).mp hineq
  have habpos : 0 < a^2+b^2 := by
    by_contra! hn
    have ha : a = 0 := by nlinarith [sq_nonneg a,sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a,sq_nonneg b]
    simp [dot,ha,hb] at hdq
  have hid : dot a b (q-p)*det (a,b) (x-p) -
      det (a,b) (q-p)*dot a b (x-p) = (a^2+b^2)*det (q-p) (x-p) := by
    unfold dot det
    simp
    ring
  have hprod : 0 ≤ (a^2+b^2)*det (q-p) (x-p) := by
    rw [← hid]
    linarith only [hineq']
  exact nonneg_of_mul_nonneg_right hprod habpos

theorem support_turn (p q r : Plane) :
    det (q-p) (r-q) = det (q-p) (r-p) := by
  unfold det
  simp
  ring

theorem opposite_support (p q r : Plane) :
    det (r-q) (p-q) = -det (r-p) (q-p) := by
  unfold det
  simp
  ring

theorem incoming_unique (T : Finset Plane) (hS : StrictSupport T)
    (p q r : Plane) (hp : p ∈ T) (hq : q ∈ T) (hr : r ∈ T)
    (hpq : p ≠ q) (hrq : r ≠ q)
    (h1 : ∀ x ∈ T, 0 ≤ det (q-p) (x-p))
    (h2 : ∀ x ∈ T, 0 ≤ det (q-r) (x-r)) : p = r := by
  by_contra hpr
  have ha := h1 r hr
  have hb := h2 p hp
  have hc : det (q-p) (r-p) = -det (q-r) (p-r) := by
    unfold det
    simp
    ring
  exact no_three_collinear T hS p q r hp hq hr hpq hpr hrq.symm (by linarith)

theorem no_reverse_edge (T : Finset Plane) (hS : StrictSupport T) (hcard : 3 ≤ T.card)
    (p q : Plane) (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q)
    (h1 : ∀ x ∈ T, 0 ≤ det (q-p) (x-p))
    (h2 : ∀ x ∈ T, 0 ≤ det (p-q) (x-q)) : False := by
  classical
  have hn : ((T.erase p).erase q).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm,hq⟩), Finset.card_erase_of_mem hp]
    omega
  obtain ⟨r,hr⟩ := hn
  obtain ⟨hrq,hr'⟩ := Finset.mem_erase.mp hr
  obtain ⟨hrp,hrT⟩ := Finset.mem_erase.mp hr'
  have ha := h1 r hrT
  have hb := h2 r hrT
  have hc : det (q-p) (r-p) = -det (p-q) (r-q) := by
    unfold det
    simp
    ring
  exact no_three_collinear T hS p q r hp hq hrT hpq hrp.symm hrq.symm (by linarith)

theorem successor_exists (T : Finset Plane) (hS : StrictSupport T) (hcard : 3 ≤ T.card) :
    ∃ f : {p // p ∈ T} → {p // p ∈ T}, Function.Injective f ∧
      (∀ p, f p ≠ p) ∧
      (∀ p x : {p // p ∈ T}, 0 ≤ det ((f p).val-p.val) (x.val-p.val)) ∧
      (∀ p, 0 < det ((f p).val-p.val) ((f (f p)).val-(f p).val)) := by
  classical
  have he (p : {p // p ∈ T}) : ∃ q : {p // p ∈ T},
      q ≠ p ∧ ∀ x : {p // p ∈ T}, 0 ≤ det (q.val-p.val) (x.val-p.val) := by
    obtain ⟨q,hq,hne,hsupp⟩ := outgoing_exists T hS hcard p.val p.property
    exact ⟨⟨q,hq⟩,fun he => hne (congrArg Subtype.val he),fun x => hsupp x.val x.property⟩
  choose f hfne hfsupp using he
  have hfn (p : {p // p ∈ T}) : (f p).val ≠ p.val := fun h => hfne p (Subtype.ext h)
  refine ⟨f,?_,hfne,hfsupp,?_⟩
  · intro p r hfr
    apply Subtype.ext
    apply incoming_unique T hS p.val (f p).val r.val p.property (f p).property r.property (hfn p).symm
    · rw [hfr]; exact (hfn r).symm
    · intro x hx
      exact hfsupp p ⟨x,hx⟩
    · intro x hx
      rw [hfr]
      exact hfsupp r ⟨x,hx⟩
  · intro p
    let q := f p
    let r := f q
    have hpq : p.val ≠ q.val := (hfn p).symm
    have hqr : q.val ≠ r.val := (hfn q).symm
    have hpr : p.val ≠ r.val := by
      intro hpr
      apply no_reverse_edge T hS hcard p.val q.val p.property q.property hpq
      · intro x hx
        exact hfsupp p ⟨x,hx⟩
      · intro x hx
        rw [hpr]
        exact hfsupp q ⟨x,hx⟩
    have hnon := hfsupp p r
    have hnz := no_three_collinear T hS p.val q.val r.val p.property q.property r.property hpq hpr hqr
    change 0 < det (q.val-p.val) (r.val-q.val)
    rw [support_turn]
    exact lt_of_le_of_ne hnon (Ne.symm hnz)

/-- All points to the left of both strictly turning edges have dot product
at least the dot product at any local minimum along the three vertices.
This version applies to every real-linear functional on the plane. -/
theorem local_min_support_dot (s t : ℝ) (p q r x : Plane)
    (hturn : 0 < det (q-p) (r-q))
    (hin : 0 ≤ det (q-p) (x-p)) (hout : 0 ≤ det (r-q) (x-q))
    (h₁ : dot s t q ≤ dot s t p) (h₂ : dot s t q ≤ dot s t r) :
    dot s t q ≤ dot s t x := by
  have hd : 0 ≤ det (q-p) (x-q) := by
    rwa [support_turn p q x] 
  have he : dot s t (q-p) ≤ 0 := by rw [dot_sub]; linarith
  have hf : 0 ≤ dot s t (r-q) := by rw [dot_sub]; linarith
  have hid : det (q-p) (r-q) * dot s t (x-q) =
      det (q-p) (x-q) * dot s t (r-q) - det (r-q) (x-q) * dot s t (q-p) := by
    unfold det dot
    simp
    ring
  have hh : 0 ≤ det (q-p) (r-q) * dot s t (x-q) := by
    rw [hid]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hout he).trans (mul_nonneg hd hf))
  have hnon := nonneg_of_mul_nonneg_right hh hturn
  rw [dot_sub] at hnon
  linarith

/-- Every strict supporting cycle on a strictly exposed finite set contains
all members of that set. An omitted vertex has a strict exposing functional;
its cycle minimum is impossible by local support and strict turning. -/
theorem cycle_covers (T : Finset Plane) (hS : StrictSupport T)
    (N : ℕ) (hN : 0 < N) (v : ℕ → Plane)
    (hv : ∀ i, v i ∈ T)
    (hperiod : ∀ i, v (i+N) = v i)
    (hturn : ∀ i, 0 < det (v (i+1)-v i) (v (i+2)-v (i+1)))
    (hsupp : ∀ i x, x ∈ T → 0 ≤ det (v (i+1)-v i) (x-v i)) :
    Set.range v = (T : Set Plane) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact hv i
  · intro hx
    by_contra hn
    obtain ⟨a,b,hs⟩ := hS x hx
    have hgt (i : ℕ) : dot a b x < dot a b (v i) := by
      have hne : v i ≠ x := fun he => hn ⟨i,he⟩
      have hh : 0 < dot a b (v i-x) := hs (v i) (hv i) hne
      rw [dot_sub] at hh
      linarith
    obtain ⟨j,hj0,hjN,hmin⟩ := finite_max_attained (fun i => -dot a b (v i)) 0 (N-1) (by omega)
    have hglob (i : ℕ) : dot a b (v j) ≤ dot a b (v i) := by
      have hmod := periodic_nat_mod v N hN hperiod i
      have hh := hmin (i%N) (by omega) (by have := Nat.mod_lt i hN; omega)
      rw [hmod] at hh
      linarith
    let k := j+N-1
    have hk : k+1 = j+N := by dsimp [k]; omega
    have hkq : v (k+1) = v j := by rw [hk,hperiod]
    have h1 : dot a b (v (k+1)) ≤ dot a b (v k) := by rw [hkq]; exact hglob _
    have h2 : dot a b (v (k+1)) ≤ dot a b (v (k+2)) := by rw [hkq]; exact hglob _
    exact (not_le_of_gt (hgt (k+1)))
      (local_min_support_dot a b (v k) (v (k+1)) (v (k+2)) x
        (hturn k) (hsupp k x hx) (hsupp (k+1) x hx) h1 h2)

#print axioms cycle_covers
#print axioms local_min_support_dot
#print axioms no_three_collinear
#print axioms outgoing_exists
#print axioms incoming_unique
#print axioms no_reverse_edge
#print axioms successor_exists
end SupportingNeighbor
