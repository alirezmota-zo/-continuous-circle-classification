import ConvexSweep
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

open Set
noncomputable section
namespace ExtremeFinite
open AngularMoments

theorem minimal_generators (S : Finset Plane) :
    ∃ T : Finset Plane, T ⊆ S ∧ convexHull ℝ (↑T : Set Plane) = convexHull ℝ (↑S : Set Plane) ∧
      ∀ v ∈ T, v ∉ convexHull ℝ (↑(T.erase v) : Set Plane) := by
  classical
  let p (n : ℕ) := ∃ T : Finset Plane, T ⊆ S ∧
    convexHull ℝ (↑T : Set Plane) = convexHull ℝ (↑S : Set Plane) ∧ T.card = n
  have hex : ∃ n, p n := ⟨S.card, S, Finset.Subset.rfl, rfl, rfl⟩
  obtain ⟨T, hTS, hH, hcard⟩ := Nat.find_spec hex
  refine ⟨T,hTS,hH,?_⟩
  intro v hv he
  have hh : convexHull ℝ (↑(T.erase v) : Set Plane) = convexHull ℝ (↑T : Set Plane) := by
    apply Set.Subset.antisymm
    · apply convexHull_mono
      exact Finset.erase_subset v T
    · apply convexHull_min _ (convex_convexHull ℝ _)
      intro w hw
      by_cases hwv : w = v
      · simpa [hwv] using he
      · exact subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hwv,hw⟩)
  have hp : p (T.erase v).card := ⟨T.erase v, (Finset.erase_subset v T).trans hTS, hh.trans hH, rfl⟩
  have hmin := Nat.find_min' hex hp
  rw [← hcard] at hmin
  exact (Finset.card_erase_lt_of_mem hv).not_ge hmin

theorem strict_support (T : Finset Plane) (v : Plane) (hv : v ∈ T)
    (he : v ∉ convexHull ℝ (↑(T.erase v) : Set Plane)) :
    ∃ a b : ℝ, ∀ w ∈ T, w ≠ v → 0 < a*(w.1-v.1)+b*(w.2-v.2) := by
  classical
  have hclosed : IsClosed (convexHull ℝ (↑(T.erase v) : Set Plane)) :=
    (T.erase v).finite_toSet.isClosed_convexHull
  obtain ⟨f,u,hfu,hu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed he
  have hcoord (x : Plane) : f x = f (1,0) * x.1 + f (0,1) * x.2 := by
    have heq : x = x.1 • ((1,0) : Plane) + x.2 • ((0,1) : Plane) := by ext <;> simp
    nth_rw 1 [heq]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  refine ⟨f (1,0), f (0,1), ?_⟩
  intro w hw hne
  have hw' : w ∈ convexHull ℝ (↑(T.erase v) : Set Plane) :=
    subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hne,hw⟩)
  have hlt := hfu.trans (hu w hw')
  rw [hcoord v,hcoord w] at hlt
  linarith

theorem scalar_multiple_of_det_zero (p q : Plane) (hp : p ≠ 0)
    (hd : ConvexSweep.det p q = 0) : ∃ t : ℝ, q = t • p := by
  unfold ConvexSweep.det at hd
  by_cases h : p.1 = 0
  · have hp2 : p.2 ≠ 0 := by
      intro hh
      apply hp
      ext <;> simp [h,hh]
    have hq : q.1 = 0 := by
      rw [h, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hd
      exact hd.resolve_left hp2
    refine ⟨q.2/p.2,?_⟩
    ext
    · simp [h,hq]
    · simp [div_mul_cancel₀ _ hp2]
  · refine ⟨q.1/p.1,?_⟩
    ext
    · simp [div_mul_cancel₀ _ h]
    · change q.2 = (q.1/p.1)*p.2
      field_simp
      linarith

theorem no_three_collinear (T : Finset Plane)
    (he : ∀ v ∈ T, v ∉ convexHull ℝ (↑(T.erase v) : Set Plane))
    {a b c : Plane} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ConvexSweep.det (b-a) (c-a) ≠ 0 := by
  intro hd
  obtain ⟨t,ht⟩ := scalar_multiple_of_det_zero (b-a) (c-a)
    (sub_ne_zero.mpr hab.symm) hd
  have ht0 : t ≠ 0 := by
    intro h
    rw [h,zero_smul,sub_eq_zero] at ht
    exact hac ht.symm
  have ht1 : t ≠ 1 := by
    intro h
    rw [h,one_smul] at ht
    exact hbc (sub_left_inj.mp ht).symm
  have h1 : c.1-a.1 = t*(b.1-a.1) := congrArg Prod.fst ht
  have h2 : c.2-a.2 = t*(b.2-a.2) := congrArg Prod.snd ht
  have hdot (u v : ℝ) : u*(c.1-a.1)+v*(c.2-a.2) =
      t*(u*(b.1-a.1)+v*(b.2-a.2)) := by rw [h1,h2]; ring
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · obtain ⟨u,v,hs⟩ := strict_support T a ha (he a ha)
    have hb' := hs b hb hab.symm
    have hc' := hs c hc hac.symm
    rw [hdot u v] at hc'
    exact (mul_neg_of_neg_of_pos hneg hb').not_gt hc'
  · rcases lt_or_gt_of_ne ht1 with hlt | hgt
    · obtain ⟨u,v,hs⟩ := strict_support T c hc (he c hc)
      have ha' := hs a ha hac
      have hb' := hs b hb hbc
      have hA : u*(a.1-c.1)+v*(a.2-c.2) =
          -t*(u*(b.1-a.1)+v*(b.2-a.2)) := by linear_combination -hdot u v
      have hB : u*(b.1-c.1)+v*(b.2-c.2) =
          (1-t)*(u*(b.1-a.1)+v*(b.2-a.2)) := by linear_combination -hdot u v
      rw [hA] at ha'
      rw [hB] at hb'
      have hh := pos_of_mul_pos_right hb' (sub_nonneg.mpr hlt.le)
      exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hpos) hh).not_gt ha'
    · obtain ⟨u,v,hs⟩ := strict_support T b hb (he b hb)
      have ha' := hs a ha hab
      have hc' := hs c hc hbc.symm
      have hA : u*(a.1-b.1)+v*(a.2-b.2) =
          -(u*(b.1-a.1)+v*(b.2-a.2)) := by ring
      have hC : u*(c.1-b.1)+v*(c.2-b.2) =
          (t-1)*(u*(b.1-a.1)+v*(b.2-a.2)) := by linear_combination hdot u v
      rw [hA] at ha'
      rw [hC] at hc'
      have hh := pos_of_mul_pos_right hc' (sub_nonneg.mpr hgt.le)
      linarith

theorem support_face (T : Finset Plane) (f : Plane →ₗ[ℝ] ℝ) (r : ℝ)
    (hs : ∀ y ∈ T, r ≤ f y) :
    convexHull ℝ (↑T : Set Plane) ∩ {x | f x = r} =
      convexHull ℝ (↑(T.filter (fun y => f y = r)) : Set Plane) := by
  classical
  let F := T.filter (fun y => f y = r)
  have hFT : F ⊆ T := Finset.filter_subset _ _
  ext x
  constructor
  · rintro ⟨hx, hfx⟩
    change f x = r at hfx
    rw [Finset.convexHull_eq] at hx
    obtain ⟨w,hw0,hw1,hxw⟩ := hx
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hxw
    have hsum : ∑ y ∈ T, w y * f y = r := by
      have h := congrArg f hxw
      simpa [map_sum, map_smul, smul_eq_mul, hfx] using h
    have hzero : ∑ y ∈ T, w y * (f y - r) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, hw1]
      ring
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y hy => mul_nonneg (hw0 y hy) (sub_nonneg.mpr (hs y hy)))).mp hzero
    have hvanish : ∀ y ∈ T, y ∉ F → w y = 0 := by
      intro y hy hyF
      have hne : f y ≠ r := by
        intro h
        apply hyF
        exact Finset.mem_filter.mpr ⟨hy,h⟩
      exact (mul_eq_zero.mp (hall y hy)).resolve_right (sub_ne_zero.mpr hne)
    have hwF : ∑ y ∈ F, w y = 1 := (Finset.sum_subset hFT hvanish).trans hw1
    have hxF : ∑ y ∈ F, w y • y = x := by
      rw [Finset.sum_subset hFT (fun y hy hyF => by rw [hvanish y hy hyF, zero_smul])]
      exact hxw
    change x ∈ convexHull ℝ (↑F : Set Plane)
    rw [Finset.convexHull_eq]
    exact ⟨w,fun y hy => hw0 y (hFT hy),hwF,by rw [Finset.centerMass_eq_of_sum_1 _ _ hwF]; exact hxF⟩
  · intro hx
    change x ∈ convexHull ℝ (↑F : Set Plane) at hx
    refine ⟨convexHull_mono (Finset.coe_subset.mpr hFT) hx, ?_⟩
    exact convexHull_min (fun y hy => (Finset.mem_filter.mp hy).2)
      ((convex_singleton r).linear_preimage f) hx

def detLinearMap (p : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun q := ConvexSweep.det p q
  map_add' x y := by unfold ConvexSweep.det; simp; ring
  map_smul' r x := by unfold ConvexSweep.det; simp; ring

theorem support_line_hull (T : Finset Plane)
    (he : ∀ v ∈ T, v ∉ convexHull ℝ (↑(T.erase v) : Set Plane))
    {a b : Plane} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hs : ∀ y ∈ T, 0 ≤ ConvexSweep.det (b-a) (y-a)) :
    convexHull ℝ (↑T : Set Plane) ∩ {x | ConvexSweep.det (b-a) (x-a) = 0} =
      segment ℝ a b := by
  classical
  let f := detLinearMap (b-a)
  have hdet (x : Plane) : ConvexSweep.det (b-a) (x-a) = f x - f a := by
    change f (x-a) = f x-f a
    exact map_sub f x a
  have hr : ∀ y ∈ T, f a ≤ f y := by
    intro y hy
    exact sub_nonneg.mp ((hdet y) ▸ hs y hy)
  have hline : {x | ConvexSweep.det (b-a) (x-a) = 0} = {x | f x = f a} := by
    ext x
    simp [hdet,sub_eq_zero]
  have hab' : f b = f a := by
    apply sub_eq_zero.mp
    rw [← hdet]
    unfold ConvexSweep.det
    ring
  have hfilter : T.filter (fun y => f y = f a) = {a,b} := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨hy,hfy⟩
      by_contra! h
      exact no_three_collinear T he ha hb hy hab (Ne.symm h.1) (Ne.symm h.2)
        (by rw [hdet,hfy,sub_self])
    · rintro (rfl | rfl)
      · exact ⟨ha,rfl⟩
      · exact ⟨hb,hab'⟩
  rw [hline,support_face T f (f a) hr,hfilter,Finset.coe_pair,convexHull_pair]

theorem hull_card_gt_two {S T : Finset Plane}
    (hull : convexHull ℝ (↑T : Set Plane) = convexHull ℝ (↑S : Set Plane))
    {a b c : Plane} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hnc : ConvexSweep.det (b-a) (c-a) ≠ 0) : 2 < T.card := by
  classical
  have ha' : a ∈ convexHull ℝ (↑T : Set Plane) :=
    hull ▸ subset_convexHull ℝ _ ha
  have hb' : b ∈ convexHull ℝ (↑T : Set Plane) :=
    hull ▸ subset_convexHull ℝ _ hb
  have hc' : c ∈ convexHull ℝ (↑T : Set Plane) :=
    hull ▸ subset_convexHull ℝ _ hc
  by_contra! hcard
  have hcases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0,Finset.coe_empty,convexHull_empty] at ha'
    exact ha'
  · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.coe_singleton,convexHull_singleton, Set.mem_singleton_iff] at ha' hb'
    apply hnc
    rw [ha',hb',sub_self]
    simp [ConvexSweep.det]
  · obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp h2
    let f := detLinearMap (v-u)
    have huv' : f v = f u := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      change ConvexSweep.det (v-u) (v-u) = 0
      unfold ConvexSweep.det
      ring
    have hline : convexHull ℝ (↑({u,v} : Finset Plane) : Set Plane) ⊆ f ⁻¹' {f u} := by
      apply convexHull_min _ ((convex_singleton (f u)).linear_preimage f)
      intro w hw
      change w ∈ ({u,v} : Finset Plane) at hw
      rcases Finset.mem_insert.mp hw with rfl | H
      · rfl
      · obtain rfl := Finset.mem_singleton.mp H
        exact huv'
    have hcol (w : Plane) (hw : w ∈ convexHull ℝ (↑({u,v} : Finset Plane) : Set Plane)) :
        ConvexSweep.det (v-u) (w-a) = 0 := by
      change f (w-a) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr ((hline hw : f w = f u).trans (hline ha' : f a = f u).symm)
    obtain ⟨t,ht⟩ := scalar_multiple_of_det_zero (v-u) (b-a) (sub_ne_zero.mpr huv.symm) (hcol b hb')
    obtain ⟨s,hs⟩ := scalar_multiple_of_det_zero (v-u) (c-a) (sub_ne_zero.mpr huv.symm) (hcol c hc')
    apply hnc
    rw [ht,hs]
    unfold ConvexSweep.det
    simp
    ring

theorem noncollinear_minimal_generators (S : Finset Plane)
    {a b c : Plane} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hnc : ConvexSweep.det (b-a) (c-a) ≠ 0) :
    ∃ T : Finset Plane, T ⊆ S ∧ convexHull ℝ (↑T : Set Plane) = convexHull ℝ (↑S : Set Plane) ∧
      2 < T.card ∧ ∀ v ∈ T, v ∉ convexHull ℝ (↑(T.erase v) : Set Plane) := by
  obtain ⟨T,hsub,hhull,he⟩ := minimal_generators S
  exact ⟨T,hsub,hhull,hull_card_gt_two hhull ha hb hc hnc,he⟩

theorem minimal_generators_subset_of_hull_eq {T U : Finset Plane}
    (he : ∀ v ∈ T, v ∉ convexHull ℝ (↑(T.erase v) : Set Plane))
    (hh : convexHull ℝ (↑T : Set Plane) = convexHull ℝ (↑U : Set Plane)) :
    T ⊆ U := by
  classical
  intro v hv
  obtain ⟨a,b,hab⟩ := strict_support T v hv (he v hv)
  let f : Plane →ₗ[ℝ] ℝ := {
    toFun := fun w => a*w.1+b*w.2
    map_add' := by intro x y; simp; ring
    map_smul' := by intro r x; simp; ring }
  have hstrict : ∀ w ∈ T, w ≠ v → f v < f w := by
    intro w hw hne
    have H := hab w hw hne
    change a*v.1+b*v.2 < a*w.1+b*w.2
    linarith
  have hweak : ∀ w ∈ T, f v ≤ f w := by
    intro w hw
    rcases eq_or_ne w v with rfl | hne
    · rfl
    · exact (hstrict w hw hne).le
  have hfilt : T.filter (fun y => f y = f v) = {v} := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨hy,hyf⟩
      by_contra hne
      exact (hstrict y hy hne).ne' hyf
    · rintro rfl
      exact ⟨hv,rfl⟩
  have hface : convexHull ℝ (↑T : Set Plane) ∩ {x | f x = f v} = {v} := by
    rw [support_face T f (f v) hweak,hfilt,Finset.coe_singleton,convexHull_singleton]
  have hall : convexHull ℝ (↑T : Set Plane) ⊆ f ⁻¹' Ici (f v) :=
    convexHull_min hweak ((convex_Ici (f v)).linear_preimage f)
  have hU : ∀ w ∈ U, f v ≤ f w := by
    intro w hw
    apply hall
    rw [hh]
    exact subset_convexHull ℝ _ hw
  have hnew : convexHull ℝ (↑(U.filter (fun y => f y = f v)) : Set Plane) = {v} := by
    rw [← support_face U f (f v) hU,← hh,hface]
  have hne : (U.filter (fun y => f y = f v)).Nonempty := by
    by_contra H
    rw [Finset.not_nonempty_iff_eq_empty.mp H, Finset.coe_empty,convexHull_empty] at hnew
    have hh' : v ∈ ({v} : Set Plane) := by simp
    rw [← hnew] at hh'
    exact hh'
  obtain ⟨w,hw⟩ := hne
  have hw' : w ∈ ({v} : Set Plane) := hnew ▸ subset_convexHull ℝ _ hw
  rw [Set.mem_singleton_iff.mp hw'] at hw
  exact (Finset.mem_filter.mp hw).1

theorem minimal_generators_unique {T U : Finset Plane}
    (hT : ∀ v ∈ T, v ∉ convexHull ℝ (↑(T.erase v) : Set Plane))
    (hU : ∀ v ∈ U, v ∉ convexHull ℝ (↑(U.erase v) : Set Plane))
    (hh : convexHull ℝ (↑T : Set Plane) = convexHull ℝ (↑U : Set Plane)) :
    T = U :=
  Finset.Subset.antisymm (minimal_generators_subset_of_hull_eq hT hh)
    (minimal_generators_subset_of_hull_eq hU hh.symm)

#print axioms minimal_generators_subset_of_hull_eq
#print axioms minimal_generators_unique

#print axioms hull_card_gt_two
#print axioms noncollinear_minimal_generators

#print axioms support_face
#print axioms support_line_hull

#print axioms scalar_multiple_of_det_zero
#print axioms no_three_collinear
#print axioms minimal_generators
#print axioms strict_support
end ExtremeFinite
