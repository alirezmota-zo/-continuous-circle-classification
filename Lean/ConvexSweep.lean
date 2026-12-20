import AngularMoments
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open MeasureTheory Set Function Filter
open scoped BigOperators
noncomputable section
namespace ConvexSweep
open AngularMoments
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def det (p q : Plane) : ℝ := p.1*q.2-p.2*q.1

theorem projection_det_identity (θ : Angle) (e f w : Plane) :
    det e f * proj θ w = det e w * proj θ f - det f w * proj θ e := by
  unfold det proj
  ring

/-- At a positively turning vertex of a polygon with its inward side on
    the left of the incoming and outgoing edges, any local projected
    maximum is a global projected maximum. -/
theorem local_max_support (θ : Angle) (a b c x : Plane)
    (hturn : 0 < det (b-a) (c-b))
    (hin : 0 ≤ det (b-a) (x-a)) (hout : 0 ≤ det (c-b) (x-b))
    (h₁ : proj θ a ≤ proj θ b) (h₂ : proj θ c ≤ proj θ b) :
    proj θ x ≤ proj θ b := by
  have hd : 0 ≤ det (b-a) (x-b) := by
    have h : det (b-a) (x-a) = det (b-a) (x-b) := by unfold det; simp; ring
    rw [← h]; exact hin
  have hsub (p q : Plane) : proj θ (p-q) = proj θ p-proj θ q := by
    unfold proj; simp; ring
  have he : 0 ≤ proj θ (b-a) := by rw [hsub]; linarith
  have hf : proj θ (c-b) ≤ 0 := by rw [hsub]; linarith
  have hr : det (b-a) (c-b) * proj θ (x-b) ≤ 0 := by
    rw [projection_det_identity]
    exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos hd hf) (mul_nonneg hout he))
  have hx : proj θ (x-b) ≤ 0 := nonpos_of_mul_nonpos_right hr hturn
  rw [hsub] at hx
  linarith

theorem local_min_support (θ : Angle) (a b c x : Plane)
    (hturn : 0 < det (b-a) (c-b))
    (hin : 0 ≤ det (b-a) (x-a)) (hout : 0 ≤ det (c-b) (x-b))
    (h₁ : proj θ b ≤ proj θ a) (h₂ : proj θ b ≤ proj θ c) :
    proj θ b ≤ proj θ x := by
  have hd : 0 ≤ det (b-a) (x-b) := by
    have h : det (b-a) (x-a) = det (b-a) (x-b) := by unfold det; simp; ring
    rw [← h]; exact hin
  have hsub (p q : Plane) : proj θ (p-q) = proj θ p-proj θ q := by
    unfold proj; simp; ring
  have he : proj θ (b-a) ≤ 0 := by rw [hsub]; linarith
  have hf : 0 ≤ proj θ (c-b) := by rw [hsub]; linarith
  have hr : 0 ≤ det (b-a) (c-b) * proj θ (x-b) := by
    rw [projection_det_identity]
    exact sub_nonneg.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos hout he) (mul_nonneg hd hf))
  have hx : 0 ≤ proj θ (x-b) := nonneg_of_mul_nonneg_right hr hturn
  rw [hsub] at hx
  linarith

theorem finite_max_attained (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∃ j, a ≤ j ∧ j ≤ b ∧ ∀ i, a ≤ i → i ≤ b → f i ≤ f j := by
  let s := Finset.Icc a b
  have hne : s.Nonempty := ⟨a,Finset.mem_Icc.mpr ⟨le_rfl,hab⟩⟩
  have hs : s.sup' hne f ∈ f '' (s : Set ℕ) := by
    apply Finset.sup'_mem (f '' (s : Set ℕ)) _ s hne f (fun i hi => ⟨i,hi,rfl⟩)
    intro u hu v hv
    rcases le_total u v with h|h
    · simpa [sup_eq_right.mpr h] using hv
    · simpa [sup_eq_left.mpr h] using hu
  obtain ⟨j,hj,he⟩ := hs
  have hj' : a ≤ j ∧ j ≤ b := Finset.mem_Icc.mp hj
  refine ⟨j,hj'.1,hj'.2,?_⟩
  intro i hi₁ hi₂
  rw [he]
  exact Finset.le_sup' f (Finset.mem_Icc.mpr ⟨hi₁,hi₂⟩)

theorem monotone_arcs (f : ℕ → ℝ) (N k : ℕ)
    (hk : k ≤ N)
    (hmin : ∀ i ≤ N, f 0 ≤ f i)
    (hclose : f N = f 0)
    (hmax : ∀ i ≤ N, f i ≤ f k)
    (hunique : ∀ i ≤ N, f i=f k → i=k)
    (hlocal : ∀ i, 0 < i → i < N → f (i-1) ≤ f i → f (i+1) ≤ f i → f k ≤ f i) :
    (∀ i < k, f i ≤ f (i+1)) ∧ (∀ i, k ≤ i → i < N → f (i+1) ≤ f i) := by
  constructor
  · intro i hi
    by_contra! hdec
    obtain ⟨j,hj0,hji,hj⟩ := finite_max_attained f 0 i (Nat.zero_le i)
    have htop : f i ≤ f j := hj i (by omega) le_rfl
    have hjpos : 0 < j := by
      by_contra! h
      have hjz : j=0 := by omega
      have hf := hmin (i+1) (by omega)
      rw [hjz] at htop
      linarith
    have hp : f (j-1) ≤ f j := hj (j-1) (by omega) (by omega)
    have hn : f (j+1) ≤ f j := by
      by_cases h : j=i
      · subst j; linarith
      · exact hj (j+1) (by omega) (by omega)
    have he : f j=f k := le_antisymm (hmax j (by omega)) (hlocal j hjpos (by omega) hp hn)
    have hjk := hunique j (by omega) he
    omega
  · intro i hi hiN
    by_contra! hinc
    obtain ⟨j,hji,hjN,hj⟩ := finite_max_attained f (i+1) N (by omega)
    have htop : f (i+1) ≤ f j := hj (i+1) le_rfl (by omega)
    have hjlt : j < N := by
      by_contra! h
      have hje : j=N := by omega
      have hf := hmin i (by omega)
      rw [hje,hclose] at htop
      linarith
    have hp : f (j-1) ≤ f j := by
      by_cases h : j=i+1
      · rw [h] at *
        have he : i+1-1=i := by omega
        rw [he]
        linarith
      · exact hj (j-1) (by omega) (by omega)
    have hn : f (j+1) ≤ f j := hj (j+1) (by omega) (by omega)
    have he : f j=f k := le_antisymm (hmax j hjN) (hlocal j (by omega) hjlt hp hn)
    have hjk := hunique j hjN he
    omega

theorem absolute_differences_monotone (f : ℕ → ℝ) (n : ℕ)
    (hm : ∀ i < n, f i ≤ f (i+1)) :
    ∑ i ∈ Finset.range n, |f (i+1)-f i| = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih (fun i hi => hm i (by omega)),abs_of_nonneg (sub_nonneg.mpr (hm n (by omega)))]
    ring

theorem absolute_differences_antitone (f : ℕ → ℝ) (n : ℕ)
    (hm : ∀ i < n, f (i+1) ≤ f i) :
    ∑ i ∈ Finset.range n, |f (i+1)-f i| = f 0-f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih (fun i hi => hm i (by omega)),abs_of_nonpos (sub_nonpos.mpr (hm n (by omega)))]
    ring

theorem convex_cycle_variation (f : ℕ → ℝ) (N k : ℕ)
    (hk : k ≤ N)
    (hmin : ∀ i ≤ N, f 0 ≤ f i)
    (hclose : f N = f 0)
    (hmax : ∀ i ≤ N, f i ≤ f k)
    (hunique : ∀ i ≤ N, f i=f k → i=k)
    (hlocal : ∀ i, 0 < i → i < N → f (i-1) ≤ f i → f (i+1) ≤ f i → f k ≤ f i) :
    ∑ i ∈ Finset.range N, |f (i+1)-f i| = 2*(f k-f 0) := by
  obtain ⟨hup,hdown⟩ := monotone_arcs f N k hk hmin hclose hmax hunique hlocal
  have he : N=k+(N-k) := by omega
  have hg := absolute_differences_antitone (fun i => f (k+i)) (N-k)
    (fun i hi => by simpa [Nat.add_assoc] using hdown (k+i) (by omega) (by omega))
  calc
    _ = (∑ i ∈ Finset.range k, |f (i+1)-f i|) +
        (∑ i ∈ Finset.range (N-k), |f (k+i+1)-f (k+i)|) := by
          conv_lhs => rw [he]
          rw [Finset.sum_range_add]
    _ = 2*(f k-f 0) := by
      rw [absolute_differences_monotone f k hup]
      simp only [Nat.add_zero] at hg
      rw [← he,hclose] at hg
      simp only [Nat.add_assoc] at *
      rw [hg]
      ring

#print axioms projection_det_identity
#print axioms local_max_support
#print axioms local_min_support
#print axioms monotone_arcs
#print axioms convex_cycle_variation


theorem periodic_nat_mod {α : Type*} (f : ℕ → α) (N : ℕ) (hN : 0 < N)
    (hp : ∀ i, f (i+N)=f i) (i : ℕ) : f (i%N)=f i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i<N
    · rw [Nat.mod_eq_of_lt h]
    · have hle : N ≤ i := by omega
      have hlt : i-N < i := by omega
      rw [Nat.mod_eq_sub_mod hle,ih (i-N) hlt]
      have he : (i-N)+N=i := by omega
      rw [← hp (i-N),he]

theorem periodic_sum_shift (g : ℕ → ℝ) (N : ℕ) (hp : ∀ i, g (i+N)=g i) (j : ℕ) :
    (∑ i ∈ Finset.range N, g (j+i)) = ∑ i ∈ Finset.range N, g i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he := (Finset.sum_range_succ (fun i => g (j+i)) N).symm.trans
      (Finset.sum_range_succ' (fun i => g (j+i)) N)
    simp only [Nat.add_zero,hp] at he
    have hs : (∑ i ∈ Finset.range N, g ((j+1)+i)) = ∑ i ∈ Finset.range N, g (j+(i+1)) := by
      apply Finset.sum_congr rfl
      intro i hi; congr 1; omega
    rw [hs,← ih]
    linarith

/-- A closed positively turning cycle of supporting edges. Distinct
    vertices are required only over one period, not in the repeated path. -/
def StrictConvexCycle (N : ℕ) (v : ℕ → Plane) : Prop :=
  2 ≤ N ∧
  (∀ i, v (i+N)=v i) ∧
  (∀ i j, i<N → j<N → v i=v j → i=j) ∧
  (∀ i, 0 < det (v (i+1)-v i) (v (i+2)-v (i+1))) ∧
  (∀ i j, 0 ≤ det (v (i+1)-v i) (v j-v i))

theorem supporting_cycle_variation (N : ℕ) (v : ℕ → Plane) (hcycle : StrictConvexCycle N v)
    (θ : Angle) (hg : ∀ i j, i<N → j<N → proj θ (v i)=proj θ (v j) → i=j) :
    (∑ i ∈ Finset.range N, |proj θ (v (i+1))-proj θ (v i)|) =
      2*(sSup (range (fun i => proj θ (v i))) - sInf (range (fun i => proj θ (v i)))) := by
  obtain ⟨hN,hper,hvertices,hturn,hsupp⟩ := hcycle
  let f : ℕ → ℝ := fun i => proj θ (v i)
  have hfper (i : ℕ) : f (i+N)=f i := by simp [f,hper]
  have hfmod (i : ℕ) := periodic_nat_mod f N (by omega) hfper i
  obtain ⟨s,hs0,hsN,hs⟩ := finite_max_attained (fun i => -f i) 0 (N-1) (by omega)
  have hsmin (i : ℕ) : f s ≤ f i := by
    have h := hs (i%N) (by omega) (Nat.le_sub_one_of_lt (Nat.mod_lt i (by omega)))
    rw [hfmod] at h
    linarith
  let g : ℕ → ℝ := fun i => f (s+i)
  have hg0 (i : ℕ) : g 0 ≤ g i := by simpa [g] using hsmin (s+i)
  have hgper (i : ℕ) : g (i+N)=g i := by simp [g,← Nat.add_assoc,hfper]
  have hgclose : g N=g 0 := by simpa using hgper 0
  have hginj (i j : ℕ) (hi : i<N) (hj : j<N) (he : g i=g j) : i=j := by
    have h : f ((s+i)%N)=f ((s+j)%N) := by rw [hfmod,hfmod]; exact he
    have hmod := hg ((s+i)%N) ((s+j)%N) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h
    have hmod' := Nat.ModEq.add_left_cancel' s (show s+i ≡ s+j [MOD N] from hmod)
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using hmod'
  obtain ⟨k,hk0,hkN,hk⟩ := finite_max_attained g 0 (N-1) (by omega)
  have hkpos : 0<k := by
    by_contra! h
    have hkz : k=0 := by omega
    have h1 := hk 1 (by omega) (by omega)
    rw [hkz] at h1
    have he := hginj 1 0 (by omega) (by omega) (le_antisymm h1 (hg0 1))
    omega
  have hgmax : ∀ i ≤ N, g i ≤ g k := by
    intro i hi
    by_cases h : i=N
    · subst i; rw [hgclose]; exact hg0 k
    · exact hk i (by omega) (by omega)
  have hgunique : ∀ i ≤ N, g i=g k → i=k := by
    intro i hi he
    by_cases h : i=N
    · rw [h,hgclose] at he
      have h := hginj 0 k (by omega) (by omega) he
      omega
    · exact hginj i k (by omega) (by omega) he
  have hgLocal : ∀ i, 0 < i → i < N → g (i-1) ≤ g i → g (i+1) ≤ g i → g k ≤ g i := by
    intro i hi hiN hprev hnext
    let t := s+(i-1)
    have he1 : t+1=s+i := by dsimp [t]; omega
    have he2 : t+2=s+(i+1) := by dsimp [t]; omega
    have hu := local_max_support θ (v t) (v (t+1)) (v (t+2)) (v (s+k))
      (hturn t) (hsupp t (s+k)) (hsupp (t+1) (s+k)) 
    rw [he1,he2] at hu
    exact hu hprev hnext
  have hv := convex_cycle_variation g N k (by omega) (fun i _ => hg0 i) hgclose hgmax hgunique hgLocal
  let d : ℕ → ℝ := fun i => |f (i+1)-f i|
  have hdper (i : ℕ) : d (i+N)=d i := by
    unfold d
    rw [show i+N+1=i+1+N by omega,hfper,hfper]
  have hsShift := periodic_sum_shift d N hdper s
  have heShift : (∑ i ∈ Finset.range N, |g (i+1)-g i|) = ∑ i ∈ Finset.range N, d (s+i) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [d,g,Nat.add_assoc]
  rw [heShift,hsShift] at hv
  have hInf : sInf (range f)=g 0 := by
    have he : IsLeast (range f) (g 0) := by
      refine ⟨⟨s,by simp [g]⟩,?_⟩
      rintro _ ⟨i,rfl⟩
      simpa [g] using hsmin i
    exact he.csInf_eq
  have hgmaxall (i : ℕ) : g i ≤ g k := by
    have he := periodic_nat_mod g N (by omega) hgper i
    rw [← he]
    exact hgmax _ (Nat.mod_lt i (by omega)).le
  have hfmaxall (i : ℕ) : f i ≤ g k := by
    have he : s+(i+N-s)=i+N := by omega
    have hh := hgmaxall (i+N-s)
    unfold g at hh
    rw [he,hfper] at hh
    exact hh
  have hSup : sSup (range f)=g k := by
    have he : IsGreatest (range f) (g k) := by
      refine ⟨⟨s+k,rfl⟩,?_⟩
      rintro _ ⟨i,rfl⟩
      exact hfmaxall i
    exact he.csSup_eq
  change (∑ i ∈ Finset.range N, d i) = 2*(sSup (range f)-sInf (range f))
  rw [hSup,hInf,hv]

#print axioms periodic_nat_mod
#print axioms periodic_sum_shift
#print axioms supporting_cycle_variation



theorem angle_singleton_zero (φ : Angle) : angleLaw {φ} = 0 := by
  have hmap : Measure.map (fun x : ℝ => (x : Angle)) (volume.restrict (Ioc 0 (2*Real.pi))) = volume := by
    simpa using (AddCircle.measurePreserving_mk (2*Real.pi) 0).map_eq
  induction φ using Real.Angle.induction_on
  rename_i r
  have hcount : ((fun x : ℝ => (x : Angle)) ⁻¹' {(r : Angle)}).Countable := by
    apply Set.Countable.mono _ (Set.countable_range (fun k : ℤ => r + k • (2*Real.pi)))
    intro x hx
    have he : (x : Angle)=(r : Angle) := hx
    have hz : x-r ∈ AddSubgroup.zmultiples (2*Real.pi) :=
      QuotientAddGroup.eq_iff_sub_mem.mp he
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    refine ⟨k,?_⟩
    change r+k • (2*Real.pi)=x
    rw [hk]
    ring
  have hpre : (volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi)) (((fun x : ℝ => (x : Angle))) ⁻¹' {(r : Angle)}) = 0 := by
    exact hcount.measure_zero _
  rw [angleLaw,Measure.smul_apply,← hmap,Measure.map_apply (AddCircle.measurePreserving_mk (2*Real.pi) 0).measurable (measurableSet_singleton _)]
  change ENNReal.ofReal (1/(2*Real.pi)) • (volume.restrict (Ioc 0 (2*Real.pi))) ((fun x : ℝ => (x : Angle)) ⁻¹' {(r : Angle)})=0
  rw [hpre,smul_zero]

theorem abs_cos_ne_zero_ae : ∀ᵐ θ : Angle ∂angleLaw, Real.Angle.cos θ ≠ 0 := by
  rw [ae_iff]
  have he : {θ : Angle | ¬ Real.Angle.cos θ ≠ 0} =
      {(((Real.pi/2) : ℝ) : Angle)} ∪ {(((-Real.pi/2) : ℝ) : Angle)} := by
    ext θ
    change ¬ Real.Angle.cos θ ≠ 0 ↔ θ=(((Real.pi/2) : ℝ) : Angle) ∨ θ=(((-Real.pi/2) : ℝ) : Angle)
    simp only [ne_eq,not_not]
    rw [Real.Angle.cos_eq_zero_iff]
    rfl
  change angleLaw {θ : Angle | ¬ Real.Angle.cos θ ≠ 0}=0
  rw [he]
  apply le_antisymm _ bot_le
  exact (measure_union_le _ _).trans (by rw [angle_singleton_zero,angle_singleton_zero,add_zero]; exact bot_le)

theorem generic_projection_ne (p q : Plane) (h : p ≠ q) :
    ∀ᵐ θ ∂angleLaw, proj θ p ≠ proj θ q := by
  let z : ℂ := ⟨p.1-q.1,p.2-q.2⟩
  let φ : Angle := ((-z.arg : ℝ) : Angle)
  have hz : z ≠ 0 := by
    intro hz
    apply h
    apply Prod.ext
    · have he := congrArg Complex.re hz
      change p.1-q.1=0 at he
      linarith
    · have he := congrArg Complex.im hz
      change p.2-q.2=0 at he
      linarith
  have hc : ‖z‖ * Real.cos z.arg = p.1-q.1 := Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * Real.sin z.arg = p.2-q.2 := Complex.norm_mul_sin_arg z
  have he (θ : Angle) : proj θ p - proj θ q = ‖z‖*Real.Angle.cos (θ+φ) := by
    unfold proj
    change _ = ‖z‖*Real.Angle.cos ((show Real.Angle from θ)+((-z.arg : ℝ) : Real.Angle))
    rw [Real.Angle.cos_add,Real.Angle.cos_coe,Real.Angle.sin_coe,Real.cos_neg,Real.sin_neg]
    linear_combination -(Real.Angle.cos θ)*hc-(Real.Angle.sin θ)*hs
  have hae : ∀ᵐ θ : Angle ∂angleLaw, Real.Angle.cos (θ+φ) ≠ 0 := by
    have hh := abs_cos_ne_zero_ae
    rw [← angle_translation φ] at hh
    have hm : Measurable (fun θ : Angle => θ+φ) := by fun_prop
    have hc : Continuous (fun θ : Angle => Real.Angle.cos θ) := Real.Angle.continuous_cos
    exact (ae_map_iff hm.aemeasurable (hc.measurable (measurableSet_singleton _).compl)).mp hh
  filter_upwards [hae] with θ hθ
  exact sub_ne_zero.mp (by rw [he]; exact mul_ne_zero (norm_ne_zero_iff.mpr hz) hθ)

theorem generic_cycle_projection (N : ℕ) (v : ℕ → Plane)
    (hi : ∀ i j, i<N → j<N → v i=v j → i=j) :
    ∀ᵐ θ ∂angleLaw, ∀ i j, i<N → j<N → proj θ (v i)=proj θ (v j) → i=j := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i=j
  · exact ae_of_all _ fun θ _ _ _ => hij
  by_cases hiN : i<N
  · by_cases hjN : j<N
    · have hne : v i≠v j := fun he => hij (hi i j hiN hjN he)
      filter_upwards [generic_projection_ne (v i) (v j) hne] with θ hθ
      exact fun _ _ he => False.elim (hθ he)
    · exact ae_of_all _ fun θ _ h _ => False.elim (hjN h)
  · exact ae_of_all _ fun θ h _ _ => False.elim (hiN h)

theorem supporting_cycle_variation_ae (N : ℕ) (v : ℕ → Plane) (h : StrictConvexCycle N v) :
    ∀ᵐ θ ∂angleLaw,
      (∑ i ∈ Finset.range N, |proj θ (v (i+1))-proj θ (v i)|) =
        2*(sSup (range (fun i => proj θ (v i))) - sInf (range (fun i => proj θ (v i)))) := by
  filter_upwards [generic_cycle_projection N v h.2.2.1] with θ hg
  exact supporting_cycle_variation N v h θ hg

#print axioms angle_singleton_zero
#print axioms generic_projection_ne
#print axioms generic_cycle_projection
#print axioms supporting_cycle_variation_ae

end ConvexSweep
