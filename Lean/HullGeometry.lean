import AngularMoments
import OrderStatistics
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open MeasureTheory Set Function
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

namespace HullGeometry
open AngularMoments OrderStatistics
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def projectedWidth (m : ℕ) (x : Fin (m+1) → Plane) (θ : Angle) : ℝ :=
  maximum m (fun i => proj θ (x i)) - minimum m (fun i => proj θ (x i))

def projLinear (θ : Angle) : Plane →ₗ[ℝ] ℝ where
  toFun := proj θ
  map_add' p q := by unfold proj; simp; ring
  map_smul' c p := by unfold proj; simp; ring

theorem maximum_attained (m : ℕ) (x : Fin (m+1) → ℝ) : maximum m x ∈ range x := by
  unfold maximum
  apply Finset.sup'_mem (range x) _ Finset.univ Finset.univ_nonempty x (fun i _ => mem_range_self i)
  intro a ha b hb
  rcases le_total a b with h|h
  · simpa [sup_eq_right.mpr h] using hb
  · simpa [sup_eq_left.mpr h] using ha

theorem minimum_attained (m : ℕ) (x : Fin (m+1) → ℝ) : minimum m x ∈ range x := by
  obtain ⟨i,hi⟩ := maximum_attained m (fun i => -x i)
  refine ⟨i,?_⟩
  unfold minimum
  rw [← hi, neg_neg]

theorem min_le_max (m : ℕ) (x : Fin (m+1) → ℝ) : minimum m x ≤ maximum m x := by
  have h1 := (le_min m x _).mp le_rfl (0 : Fin (m+1))
  have h2 := (max_le m x _).mp le_rfl (0 : Fin (m+1))
  exact h1.trans h2

theorem real_hull_eq (m : ℕ) (x : Fin (m+1) → ℝ) :
    convexHull ℝ (range x) = Icc (minimum m x) (maximum m x) := by
  apply Subset.antisymm
  · apply convexHull_min _ (convex_Icc _ _)
    rintro _ ⟨i,rfl⟩
    exact ⟨(le_min m x _).mp le_rfl i,(max_le m x _).mp le_rfl i⟩
  · have hmin := subset_convexHull ℝ (range x) (minimum_attained m x)
    have hmax := subset_convexHull ℝ (range x) (maximum_attained m x)
    have he := (convex_convexHull ℝ (range x)).segment_subset hmin hmax
    rwa [segment_eq_Icc (min_le_max m x)] at he

theorem projected_convex_hull (m : ℕ) (x : Fin (m+1) → Plane) (θ : Angle) :
    proj θ '' convexHull ℝ (range x) =
      Icc (minimum m (fun i => proj θ (x i))) (maximum m (fun i => proj θ (x i))) := by
  change (projLinear θ) '' _ = _
  rw [LinearMap.image_convexHull]
  have he : (projLinear θ) '' range x = range (fun i => proj θ (x i)) := by
    ext r
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨x i,mem_range_self i,rfl⟩
  rw [he,real_hull_eq]

theorem projectedWidth_nonneg (m : ℕ) (x : Fin (m+1) → Plane) (θ : Angle) :
    0 ≤ projectedWidth m x θ := sub_nonneg.mpr (min_le_max m _)

theorem projectedWidth_measurable (m : ℕ) :
    Measurable (fun p : Angle × (Fin (m+1) → Plane) => projectedWidth m p.2 p.1) := by
  have hm : Measurable (fun p : Angle × (Fin (m+1) → Plane) => fun i => proj p.1 (p.2 i)) := by
    first
    | exact measurable_pi_lambda _ (fun i => proj_joint.measurable.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  exact ((max_meas m).comp hm).sub ((min_meas m).comp hm)

def euclidLen (p : Plane) : ℝ := Real.sqrt (sqNorm p)

theorem abs_proj_le (θ : Angle) (p : Plane) : |proj θ p| ≤ euclidLen p := by
  have hpos : 0 ≤ sqNorm p := by unfold sqNorm; positivity
  have h := proj_sq_le p θ
  have hnon : 0 ≤ euclidLen p := Real.sqrt_nonneg _
  have hs : euclidLen p ^ 2 = sqNorm p := Real.sq_sqrt hpos
  by_contra! hc
  have hab : |proj θ p| ^ 2 = proj θ p ^ 2 := sq_abs _
  nlinarith [mul_pos (sub_pos.mpr hc) (add_pos_of_nonneg_of_pos hnon (lt_of_le_of_lt hnon hc))]

theorem projectedWidth_bound (m : ℕ) (x : Fin (m+1) → Plane) (θ : Angle) :
    projectedWidth m x θ ≤ 2 * ∑ i, euclidLen (x i) := by
  have hsum (i : Fin (m+1)) : euclidLen (x i) ≤ ∑ j, euclidLen (x j) :=
    Finset.single_le_sum (f := fun j => euclidLen (x j)) (fun j _ => Real.sqrt_nonneg _) (Finset.mem_univ i)
  have h1 : maximum m (fun i => proj θ (x i)) ≤ ∑ i, euclidLen (x i) :=
    (max_le m _ _).mpr (fun i => (le_abs_self _).trans ((abs_proj_le θ (x i)).trans (hsum i)))
  have h2 : -(∑ i, euclidLen (x i)) ≤ minimum m (fun i => proj θ (x i)) :=
    (le_min m _ _).mpr (fun i => by
      have h := (abs_proj_le θ (x i)).trans (hsum i)
      exact (abs_le.mp h).1)
  unfold projectedWidth
  linarith

theorem projectedWidth_integrable (m : ℕ) (x : Fin (m+1) → Plane) :
    Integrable (projectedWidth m x) angleLaw := by
  letI := angle_probability
  have hm : Measurable (projectedWidth m x) := (projectedWidth_measurable m).comp measurable_prodMk_right
  apply (integrable_const (2 * ∑ i, euclidLen (x i))).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun θ => by
    rw [Real.norm_of_nonneg (projectedWidth_nonneg m x θ)]
    exact projectedWidth_bound m x θ

/-- Half the mean breadth times π, evaluated on the actual finite convex hull.
    This is the intrinsic-volume definition of planar convex semiperimeter. -/
def intrinsicSemiperimeter (m : ℕ) (x : Fin (m+1) → Plane) : ℝ :=
  Real.pi/2 * (∫ θ, projectedWidth m x θ ∂angleLaw)

theorem intrinsicSemiperimeter_nonneg (m : ℕ) (x : Fin (m+1) → Plane) :
    0 ≤ intrinsicSemiperimeter m x := by
  unfold intrinsicSemiperimeter
  exact mul_nonneg (by positivity) (integral_nonneg (projectedWidth_nonneg m x))

theorem intrinsicSemiperimeter_meas (m : ℕ) : Measurable (intrinsicSemiperimeter m) := by
  letI := angle_probability
  have hm : Measurable (fun p : (Fin (m+1) → Plane) × Angle => projectedWidth m p.1 p.2) :=
    (projectedWidth_measurable m).comp measurable_swap
  exact measurable_const.mul hm.stronglyMeasurable.integral_prod_right'.measurable

#print axioms projected_convex_hull
#print axioms projectedWidth_measurable
#print axioms projectedWidth_integrable
#print axioms intrinsicSemiperimeter_meas



theorem abs_cos_period :
    (∫ t in -Real.pi/2..3*Real.pi/2, |Real.cos t|) = 4 := by
  have h12 : (∫ t in -Real.pi/2..Real.pi/2, |Real.cos t|) =
      (∫ t in -Real.pi/2..Real.pi/2, Real.cos t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi/2 ≤ Real.pi/2)] at ht
    change |Real.cos t| = Real.cos t
    exact abs_of_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht.1]) ht.2)
  have h23 : (∫ t in Real.pi/2..3*Real.pi/2, |Real.cos t|) =
      (∫ t in Real.pi/2..3*Real.pi/2, -Real.cos t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith [Real.pi_pos] : Real.pi/2 ≤ 3*Real.pi/2)] at ht
    change |Real.cos t| = -Real.cos t
    exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
  have hi : Continuous (fun t : ℝ => |Real.cos t|) := Real.continuous_cos.abs
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable _ _) (hi.intervalIntegrable _ _),h12,h23,
    intervalIntegral.integral_neg,integral_cos,integral_cos,
    show -Real.pi/2 = -(Real.pi/2) by ring,
    show 3*Real.pi/2 = Real.pi/2+Real.pi by ring,
    Real.sin_neg,Real.sin_add_pi,Real.sin_pi_div_two]
  norm_num

theorem angular_abs_cos : (∫ θ : Angle, |Real.Angle.cos θ| ∂angleLaw) = 2/Real.pi := by
  have hc : Continuous (fun θ : Angle => Real.Angle.cos θ) := Real.Angle.continuous_cos
  have hm : Measurable (fun θ : Angle => |Real.Angle.cos θ|) := hc.abs.measurable
  have hp := AddCircle.measurePreserving_mk (2*Real.pi) (-Real.pi/2)
  have he : Measure.map (fun t : ℝ => (t : Angle))
      (volume.restrict (Ioc (-Real.pi/2) (3*Real.pi/2))) = volume := by
    have he0 := hp.map_eq
    rw [show -Real.pi/2+2*Real.pi = 3*Real.pi/2 by ring] at he0
    exact he0
  have h : (∫ θ : Angle, |Real.Angle.cos θ|) = 4 := by
    rw [← he, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
    change (∫ t in Ioc (-Real.pi/2) (3*Real.pi/2), |Real.cos t|) = 4
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi/2 ≤ 3*Real.pi/2),abs_cos_period]
  rw [angleLaw,integral_smul_measure,h,ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(2*Real.pi))]
  rw [smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

theorem angular_abs_cos_translate (φ : Angle) :
    (∫ θ : Angle, |Real.Angle.cos (θ+φ)| ∂angleLaw) = 2/Real.pi := by
  have hc : Continuous (fun θ : Angle => Real.Angle.cos θ) := Real.Angle.continuous_cos
  have hm : Measurable (fun θ : Angle => |Real.Angle.cos θ|) := hc.abs.measurable
  rw [← integral_map (by fun_prop : Measurable (fun θ : Angle => θ+φ)).aemeasurable hm.aestronglyMeasurable,
    angle_translation,angular_abs_cos]

theorem proj_integrable_abs (p : Plane) : Integrable (fun θ => |proj θ p|) angleLaw := by
  letI := angle_probability
  have hm0 : Measurable (fun θ : Angle => proj θ p) := proj_joint.measurable.comp measurable_prodMk_right
  have hm : Measurable (fun θ => |proj θ p|) := continuous_abs.measurable.comp hm0
  apply (integrable_const (euclidLen p)).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun θ => by
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact abs_proj_le θ p

theorem angular_abs_projection (p : Plane) :
    (∫ θ, |proj θ p| ∂angleLaw) = 2/Real.pi * euclidLen p := by
  let z : ℂ := ⟨p.1,p.2⟩
  let φ : Angle := ((-z.arg : ℝ) : Angle)
  have hz : ‖z‖ = euclidLen p := by rw [Complex.norm_def]; dsimp [z,euclidLen,sqNorm,Complex.normSq]; ring_nf
  have hc := Complex.norm_mul_cos_arg z
  have hs := Complex.norm_mul_sin_arg z
  change ‖z‖ * Real.cos z.arg = p.1 at hc
  change ‖z‖ * Real.sin z.arg = p.2 at hs
  have he (θ : Angle) : |proj θ p| = euclidLen p * |Real.Angle.cos (θ+φ)| := by
    have hp : proj θ p = ‖z‖ * Real.Angle.cos (θ+φ) := by
      unfold proj
      change _ = ‖z‖ * Real.Angle.cos ((show Real.Angle from θ) + ((-z.arg : ℝ) : Real.Angle))
      rw [Real.Angle.cos_add,Real.Angle.cos_coe,Real.Angle.sin_coe,Real.cos_neg,Real.sin_neg,← hc,← hs]
      ring
    rw [hp,hz,abs_mul,abs_of_nonneg (show 0 ≤ euclidLen p from Real.sqrt_nonneg _)]
  simp_rw [he]
  rw [integral_const_mul,angular_abs_cos_translate]
  ring

theorem proj_sub (θ : Angle) (p q : Plane) : proj θ (p-q) = proj θ p - proj θ q := by
  exact (projLinear θ).map_sub p q

theorem proj_path_variation (n : ℕ) (p : ℕ → Plane) (θ : Angle)
    (hm : ∀ i < n, proj θ (p i) ≤ proj θ (p (i+1))) :
    ∑ i ∈ Finset.range n, |proj θ (p (i+1)-p i)| = proj θ (p n) - proj θ (p 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih (fun i hi => hm i (by omega)),proj_sub,
      abs_of_nonneg (sub_nonneg.mpr (hm n (by omega)))]
    ring

theorem proj_path_variation_reverse (n : ℕ) (p : ℕ → Plane) (θ : Angle)
    (hm : ∀ i < n, proj θ (p (i+1)) ≤ proj θ (p i)) :
    ∑ i ∈ Finset.range n, |proj θ (p (i+1)-p i)| = proj θ (p 0) - proj θ (p n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih (fun i hi => hm i (by omega)),proj_sub,
      abs_of_nonpos (sub_nonpos.mpr (hm n (by omega)))]
    ring

/-- A finite polygonal boundary sweep is a combinatorial certificate:
    its directed edge multiset is partitioned, for each direction, into
    two chains between the extreme projections, one going up and the
    other going down. The multiset condition is expressed by equality of
    sums of arbitrary test functions, not by the desired perimeter formula. -/
def IsBoundarySweep (m N : ℕ) (x : Fin (m+1) → Plane) (edges : Fin N → Plane) : Prop :=
  ∀ θ : Angle, ∃ n k : ℕ, ∃ a b : ℕ → Plane,
    (proj θ (a 0) = minimum m (fun i => proj θ (x i))) ∧
    (proj θ (a n) = maximum m (fun i => proj θ (x i))) ∧
    (proj θ (b 0) = maximum m (fun i => proj θ (x i))) ∧
    (proj θ (b k) = minimum m (fun i => proj θ (x i))) ∧
    (∀ i < n, proj θ (a i) ≤ proj θ (a (i+1))) ∧
    (∀ i < k, proj θ (b (i+1)) ≤ proj θ (b i)) ∧
    (∀ f : Plane → ℝ, (∑ i, f (edges i)) =
      (∑ i ∈ Finset.range n, f (a (i+1)-a i)) +
      (∑ i ∈ Finset.range k, f (b (i+1)-b i)))

theorem projected_boundary_variation (m N : ℕ) (x : Fin (m+1) → Plane) (edges : Fin N → Plane)
    (h : IsBoundarySweep m N x edges) (θ : Angle) :
    (∑ i, |proj θ (edges i)|) = 2 * projectedWidth m x θ := by
  obtain ⟨n,k,a,b,h1,h2,h3,h4,ha,hb,he⟩ := h θ
  rw [he (fun p => |proj θ p|),proj_path_variation n a θ ha,proj_path_variation_reverse k b θ hb,
    h1,h2,h3,h4,projectedWidth]
  ring

theorem cauchy_for_boundary_sweep (m N : ℕ) (x : Fin (m+1) → Plane) (edges : Fin N → Plane)
    (h : IsBoundarySweep m N x edges) :
    (∑ i, euclidLen (edges i))/2 = intrinsicSemiperimeter m x := by
  have h1 :
      (∫ θ, ∑ i, |proj θ (edges i)| ∂angleLaw)
        = 2 * (∫ θ, projectedWidth m x θ ∂angleLaw) := by
    simp_rw [projected_boundary_variation m N x edges h,integral_const_mul]
  first
  | rw [integral_finsetSum _ (fun i _ => proj_integrable_abs (edges i))] at h1
  | rw [integral_finset_sum _ (fun i _ => proj_integrable_abs (edges i))] at h1
  simp_rw [angular_abs_projection] at h1
  rw [← Finset.mul_sum] at h1
  unfold intrinsicSemiperimeter
  field_simp [Real.pi_ne_zero] at h1 ⊢
  nlinarith

#print axioms angular_abs_projection
#print axioms projected_boundary_variation
#print axioms cauchy_for_boundary_sweep



theorem projectedWidth_pair (m : ℕ) (x : Fin (m+1) → Plane) (p q : Plane)
    (hc : ∀ i, x i = p ∨ x i = q) (hp : p ∈ range x) (hq : q ∈ range x) (θ : Angle) :
    projectedWidth m x θ = |proj θ (p-q)| := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  have hmax : maximum m (fun i => proj θ (x i)) = max (proj θ p) (proj θ q) := by
    apply le_antisymm
    · apply (max_le m _ _).mpr
      intro k
      rcases hc k with hk|hk
      · rw [hk]; exact le_max_left _ _
      · rw [hk]; exact le_max_right _ _
    · apply max_le_iff.mpr
      constructor
      · rw [← hi]; exact (max_le m (fun i => proj θ (x i)) _).mp le_rfl i
      · rw [← hj]; exact (max_le m (fun i => proj θ (x i)) _).mp le_rfl j
  have hmin : minimum m (fun i => proj θ (x i)) = min (proj θ p) (proj θ q) := by
    apply le_antisymm
    · apply le_min_iff.mpr
      constructor
      · rw [← hi]; exact (le_min m (fun i => proj θ (x i)) _).mp le_rfl i
      · rw [← hj]; exact (le_min m (fun i => proj θ (x i)) _).mp le_rfl j
    · apply (le_min m _ _).mpr
      intro k
      rcases hc k with hk|hk
      · rw [hk]; exact min_le_left _ _
      · rw [hk]; exact min_le_right _ _
  unfold projectedWidth
  rw [hmax,hmin,proj_sub]
  rcases le_total (proj θ p) (proj θ q) with h|h
  · rw [max_eq_right h,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]

theorem semiperimeter_segment (m : ℕ) (x : Fin (m+1) → Plane) (p q : Plane)
    (hc : ∀ i, x i = p ∨ x i = q) (hp : p ∈ range x) (hq : q ∈ range x) :
    intrinsicSemiperimeter m x = euclidLen (p-q) := by
  unfold intrinsicSemiperimeter
  simp_rw [projectedWidth_pair m x p q hc hp hq,angular_abs_projection]
  field_simp [Real.pi_ne_zero]

theorem semiperimeter_point (m : ℕ) (p : Plane) :
    intrinsicSemiperimeter m (fun _ => p) = 0 := by
  rw [semiperimeter_segment m _ p p (fun _ => Or.inl rfl) ⟨(0 : Fin (m+1)),rfl⟩ ⟨(0 : Fin (m+1)),rfl⟩,sub_self]
  simp [euclidLen,sqNorm]

def rotate (φ : Angle) (p : Plane) : Plane :=
  (Real.Angle.cos φ * p.1 + Real.Angle.sin φ * p.2,
   -Real.Angle.sin φ * p.1 + Real.Angle.cos φ * p.2)

theorem proj_rotate (θ φ : Angle) (p : Plane) :
    proj θ (rotate φ p) = proj (θ+φ) p := by
  unfold proj rotate
  change _ = Real.Angle.cos ((show Real.Angle from θ)+(show Real.Angle from φ))*p.1+
      Real.Angle.sin ((show Real.Angle from θ)+(show Real.Angle from φ))*p.2
  rw [Real.Angle.cos_add,Real.Angle.sin_add]
  ring

theorem semiperimeter_rotate (m : ℕ) (x : Fin (m+1) → Plane) (φ : Angle) :
    intrinsicSemiperimeter m (fun i => rotate φ (x i)) = intrinsicSemiperimeter m x := by
  have he (θ : Angle) : projectedWidth m (fun i => rotate φ (x i)) θ = projectedWidth m x (θ+φ) := by
    unfold projectedWidth
    simp_rw [proj_rotate]
  unfold intrinsicSemiperimeter
  simp_rw [he]
  have hm : Measurable (projectedWidth m x) := (projectedWidth_measurable m).comp measurable_prodMk_right
  rw [← integral_map (by fun_prop : Measurable (fun θ : Angle => θ+φ)).aemeasurable hm.aestronglyMeasurable,angle_translation]

theorem max_add_const (m : ℕ) (f : Fin (m+1) → ℝ) (a : ℝ) :
    maximum m (fun i => f i+a) = maximum m f+a := by
  apply le_antisymm
  · apply (max_le m _ _).mpr
    intro i; linarith [(max_le m f _).mp le_rfl i]
  · obtain ⟨i,hi⟩ := maximum_attained m f
    rw [← hi]
    exact (max_le m (fun j => f j+a) _).mp le_rfl i

theorem min_add_const (m : ℕ) (f : Fin (m+1) → ℝ) (a : ℝ) :
    minimum m (fun i => f i+a) = minimum m f+a := by
  apply le_antisymm
  · obtain ⟨i,hi⟩ := minimum_attained m f
    rw [← hi]
    exact (le_min m (fun j => f j+a) _).mp le_rfl i
  · apply (le_min m _ _).mpr
    intro i; linarith [(le_min m f _).mp le_rfl i]

theorem max_mul_nonneg (m : ℕ) (f : Fin (m+1) → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    maximum m (fun i => a*f i) = a*maximum m f := by
  apply le_antisymm
  · apply (max_le m _ _).mpr
    exact fun i => mul_le_mul_of_nonneg_left ((max_le m f _).mp le_rfl i) ha
  · obtain ⟨i,hi⟩ := maximum_attained m f
    rw [← hi]
    exact (max_le m (fun j => a*f j) _).mp le_rfl i

theorem min_mul_nonneg (m : ℕ) (f : Fin (m+1) → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    minimum m (fun i => a*f i) = a*minimum m f := by
  apply le_antisymm
  · obtain ⟨i,hi⟩ := minimum_attained m f
    rw [← hi]
    exact (le_min m (fun j => a*f j) _).mp le_rfl i
  · apply (le_min m _ _).mpr
    exact fun i => mul_le_mul_of_nonneg_left ((le_min m f _).mp le_rfl i) ha

theorem semiperimeter_translate (m : ℕ) (x : Fin (m+1) → Plane) (p : Plane) :
    intrinsicSemiperimeter m (fun i => x i+p) = intrinsicSemiperimeter m x := by
  have he (θ : Angle) : projectedWidth m (fun i => x i+p) θ = projectedWidth m x θ := by
    unfold projectedWidth
    have hp (i : Fin (m+1)) : proj θ (x i+p) = proj θ (x i)+proj θ p := (projLinear θ).map_add _ _
    simp_rw [hp,max_add_const,min_add_const]
    ring
  simp [intrinsicSemiperimeter,he]

theorem semiperimeter_scale (m : ℕ) (x : Fin (m+1) → Plane) (c : ℝ) (hc : 0 ≤ c) :
    intrinsicSemiperimeter m (fun i => c • x i) = c*intrinsicSemiperimeter m x := by
  have he (θ : Angle) : projectedWidth m (fun i => c • x i) θ = c*projectedWidth m x θ := by
    unfold projectedWidth
    have hp (i : Fin (m+1)) : proj θ (c • x i) = c*proj θ (x i) := (projLinear θ).map_smul _ _
    simp_rw [hp,max_mul_nonneg m _ c hc,min_mul_nonneg m _ c hc]
    ring
  unfold intrinsicSemiperimeter
  simp_rw [he]
  rw [integral_const_mul]
  ring

#print axioms semiperimeter_segment
#print axioms semiperimeter_point
#print axioms semiperimeter_rotate
#print axioms semiperimeter_translate
#print axioms semiperimeter_scale

end HullGeometry
