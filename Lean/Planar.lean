import AngularMoments
import Targets
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology
noncomputable section
namespace PlanarTarget
set_option maxHeartbeats 1000000


abbrev Plane := ℝ × ℝ

def proj (a b : ℝ) : Plane → ℝ := fun p => a*p.1+b*p.2

theorem proj_measurable (a b : ℝ) : Measurable (proj a b) := by unfold proj; fun_prop

theorem projections_determine (μ ν : Measure Plane) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b : ℝ, Measure.map (proj a b) μ = Measure.map (proj a b) ν) : μ = ν := by
  apply Measure.ext_of_charFunDual
  funext T
  have he : (T : Plane → ℝ) = proj (T (1,0)) (T (0,1)) := by
    funext p
    have hp : p = p.1 • ((1,0) : Plane) + p.2 • ((0,1) : Plane) := by
      ext <;> simp
    calc T p = T (p.1 • ((1,0) : Plane) + p.2 • ((0,1) : Plane)) := congrArg T hp
      _ = _ := by rw [map_add, map_smul, map_smul]
                  change p.1 * T (1,0) + p.2 * T (0,1) = T (1,0) * p.1 + T (0,1) * p.2
                  ring
  rw [charFunDual_apply, charFunDual_apply, he]
  have hh := congrArg (fun m : Measure ℝ => ∫ x, Complex.exp ((x : ℂ)*Complex.I) ∂m) (h (T (1,0)) (T (0,1)))
  simpa only [integral_map (proj_measurable _ _).aemeasurable (by fun_prop : StronglyMeasurable (fun x : ℝ => Complex.exp ((x : ℂ)*Complex.I))).aestronglyMeasurable] using hh

def angleJ : Set ℝ := Ioo (-(Real.pi/2)) (Real.pi/2)

theorem rational_mass (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (∫⁻ w : ℝ, ENNReal.ofReal (1/(A+B*w^2))) = ENNReal.ofReal (Real.pi/Real.sqrt (A*B)) := by
  let k := Real.sqrt (B/A)
  have hk : 0 < k := Real.sqrt_pos.2 (div_pos hB hA)
  have hk2 : k^2 = B/A := Real.sq_sqrt (div_nonneg hB.le hA.le)
  have hden : A*k = Real.sqrt (A*B) := by
    have h1 : (A*k)^2 = A*B := by
      calc (A*k)^2 = A^2*k^2 := by ring
        _ = A*B := by rw [hk2]; field_simp
    have h2 := Real.sq_sqrt (mul_nonneg hA.le hB.le)
    nlinarith [mul_pos hA hk, Real.sqrt_nonneg (A*B)]
  let f : ℝ → ℝ := fun w => Real.arctan (k*w)
  let d : ℝ → ℝ := fun w => k/(1+(k*w)^2)
  have hd : ∀ w : ℝ, HasDerivAt f (d w) w := by
    intro w
    have h := (Real.hasDerivAt_arctan (k*w)).comp w ((hasDerivAt_id w).const_mul k)
    convert h using 1
    simp [d]; ring
  have hinj : Injective f := by
    intro x y h
    have hh := congrArg Real.tan h
    change Real.tan (Real.arctan (k*x)) = Real.tan (Real.arctan (k*y)) at hh
    rw [Real.tan_arctan,Real.tan_arctan] at hh
    exact mul_left_cancel₀ hk.ne' hh
  have him : f '' univ = angleJ := by
    ext x
    constructor
    · rintro ⟨w,_,rfl⟩
      exact ⟨Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _⟩
    · intro hx
      refine ⟨Real.tan x/k,mem_univ _,?_⟩
      change Real.arctan (k*(Real.tan x/k)) = x
      rw [show k*(Real.tan x/k) = Real.tan x by field_simp,Real.arctan_tan hx.1 hx.2]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) MeasurableSet.univ
    (fun w _ => (hd w).hasDerivWithinAt) hinj.injOn (fun _ => (ENNReal.ofReal (1/(A*k))))
  rw [him, Measure.restrict_univ, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    angleJ, Real.volume_Ioo] at h
  have hleft : ENNReal.ofReal (1/(A*k)) * ENNReal.ofReal (Real.pi/2 - -(Real.pi/2)) = ENNReal.ofReal (Real.pi/Real.sqrt (A*B)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← hden]
    congr 1
    ring
  rw [hleft] at h
  rw [h]
  apply lintegral_congr
  intro w
  have hdp : 0 ≤ d w := by dsimp [d]; positivity
  rw [abs_of_nonneg hdp, ← ENNReal.ofReal_mul hdp]
  congr 1
  dsimp [d]
  have hk3 : A*k^2 = B := by rw [hk2]; field_simp
  have he : A*(1+(k*w)^2) = A+B*w^2 := by linear_combination w^2*hk3
  rw [← he]
  have hn : 1+(k*w)^2 ≠ 0 := by positivity
  field_simp


theorem chord_mass (R A k : ℝ) (hR : 0 < R) (hA : 0 < A) (hB : 0 < A+k*R^2) :
    (∫⁻ y in Ioo (-R) R, ENNReal.ofReal (1/((A+k*y^2)*Real.sqrt (R^2-y^2)))) =
      ENNReal.ofReal (Real.pi / Real.sqrt (A*(A+k*R^2))) := by
  let f : ℝ → ℝ := fun w => R*Real.sin (Real.arctan w)
  let d : ℝ → ℝ := fun w => R*Real.cos (Real.arctan w)/(1+w^2)
  have hd : ∀ w : ℝ, HasDerivAt f (d w) w := by
    intro w
    have h := ((Real.hasDerivAt_sin (Real.arctan w)).comp w (Real.hasDerivAt_arctan w)).const_mul R
    convert h using 1
    dsimp [d]; ring
  have hmem : ∀ w : ℝ, Real.arctan w ∈ Icc (-(Real.pi/2)) (Real.pi/2) := fun w =>
    ⟨(Real.neg_pi_div_two_lt_arctan w).le,(Real.arctan_lt_pi_div_two w).le⟩
  have hinj : Injective f := by
    intro u v h
    have hh : Real.sin (Real.arctan u) = Real.sin (Real.arctan v) := mul_left_cancel₀ hR.ne' h
    have h' := Real.strictMonoOn_sin.injOn (hmem u) (hmem v) hh
    simpa only [Real.tan_arctan] using congrArg Real.tan h'
  have him : f '' univ = Ioo (-R) R := by
    ext y
    constructor
    · rintro ⟨w,_,rfl⟩
      have hl := Real.strictMonoOn_sin (show -(Real.pi/2) ∈ Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith [Real.pi_pos]) (hmem w) (Real.neg_pi_div_two_lt_arctan w)
      have hr := Real.strictMonoOn_sin (hmem w) (show Real.pi/2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith [Real.pi_pos]) (Real.arctan_lt_pi_div_two w)
      rw [Real.sin_neg,Real.sin_pi_div_two] at hl
      rw [Real.sin_pi_div_two] at hr
      exact ⟨by simpa [f] using mul_lt_mul_of_pos_left hl hR, by simpa [f] using mul_lt_mul_of_pos_left hr hR⟩
    · intro hy
      have hl : -1 < y/R := by apply (lt_div_iff₀ hR).2; linarith [hy.1]
      have hr : y/R < 1 := by apply (div_lt_iff₀ hR).2; linarith [hy.2]
      have h1 := Real.neg_pi_div_two_lt_arcsin.mpr hl
      have h2 := Real.arcsin_lt_pi_div_two.mpr hr
      refine ⟨Real.tan (Real.arcsin (y/R)),mem_univ _,?_⟩
      dsimp [f]
      rw [Real.arctan_tan h1 h2,Real.sin_arcsin hl.le hr.le]
      field_simp
  rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ (fun w _ => (hd w).hasDerivWithinAt) hinj.injOn,
    Measure.restrict_univ, ← rational_mass A (A+k*R^2) hA hB]
  apply lintegral_congr
  intro w
  have hc : 0 < Real.cos (Real.arctan w) := Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan w,Real.arctan_lt_pi_div_two w⟩
  have hdp : 0 ≤ d w := by dsimp [d]; positivity
  rw [abs_of_nonneg hdp, ← ENNReal.ofReal_mul hdp]
  congr 1
  have hsq : R^2-(f w)^2 = (R*Real.cos (Real.arctan w))^2 := by
    dsimp [f]
    linear_combination -R^2 * Real.sin_sq_add_cos_sq (Real.arctan w)
  rw [hsq, Real.sqrt_sq_eq_abs, abs_of_pos (mul_pos hR hc)]
  have hf2 : (f w)^2 = R^2*w^2/(1+w^2) := by
    dsimp [f]
    rw [Real.sin_arctan, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hf2]
  dsimp [d]
  have hn : 1+w^2 ≠ 0 := by positivity
  have hden : A+k*(R^2*w^2/(1+w^2)) = (A+(A+k*R^2)*w^2)/(1+w^2) := by field_simp; ring
  rw [hden]
  have hnum : A+(A+k*R^2)*w^2 ≠ 0 := by positivity
  field_simp


def sqNorm (p : Plane) : ℝ := p.1^2+p.2^2

def diskDensity (C k L : ℝ) (p : Plane) : ENNReal :=
  if sqNorm p < L^2 then ENNReal.ofReal (Real.sqrt (C+k*L^2)/(Real.pi*(C+k*sqNorm p)*Real.sqrt (L^2-sqNorm p))) else 0

def lineDensity (C k L : ℝ) (x : ℝ) : ENNReal :=
  if x ∈ Ioo (-L) L then ENNReal.ofReal (1/Real.sqrt (C+k*x^2)) else 0

def diskLaw (C k L : ℝ) : Measure Plane := (volume.prod (volume : Measure ℝ)).withDensity (diskDensity C k L)
def lineLaw (C k L : ℝ) : Measure ℝ := volume.withDensity (lineDensity C k L)

theorem measurable_diskDensity (C k L : ℝ) : Measurable (diskDensity C k L) := by
  unfold diskDensity sqNorm
  apply Measurable.ite
  · exact measurableSet_lt (by fun_prop) measurable_const
  · fun_prop
  · exact measurable_const

theorem measurable_lineDensity (C k L : ℝ) : Measurable (lineDensity C k L) := by
  unfold lineDensity
  apply Measurable.ite measurableSet_Ioo
  · fun_prop
  · exact measurable_const

theorem denom_pos (C k L x : ℝ) (hC : 0 < C) (hB : 0 < C+k*L^2) (hx : x^2 < L^2) : 0 < C+k*x^2 := by
  by_cases hk : 0 ≤ k
  · nlinarith [mul_nonneg hk (sq_nonneg x)]
  · have := mul_pos_of_neg_of_neg (lt_of_not_ge hk) (sub_neg.mpr hx)
    nlinarith

theorem disk_slice (C k L x : ℝ) (hC : 0 < C) (hB : 0 < C+k*L^2) (hL : 0 < L) :
    (∫⁻ y : ℝ, diskDensity C k L (x,y)) = lineDensity C k L x := by
  by_cases hx : x ∈ Ioo (-L) L
  · have hx2 : x^2 < L^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (by linarith [hx.1] : 0 < L+x)]
    let R := Real.sqrt (L^2-x^2)
    let A := C+k*x^2
    have hR : 0 < R := Real.sqrt_pos.2 (sub_pos.mpr hx2)
    have hR2 : R^2 = L^2-x^2 := Real.sq_sqrt (sub_nonneg.mpr hx2.le)
    have hA : 0 < A := denom_pos C k L x hC hB hx2
    have hAB : A+k*R^2 = C+k*L^2 := by dsimp [A]; rw [hR2]; ring
    have hABp : 0 < A+k*R^2 := hAB ▸ hB
    let g : ℝ → ENNReal := fun y => ENNReal.ofReal (1/((A+k*y^2)*Real.sqrt (R^2-y^2)))
    have hg : Measurable g := by dsimp [g]; fun_prop
    have he : ∀ y : ℝ, diskDensity C k L (x,y) = (Ioo (-R) R).indicator (fun y => ENNReal.ofReal (Real.sqrt (C+k*L^2)/Real.pi)*g y) y := by
      intro y
      have hs : sqNorm (x,y) < L^2 ↔ y ∈ Ioo (-R) R := by
        change x^2+y^2 < L^2 ↔ _
        constructor
        · intro H
          constructor
          · by_contra! hh; nlinarith [mul_nonneg (show 0 ≤ -R-y by linarith) (show 0 ≤ R-y by linarith)]
          · by_contra! hh; nlinarith [mul_nonneg (show 0 ≤ y-R by linarith) (show 0 ≤ y+R by linarith)]
        · intro H
          nlinarith [mul_pos (sub_pos.mpr H.2) (by linarith [H.1] : 0 < R+y)]
      by_cases hy : y ∈ Ioo (-R) R
      · rw [diskDensity, if_pos (hs.mpr hy),indicator_of_mem hy, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        change Real.sqrt (C+k*L^2)/(Real.pi*(C+k*(x^2+y^2))*Real.sqrt (L^2-(x^2+y^2))) = _
        dsimp [g,A]
        rw [hR2]
        have h1 : L^2-(x^2+y^2)=L^2-x^2-y^2 := by ring
        have h2 : C+k*(x^2+y^2)=C+k*x^2+k*y^2 := by ring
        rw [h1,h2, div_mul_div_comm, mul_one]
        congr 1
        ring
      · rw [diskDensity, if_neg (mt hs.mp hy), indicator_of_notMem hy]
    simp only [he,lintegral_indicator measurableSet_Ioo]
    rw [lintegral_const_mul _ hg, show (∫⁻ y in Ioo (-R) R, g y) = ENNReal.ofReal (Real.pi/Real.sqrt (A*(A+k*R^2))) from chord_mass R A k hR hA hABp]
    rw [lineDensity,if_pos hx,hAB, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.sqrt_mul hA.le]
    have hn : Real.sqrt (C+k*L^2) ≠ 0 := (Real.sqrt_pos.2 hB).ne'
    field_simp
    change 1 = Real.sqrt A / Real.sqrt A
    exact (div_self (Real.sqrt_pos.2 hA).ne').symm
  · have hx2 : L^2 ≤ x^2 := by
      by_contra! h
      apply hx
      constructor
      · by_contra! H; nlinarith [mul_nonneg (show 0 ≤ -L-x by linarith) (show 0 ≤ L-x by linarith)]
      · by_contra! H; nlinarith [mul_nonneg (show 0 ≤ x-L by linarith) (show 0 ≤ x+L by linarith)]
    have he : ∀ y : ℝ, diskDensity C k L (x,y) = 0 := by
      intro y
      rw [diskDensity,if_neg]
      change ¬ x^2+y^2 < L^2
      nlinarith [sq_nonneg y]
    simp [he,lineDensity,hx]


theorem disk_fst_map (C k L : ℝ) (hC : 0 < C) (hB : 0 < C+k*L^2) (hL : 0 < L) :
    Measure.map Prod.fst (diskLaw C k L) = lineLaw C k L := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_fst hs, diskLaw, lineLaw, withDensity_apply _ (measurable_fst hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_fst hs), ← lintegral_indicator hs]
  rw [lintegral_prod _ ((measurable_diskDensity C k L).indicator (measurable_fst hs)).aemeasurable]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    have he : ∀ y : ℝ, (Prod.fst ⁻¹' s).indicator (diskDensity C k L) (x,y) = diskDensity C k L (x,y) := fun y => indicator_of_mem (show (x,y) ∈ Prod.fst ⁻¹' s from hx) _
    simp only [he]
    exact disk_slice C k L x hC hB hL
  · rw [indicator_of_notMem hx]
    have he : ∀ y : ℝ, (Prod.fst ⁻¹' s).indicator (diskDensity C k L) (x,y) = 0 := fun y => indicator_of_notMem (show (x,y) ∉ Prod.fst ⁻¹' s from hx) _
    simp [he]

theorem disk_probability (C k L : ℝ) (hC : 0 < C) (hB : 0 < C+k*L^2) (hL : 0 < L)
    (h : ∫ x in -L..L, 1/Real.sqrt (C+k*x^2) = 1) : IsProbabilityMeasure (diskLaw C k L) := by
  constructor
  have hmap := congrArg (fun m : Measure ℝ => m univ) (disk_fst_map C k L hC hB hL)
  change (Measure.map Prod.fst (diskLaw C k L)) univ = (lineLaw C k L) univ at hmap
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,lineLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hmap
  rw [hmap]
  have he : lineDensity C k L = (Ioo (-L) L).indicator (fun x => ENNReal.ofReal (1/Real.sqrt (C+k*x^2))) := by
    funext x
    by_cases hx : x ∈ Ioo (-L) L <;> simp [lineDensity,hx]
  rw [he,lintegral_indicator measurableSet_Ioo]
  have hcont : ContinuousOn (fun x : ℝ => 1/Real.sqrt (C+k*x^2)) (Icc (-L) L) := by
    apply continuousOn_const.div (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))).continuousOn
    intro x hx
    change Real.sqrt (C+k*x^2) ≠ 0
    have hx2 : x^2 ≤ L^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1] : 0 ≤ L+x)]
    have hp : 0 < C+k*x^2 := by
      by_cases hk : 0 ≤ k
      · nlinarith [mul_nonneg hk (sq_nonneg x)]
      · nlinarith [mul_nonneg (neg_nonneg.mpr (le_of_not_ge hk)) (sub_nonneg.mpr hx2)]
    exact (Real.sqrt_pos.2 hp).ne'
  have hint : IntegrableOn (fun x : ℝ => 1/Real.sqrt (C+k*x^2)) (Ioo (-L) L) :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun x => by positivity))]
  have hh : (∫ x in Ioo (-L) L, 1/Real.sqrt (C+k*x^2)) = 1 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -L ≤ L), h]
  rw [hh,ENNReal.ofReal_one]


def rot (a b : ℝ) : Plane →L[ℝ] Plane :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
  ((-b) • ContinuousLinearMap.fst ℝ ℝ ℝ + a • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem rot_apply (a b : ℝ) (p : Plane) : rot a b p = (a*p.1+b*p.2,-b*p.1+a*p.2) := by rfl

theorem sqNorm_rot (a b : ℝ) (h : a^2+b^2=1) (p : Plane) : sqNorm (rot a b p) = sqNorm p := by
  rw [rot_apply,sqNorm,sqNorm]
  dsimp
  linear_combination (p.1^2+p.2^2)*h

theorem rot_inverse (a b : ℝ) (h : a^2+b^2=1) (p : Plane) : rot a (-b) (rot a b p) = p := by
  rw [rot_apply,rot_apply]
  apply Prod.ext <;> dsimp
  · linear_combination p.1*h
  · linear_combination p.2*h

theorem rot_det (a b : ℝ) (h : a^2+b^2=1) : (rot a b).det = 1 := by
  change LinearMap.det (rot a b).toLinearMap = 1
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, rot_apply, Module.Basis.finTwoProd]
  nlinarith

theorem radial_rotation (d : Plane → ENNReal) (_hd : Measurable d) (a b : ℝ) (h : a^2+b^2=1)
    (hr : ∀ p, d (rot a b p) = d p) :
    Measure.map (rot a b) ((volume.prod (volume : Measure ℝ)).withDensity d) = (volume.prod (volume : Measure ℝ)).withDensity d := by
  let V : Measure Plane := volume.prod volume
  have hi : Injective (rot a b) := by
    intro p q hp
    have hh := congrArg (rot a (-b)) hp
    simpa only [rot_inverse a b h] using hh
  have hs : (rot a b) '' univ = univ := by
    apply Set.eq_univ_of_univ_subset
    intro p _
    refine ⟨rot a (-b) p,mem_univ _,?_⟩
    have hh : a^2+(-b)^2=1 := by nlinarith
    simpa only [neg_neg] using rot_inverse a (-b) hh p
  apply Measure.ext
  intro s hsmeas
  rw [Measure.map_apply (rot a b).continuous.measurable hsmeas,withDensity_apply _ ((rot a b).continuous.measurable hsmeas), withDensity_apply _ hsmeas,
    ← lintegral_indicator ((rot a b).continuous.measurable hsmeas), ← lintegral_indicator hsmeas]
  have hh := lintegral_image_eq_lintegral_abs_det_fderiv_mul V (s := univ) MeasurableSet.univ
    (fun p _ => (rot a b).hasFDerivAt.hasFDerivWithinAt (x := p)) hi.injOn (s.indicator d)
  rw [hs,Measure.restrict_univ] at hh
  change _ = ∫⁻ x, s.indicator d x ∂V
  rw [hh]
  apply lintegral_congr
  intro p
  rw [rot_det a b h,abs_one,ENNReal.ofReal_one,one_mul]
  by_cases hp : rot a b p ∈ s
  · rw [indicator_of_mem (show p ∈ (rot a b) ⁻¹' s from hp),indicator_of_mem hp,hr]
  · rw [indicator_of_notMem (show p ∉ (rot a b) ⁻¹' s from hp),indicator_of_notMem hp]

def RotationInvariant (μ : Measure Plane) : Prop := ∀ a b : ℝ, a^2+b^2=1 → Measure.map (rot a b) μ = μ

theorem disk_rotation_invariant (C k L : ℝ) : RotationInvariant (diskLaw C k L) := by
  intro a b h
  apply radial_rotation _ (measurable_diskDensity C k L) a b h
  intro p
  unfold diskDensity
  rw [sqNorm_rot a b h]

theorem rotation_unique (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : RotationInvariant μ) (hν : RotationInvariant ν)
    (h : Measure.map Prod.fst μ = Measure.map Prod.fst ν) : μ = ν := by
  apply projections_determine μ ν
  intro a b
  by_cases hz : a^2+b^2=0
  · have ha : a=0 := by nlinarith [sq_nonneg b]
    have hb : b=0 := by nlinarith [sq_nonneg a]
    have he : proj a b = (fun _ : Plane => (0 : ℝ)) := by funext p; simp [proj,ha,hb]
    rw [he,Measure.map_const,Measure.map_const,measure_univ,measure_univ]
  · let r := Real.sqrt (a^2+b^2)
    have hr : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hz))
    have hr2 : r^2=a^2+b^2 := Real.sq_sqrt (by positivity)
    have hu : (a/r)^2+(b/r)^2=1 := by field_simp; nlinarith
    have he : proj a b = (fun x : ℝ => r*x) ∘ Prod.fst ∘ rot (a/r) (b/r) := by
      funext p
      simp [proj,rot_apply,Function.comp_apply]
      field_simp
    rw [he,← Measure.map_map (by fun_prop : Measurable (fun x : ℝ => r*x)) (measurable_fst.comp (rot (a/r) (b/r)).continuous.measurable),
      ← Measure.map_map measurable_fst (rot (a/r) (b/r)).continuous.measurable, hμ _ _ hu,
      ← Measure.map_map (by fun_prop : Measurable (fun x : ℝ => r*x)) (measurable_fst.comp (rot (a/r) (b/r)).continuous.measurable),
      ← Measure.map_map measurable_fst (rot (a/r) (b/r)).continuous.measurable, hν _ _ hu, h]


def Uniform01 : Measure ℝ := volume.restrict (Ioo 0 1)

theorem uniform01_probability : IsProbabilityMeasure Uniform01 := by
  constructor
  rw [Uniform01,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo]
  norm_num

theorem profile_image {q : ℝ → ℝ} {L : ℝ} (hc : Continuous q) (hm : StrictMonoOn q (Icc 0 1))
    (h0 : q 0 = -L) (h1 : q 1 = L) : q '' Ioo 0 1 = Ioo (-L) L := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [← h0,← h1]
    exact ⟨hm (by norm_num) (Ioo_subset_Icc_self hu) hu.1,hm (Ioo_subset_Icc_self hu) (by norm_num) hu.2⟩
  · intro hx
    have hs : x ∈ Icc (q 0) (q 1) := by rw [h0,h1]; exact Ioo_subset_Icc_self hx
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn hs
    refine ⟨u,⟨?_,?_⟩,he⟩
    · apply lt_of_le_of_ne hu.1
      intro H
      rw [← H,h0] at he
      linarith [hx.1]
    · apply lt_of_le_of_ne hu.2
      intro H
      rw [H,h1] at he
      linarith [hx.2]

theorem profile_map_density {q d : ℝ → ℝ} {C k L : ℝ}
    (hc : Continuous q) (hm : StrictMonoOn q (Icc 0 1)) (h0 : q 0 = -L) (h1 : q 1 = L)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt q (d x) x)
    (hp : ∀ x ∈ Ioo (0:ℝ) 1, 0 < d x)
    (hode : ∀ x ∈ Ioo (0:ℝ) 1, (d x)^2 = C+k*(q x)^2) :
    Measure.map q Uniform01 = lineLaw C k L := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hc.measurable hs,Uniform01,lineLaw,withDensity_apply _ hs]
  let g : ℝ → ENNReal := fun y => ENNReal.ofReal (1/Real.sqrt (C+k*y^2))
  have he : lineDensity C k L = (Ioo (-L) L).indicator g := by
    funext x; by_cases hx : x ∈ Ioo (-L) L <;> simp [lineDensity,g,hx]
  rw [he,lintegral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo, inter_comm, ← Measure.restrict_restrict hs, ← lintegral_indicator hs]
  have hh := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo 0 1) measurableSet_Ioo
    (fun x hx => (hd x hx).hasDerivWithinAt) (hm.injOn.mono Ioo_subset_Icc_self) (s.indicator g)
  rw [profile_image hc hm h0 h1] at hh
  rw [hh,← one_mul ((volume.restrict (Ioo (0:ℝ) 1)) (q ⁻¹' s)), ← lintegral_indicator_const (hc.measurable hs)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  by_cases hqs : q u ∈ s
  · rw [indicator_of_mem (show u ∈ q ⁻¹' s from hqs),indicator_of_mem hqs,abs_of_pos (hp u hu)]
    dsimp [g]
    rw [← hode u hu, Real.sqrt_sq_eq_abs, abs_of_pos (hp u hu), ← ENNReal.ofReal_mul (hp u hu).le]
    rw [show d u*(1/d u)=1 by field_simp [(hp u hu).ne'],ENNReal.ofReal_one]
  · rw [indicator_of_notMem (show u ∉ q ⁻¹' s from hqs),indicator_of_notMem hqs,mul_zero]

#print axioms profile_map_density

#print axioms uniform01_probability
#print axioms profile_image


theorem disk_ae_support (C k L : ℝ) : ∀ᵐ p ∂diskLaw C k L, sqNorm p < L^2 := by
  have hm : MeasurableSet {p : Plane | ¬ sqNorm p < L^2} := (measurableSet_lt (show Measurable sqNorm by unfold sqNorm; fun_prop) measurable_const).compl
  rw [ae_iff,diskLaw,withDensity_apply _ hm]
  have h : (∫⁻ p in {p : Plane | ¬ sqNorm p < L^2}, diskDensity C k L p ∂(volume.prod volume)) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem hm] with p hp
    exact if_neg hp
  exact h

theorem disk_second_moment (C k L : ℝ) [IsProbabilityMeasure (diskLaw C k L)] : Integrable sqNorm (diskLaw C k L) := by
  apply Integrable.of_bound (show Continuous sqNorm by unfold sqNorm; fun_prop).aestronglyMeasurable (L^2)
  filter_upwards [disk_ae_support C k L] with p hp
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold sqNorm; positivity)]
  exact hp.le

theorem disk_exists_unique (C k L : ℝ) (hC : 0 < C) (hB : 0 < C+k*L^2) (hL : 0 < L)
    (h : ∫ x in -L..L, 1/Real.sqrt (C+k*x^2) = 1) :
    ∃! μ : Measure Plane, IsProbabilityMeasure μ ∧ RotationInvariant μ ∧ Measure.map Prod.fst μ = lineLaw C k L ∧ Integrable sqNorm μ := by
  letI hprob := disk_probability C k L hC hB hL h
  refine ⟨diskLaw C k L, ⟨inferInstance,disk_rotation_invariant C k L,disk_fst_map C k L hC hB hL,disk_second_moment C k L⟩,?_⟩
  intro ν hν
  letI hνprob : IsProbabilityMeasure ν := hν.1
  exact rotation_unique ν (diskLaw C k L) hν.2.1 (disk_rotation_invariant C k L) (hν.2.2.1.trans (disk_fst_map C k L hC hB hL).symm)

theorem profile_exists_unique {q d : ℝ → ℝ} {C k L : ℝ}
    (hC : 0 < C) (hB : 0 < C+k*L^2) (hL : 0 < L)
    (hc : Continuous q) (hm : StrictMonoOn q (Icc 0 1)) (h0 : q 0 = -L) (h1 : q 1 = L)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt q (d x) x)
    (hp : ∀ x ∈ Ioo (0:ℝ) 1, 0 < d x)
    (hode : ∀ x ∈ Ioo (0:ℝ) 1, (d x)^2 = C+k*(q x)^2)
    (hn : ∫ x in -L..L, 1/Real.sqrt (C+k*x^2) = 1) :
    ∃! μ : Measure Plane, IsProbabilityMeasure μ ∧ RotationInvariant μ ∧ Measure.map Prod.fst μ = Measure.map q Uniform01 ∧ Integrable sqNorm μ := by
  rw [profile_map_density hc hm h0 h1 hd hp hode]
  exact disk_exists_unique C k L hC hB hL hn


theorem exists_for_profile {q d : ℝ → ℝ} {C k L : ℝ}
    (hC : 0 < C) (hB : 0 < C+k*L^2) (hL : 0 < L)
    (hc : Continuous q) (hm : StrictMonoOn q (Icc 0 1)) (h0 : q 0 = -L) (h1 : q 1 = L)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt q (d x) x)
    (hp : ∀ x ∈ Ioo (0:ℝ) 1, 0 < d x)
    (hode : ∀ x ∈ Ioo (0:ℝ) 1, (d x)^2 = C+k*(q x)^2) :
    ∃! μ : Measure Plane, IsProbabilityMeasure μ ∧ RotationInvariant μ ∧ Measure.map Prod.fst μ = Measure.map q Uniform01 ∧ Integrable sqNorm μ := by
  have hmap := (disk_fst_map C k L hC hB hL).trans (profile_map_density hc hm h0 h1 hd hp hode).symm
  letI hU := uniform01_probability
  have huniv := congrArg (fun m : Measure ℝ => m univ) hmap
  change (Measure.map Prod.fst (diskLaw C k L)) univ = (Measure.map q Uniform01) univ at huniv
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,Measure.map_apply hc.measurable MeasurableSet.univ,preimage_univ,preimage_univ] at huniv
  letI hprob : IsProbabilityMeasure (diskLaw C k L) := ⟨huniv.trans hU.measure_univ⟩
  refine ⟨diskLaw C k L, ⟨hprob,disk_rotation_invariant C k L,hmap,disk_second_moment C k L⟩,?_⟩
  intro ν hν
  letI hνprob : IsProbabilityMeasure ν := hν.1
  exact rotation_unique ν (diskLaw C k L) hν.2.1 (disk_rotation_invariant C k L) (hν.2.2.1.trans hmap.symm)

#print axioms exists_for_profile

#print axioms disk_ae_support
#print axioms disk_second_moment
#print axioms disk_exists_unique
#print axioms profile_exists_unique

#print axioms rot_det
#print axioms radial_rotation
#print axioms disk_rotation_invariant
#print axioms rotation_unique

#print axioms disk_fst_map
#print axioms disk_probability

#print axioms disk_slice

#print axioms chord_mass

#print axioms projections_determine
#print axioms rational_mass
end PlanarTarget
