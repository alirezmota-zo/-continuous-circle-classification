import QuantileBridge
noncomputable section
namespace UniversalScalar
open Complex MeasureTheory Set Filter
open scoped Topology
open QuantileBridge TargetKernel
set_option maxHeartbeats 1000000

def admissible (z : ℂ) : Prop :=
  (z.im=0 ∧ z.re≠0) ∨ (z.re=0 ∧ 0 < |z.im| ∧ |z.im| ≤ Real.pi)

theorem profile_classification (q : ℝ → ℝ) (z b : ℂ) (hz : z≠0) (hb : b≠0)
    (hm : MonotoneOn q (Ioo 0 1))
    (he : ∀ u ∈ Ioo (0:ℝ) 1, (q u : ℂ)=profile z b u) :
    admissible z ∧ ∃ L : ℝ, 0<L ∧ b=multiplier z L ∧ ∀ u ∈ Ioo (0:ℝ) 1, (q u : ℂ)=normalizedProfile z L u := by
  let a : ℂ := (Real.pi : ℂ)*b*z*exp (z/2)/2
  have ha : a≠0 := by
    dsimp [a]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hb) hz) (exp_ne_zero _)) (by norm_num)
  have hshift (s : ℝ) (hs : s ∈ J) : ((q (s+1/2) : ℝ) : ℂ)=a*sinh (z*(s : ℂ)) := by
    have h := he (s+1/2) (by constructor <;> linarith [hs.1,hs.2])
    unfold profile at h
    push_cast at h
    simpa [a,show (↑s:ℂ)+1/2-1/2=↑s by ring] using h
  have hr : ∀ s ∈ J, (a*sinh (z*(s : ℂ))).im=0 := by
    intro s hs
    rw [← hshift s hs,ofReal_im]
  have hmono : MonotoneOn (fun s : ℝ => (a*sinh (z*(s : ℂ))).re) J := by
    intro s hs t ht hst
    change (a*sinh (z*(s:ℂ))).re ≤ (a*sinh (z*(t:ℂ))).re
    rw [← hshift s hs,← hshift t ht,ofReal_re,ofReal_re]
    apply hm (by constructor <;> linarith [hs.1,hs.2]) (by constructor <;> linarith [ht.1,ht.2])
    linarith
  have had := monotone_classification a z ha hz hr hmono
  refine ⟨had,?_⟩
  have him := im_deriv_zero (s := 0) (by norm_num [J]) hr (sinhD a z 0)
  have hre := derivative_nonneg (s := 0) (by norm_num [J]) hmono (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (sinhD a z 0))
  change 0 ≤ (a*z*cosh (z*(0 : ℂ))).re at hre
  simp only [ofReal_zero,mul_zero,cosh_zero,mul_one] at him hre
  have hpos : 0 < (a*z).re := by
    by_contra! h
    have heq : a*z=0 := by apply Complex.ext <;> simp [him,le_antisymm h hre]
    exact (mul_ne_zero ha hz) heq
  have hrealend : (profile z b 1).im=0 := by
    have hclosed : IsClosed {s : ℝ | (a*sinh (z*(s : ℂ))).im=0} := isClosed_eq (by fun_prop) continuous_const
    have hsub : closure J ⊆ {s : ℝ | (a*sinh (z*(s : ℂ))).im=0} := hclosed.closure_subset_iff.mpr hr
    have hmemb : (1/2 : ℝ) ∈ closure J := by rw [J,closure_Ioo (by norm_num : -(1/2:ℝ)≠1/2)]; norm_num
    have hf : (a*sinh (z*((1/2:ℝ):ℂ))).im=0 := hsub hmemb
    change (a*sinh (z*((↑(1:ℝ):ℂ)-1/2))).im = 0
    rw [show (↑(1:ℝ):ℂ)-1/2=(↑(1/2:ℝ):ℂ) by push_cast; ring]
    exact hf
  have hpositive : 0 < (profile z b 1).re := by
    have he : profile z b 1 = a*sinh (z/2) := by unfold profile; rw [show (↑(1:ℝ):ℂ)-1/2=1/2 by norm_num,show z*(1/2)=z/2 by ring]
    rw [he]
    rcases had with ⟨hi,hn⟩|⟨hrz,hzi,hbnd⟩
    · have hzreal : z=(z.re:ℂ) := by apply Complex.ext <;> simp [hi]
      have hsin : sinh (z/2) = (Real.sinh (z.re/2):ℂ) := by
        calc sinh (z/2) = sinh ((z.re:ℂ)/2) := by rw [← hzreal]
             _ = _ := by rw [ofReal_sinh,ofReal_div,ofReal_ofNat]
      rw [hsin,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
      have hprod : (a*z).re = a.re*z.re := by rw [mul_re,hi,mul_zero,sub_zero]
      rw [hprod] at hpos
      rcases lt_or_gt_of_ne hn with hn|hp
      · have ha' : a.re<0 := by
          by_contra! hh
          exact (not_le_of_gt hpos) (mul_nonpos_of_nonneg_of_nonpos hh hn.le)
        exact mul_pos_of_neg_of_neg ha' (Real.sinh_neg_iff.mpr (by linarith))
      · have ha' : 0 < a.re := by by_contra! hh; nlinarith [mul_nonpos_of_nonpos_of_nonneg hh hp.le]
        exact mul_pos ha' (Real.sinh_pos_iff.mpr (by linarith))
    · have hzi' : z=(z.im:ℂ)*I := by apply Complex.ext <;> simp [hrz]
      have hsin : sinh (z/2)=(Real.sin (z.im/2):ℂ)*I := by
        calc sinh (z/2) = sinh ((z.im:ℂ)*I/2) := by rw [← hzi']
             _ = _ := by rw [show (↑z.im:ℂ)*I/2=(↑(z.im/2):ℂ)*I by push_cast; ring,Complex.sinh_mul_I,← ofReal_sin]
      rw [hsin,mul_re,Complex.mul_I_re,Complex.mul_I_im,ofReal_im,ofReal_re,neg_zero,mul_zero,zero_sub]
      have hzform : (a*z).re = -(a.im*z.im) := by rw [mul_re,hrz,mul_zero,zero_sub]
      rw [hzform] at hpos
      rcases lt_or_gt_of_ne (abs_pos.mp hzi) with hn|hp
      · have ht : 0 < -z.im/2 := by linarith
        have hs : Real.sin (z.im/2)<0 := by
          rw [show z.im/2 = -(-z.im/2) by ring,Real.sin_neg]
          exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi ht (by rw [abs_of_neg hn] at hbnd; linarith [Real.pi_pos]))
        have ha' : 0 < a.im := by
          by_contra! hh
          nlinarith [mul_nonneg_of_nonpos_of_nonpos hh hn.le]
        nlinarith [mul_neg_of_pos_of_neg ha' hs]
      · have hs : 0<Real.sin (z.im/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by rw [abs_of_pos hp] at hbnd; linarith [Real.pi_pos])
        have ha' : a.im<0 := by by_contra! h; nlinarith [mul_nonneg h hp.le]
        nlinarith [mul_neg_of_neg_of_pos ha' hs]
  let L := (profile z b 1).re
  have hL : 0<L := hpositive
  have hE : profile z b 1=(L:ℂ) := by apply Complex.ext <;> simp [L,hrealend]
  obtain ⟨hB,hP⟩ := normalization z b L hL hz hE
  exact ⟨L,hL,hB,fun u hu => (he u hu).trans (congrFun hP u)⟩

theorem kernel_classification (q : ℝ → ℝ) (z b : ℂ) (hz : z≠0) (hb : b≠0)
    (hm : MonotoneOn q (Ioo 0 1))
    (hq : IntervalIntegrable (fun x => (q x : ℂ)) volume 0 1)
    (he : ∀ u ∈ Ioo (0:ℝ) 1, b*K z u=(4/(Real.pi:ℂ))*(∫ x in u..1, (q x:ℂ))) :
    admissible z ∧ ∃ L : ℝ, 0<L ∧ b=multiplier z L ∧ ∀ u ∈ Ioo (0:ℝ) 1, (q u : ℂ)=normalizedProfile z L u :=
  profile_classification q z b hz hb hm (extract_monotone q z b hm hq he)

#print axioms profile_classification
#print axioms kernel_classification
end UniversalScalar
