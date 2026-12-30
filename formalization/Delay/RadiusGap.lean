module

public import Delay.UpperDirection

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open scoped ComplexConjugate
open Module End
variable {q : Coeff c} {η : Arguments c} {b : Bounds} {J : Set (Link c)}
  {ε rate T : ℝ} {U : Operators c} {z w : ℂ}

variable {u v : Row c → ℂ} {i : Row c} {s t : ℝ}

open Asymptotic
variable {Q : ℕ → Coeff c} {Z W : ℕ → ℂ}

theorem Vertical.wedge (h : Vertical Z) :
    ∀ᶠ n in along, ‖Z n‖ < 2*(Z n).im := by
  filter_upwards [h.positive,h.height.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)]
    with n hn he
  have hz : Z n ≠ 0 := by intro he; simp [he] at hn
  linarith [(div_lt_div_iff₀ (show (0:ℝ) < 2 by norm_num) (norm_pos_iff.mpr hz)).mp he]

theorem wedge_dist (hz : ‖z‖ < 2*z.im) (hw : ‖w‖ < 2*w.im) (he : z.re = w.re) :
    ‖z-w‖ ≤ 2*|‖z‖-‖w‖| := by
  have hp : 0 < z.im+w.im := by linarith [norm_nonneg z,norm_nonneg w]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,he,sub_self,abs_zero,zero_add,Complex.sub_im]
  apply le_of_mul_le_mul_right _ hp
  have hh : (z.im-w.im)*(z.im+w.im) = (‖z‖-‖w‖)*(‖z‖+‖w‖) := by
    have ha := Complex.sq_norm z
    have hb := Complex.sq_norm w
    rw [Complex.normSq_apply,he] at ha
    rw [Complex.normSq_apply] at hb
    linear_combination hb - ha
  rw [← abs_of_pos hp,← abs_mul,hh,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    abs_of_pos hp,mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

theorem Vertical.close (h : Vertical Z) (k : Vertical W)
    (he : ∀ᶠ n in along, (Z n).re = (W n).re)
    (hg : Tendsto (fun n => ‖Z n‖-‖W n‖) along (𝓝 0)) :
    Tendsto (fun n => Z n-W n) along (𝓝 0) := by
  have hh := hg.abs.const_mul 2
  rw [abs_zero,mul_zero] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [h.wedge,k.wedge,he] with n hz hw hn using wedge_dist hz hw hn

theorem radius_order {a t s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (ht : s ≤ t)
    {k : ℕ} (hk : 0 < k) :
    (t-s)*(s*a)^k ≤ s*((t*a)^k - (s*a)^k) := by
  have hp : 1 ≤ t/s := (one_le_div hs).mpr ht
  have hh := mul_le_mul_of_nonneg_right (le_self_pow₀ hp hk.ne') (pow_nonneg (mul_nonneg hs.le ha) k)
  rw [← mul_pow,← mul_assoc,div_mul_cancel₀ _ hs.ne'] at hh
  rw [div_mul_eq_mul_div,div_le_iff₀ hs] at hh
  linarith

theorem radius_diff {F G H L S : ℕ → ℝ} {a : ℝ}
    (hF : Tendsto F along (𝓝 a)) (ha : 0 < a)
    (hG : Tendsto (fun n => S n * (F n-H n)) along (𝓝 0))
    (hL : Tendsto (fun n => L n * (G n-H n)) along (𝓝 0))
    (hs : ∀ᶠ n in along, 0 < S n) (hl : ∀ᶠ n in along, S n ≤ L n)
    (hh : ∀ᶠ n in along, (L n-S n)*F n ≤ S n*(G n-F n)) :
    Tendsto (fun n => L n-S n) along (𝓝 0) := by
  have ht := (hL.abs.add hG.abs).div hF ha.ne'
  simp only [abs_zero,add_zero,zero_div] at ht
  apply squeeze_zero' (hl.mono fun n hn => sub_nonneg.mpr hn) _ ht
  filter_upwards [hs,hl,hh,hF.eventually_const_lt ha] with n hn hn' h h'
  rw [Pi.div_apply,le_div_iff₀ h']
  refine h.trans ?_
  calc
    _ = S n*(G n-H n) - S n*(F n-H n) := by ring
    _ ≤ |S n*(G n-H n)| + |S n*(F n-H n)| := by
      rw [sub_eq_add_neg];exact add_le_add (le_abs_self _) (neg_le_abs _)
    _ ≤ _ := by
      rw [abs_mul (S n),abs_mul (L n),abs_of_pos hn,abs_of_pos (hn.trans_le hn')]
      exact add_le_add_left (mul_le_mul_of_nonneg_right hn' (abs_nonneg _)) _

end Auto

end CyclicDelay
