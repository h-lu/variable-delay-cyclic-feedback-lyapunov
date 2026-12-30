module

public import Delay.CubicLimit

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
variable {j : Row c}

def ratioRow (q : Coeff c) (η : Arguments c) (z : ℂ) (i : Row c) (r : ℂ) :=
  mainDiag q z i - minorDiag q η z i / r

theorem im_ne {w : ℂ} (hw : 0 < w.im) : w ≠ 0 :=
  fun he => hw.ne' (congrArg Complex.im he)

theorem first_ratio (hk : Kernel q η z u) :
    edge q η z (first c) * u (second c) = mainDiag q z (first c) * u (first c) := by
  have he := hk (first c)
  rw [zero_reverse,Complex.ofReal_zero,zero_mul,zero_add] at he
  exact he.symm

theorem step_ratio (hk : Kernel q η z u) (hi : i ≠ lastRow c) (hw : w ≠ 0)
    (he : edge q η z i * u (sender i) = w * u i) :
    edge q η z (sender i) * u (sender (sender i)) =
      ratioRow q η z (sender i) w * u (sender i) := by
  have hh := hk (sender i)
  change mainDiag q z (sender i) * u (sender i) =
    _ + edge q η z (sender i)*u (sender (sender i)) at hh
  rw [prev_sender hi] at hh
  have hv : minorDiag q η z (sender i) / w * u (sender i) = (reverse q (sender i):ℂ) * u i := by
    rw [minor_reverse,prev_sender hi,div_mul_eq_mul_div,div_eq_iff hw]
    linear_combination (reverse q (sender i):ℂ)*he
  rw [ratioRow,sub_mul,hv,hh,add_sub_cancel_left]

theorem cubic_seen (hm : c.m = 3) (hq : ConstantCase b J q) (hz : 0 < z.im)
    (h₁ : 0 < (ratioRow q η z (second c) (mainDiag q z (first c))).im)
    (h₂ : 0 < (ratioRow q η z (lastRow c)
      (ratioRow q η z (second c) (mainDiag q z (first c)))).im) : Seen q η z := by
  obtain ⟨hf,hs,he,hh⟩ := three_index hm
  have h₀ : 0 < (mainDiag q z (first c)).im := by simpa [mainDiag]
  have hg (u) (hk : Kernel q η z u) : edge q η z (second c) * u (sender (second c)) =
      ratioRow q η z (second c) (mainDiag q z (first c))*u (second c) :=
    step_ratio hk hf (im_ne h₀) (first_ratio hk)
  apply visible_of_ratios hq
  intro i
  rcases hh i with rfl|rfl|rfl
  · exact ⟨_,h₀.ne',fun _ hk => first_ratio hk⟩
  · exact ⟨_,h₁.ne',hg⟩
  exact ⟨_,h₂.ne',fun u hk => by
    have ha := step_ratio hk hs (im_ne h₁) (hg u hk)
    rwa [he] at ha⟩

theorem real_step (hq : ConstantCase b J q) (hz : 0 < z.im) (hw : 0 < w.im)
    (hd : delay η j = totalDelay η) (hi : i ≠ j) :
    0 < (ratioRow q η z i w).im := by
  rw [ratioRow,mainDiag,minor_other hd hi,Complex.sub_im,Complex.sub_im,Complex.ofReal_im,
    Complex.div_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,zero_div]
  have hh := div_nonneg (mul_nonneg (nonneg_gain hq i) hw.le) (Complex.normSq_nonneg w)
  linarith

theorem fractional_pos {A B C D : ℝ} (hd : 0 < A*D-B*C) (hz : 0 < z.im)
    (hn : (C:ℂ)*z+D ≠ 0) : 0 < (((A:ℂ)*z+B)/((C:ℂ)*z+D)).im := by
  rw [Complex.div_im,← sub_div]
  apply div_pos _ (Complex.normSq_pos.mpr hn)
  simp only [Complex.add_im,Complex.im_ofReal_mul,Complex.ofReal_im,Complex.add_re,
    Complex.re_ofReal_mul,Complex.ofReal_re]
  linarith [mul_pos hd hz]

end Auto

end CyclicDelay
