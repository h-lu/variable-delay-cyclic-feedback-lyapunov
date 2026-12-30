module

public import Delay.DiagonalDifference

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open Asymptotic
open scoped ComplexConjugate
variable {l : ℕ} {K d C B τ p ε : ℝ} {z w : ℂ}

open scoped Real
open Complex (I)
variable {δ x y : ℝ}

variable {u v : ℂ} {κ g t R : ℝ} {Y H : ℕ → ℝ} {U V : ℕ → ℂ}

variable {θ φ : ℂ} {Z W : ℕ → ℂ} {G : ℕ → ℝ}

theorem gain_diff (h : CloseRate l d G Y Z u) (k : CloseRate l d G Y W v) :
    Tendsto (fun n => (Y n:ℂ)*(gainRate l d (G n) (W n)-gainRate l d (G n) (Z n)))
      along (𝓝 (v-u)) :=
  (k.gain.sub h.gain).congr' (Eventually.of_forall fun _ => (mul_sub _ _ _).symm)

theorem gain_turn (h : CloseRate l d G Y Z u) (k : CloseRate l d G Y W v)
    (hw : Tendsto (fun n => W n-Z n) along (𝓝 (g*I))) :
    Tendsto (fun n => turnRate (Z n) (W n)
      (gainRate l d (G n) (Z n)) (gainRate l d (G n) (W n))) along (𝓝 (-(v-u).im)) := by
  have hh := ((to_imag hw).mul (to_imag h.basic.rate)).sub
    (h.basic.imag.mul (to_imag (gain_diff h k)))
  rw [zero_div,Complex.zero_im,mul_zero,one_mul,zero_sub] at hh
  apply hh.congr'
  filter_upwards [h.large.eventually (eventually_gt_atTop 0)] with n hn
  simp only [turnRate,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero]
  field_simp
  ring

def leadingTwist (l : ℕ) (d g : ℝ) (z : ℂ) :=
  diagDiff l d*(z.re^2+z.im^2)-2*diagLead l*g*z.re

def pairTwist (l : ℕ) (d K : ℝ) (z w : ℂ) :=
  twist z w (gainRate l d K z) (gainRate l d K w) (diagRate l d K z) (diagRate l d K w)

theorem close_twist (h : CloseRate l d G Y Z u) (k : CloseRate l d G Y W v)
    (hw : Tendsto (fun n => W n-Z n) along (𝓝 (g*I))) :
    Tendsto (fun n => Y n^2*pairTwist l d (G n) (Z n) (W n)) along
      (𝓝 (leadingTwist l d g (v-u))) := by
  have hh := ((to_real (gain_diff h k)).mul (diag_turn h k hw)).sub
    ((to_real (diag_diff h k hw)).mul (gain_turn h k hw))
  rw [show (v-u).re * (-2*diagLead l*g+diagDiff l d*(v-u).re) -
      (I*((diagLead l:ℂ)*g-diagDiff l d*(v-u))).re * (-(v-u).im) =
      leadingTwist l d g (v-u) by simp [leadingTwist]; ring] at hh
  apply hh.congr'
  filter_upwards with n
  simp only [pairTwist,twist,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,← Complex.ofReal_pow]
  ring

theorem leading_ne (hg : 0 < g) (ha : 0 < (θ-φ).re)
    (h₂ : l = 0 → angled d (θ-φ)) (hk : κ = ((l:ℝ)+2)*g/(θ-φ).re) :
    leadingTwist l d g (-(κ:ℂ)*φ - -(κ:ℂ)*θ) ≠ 0 := by
  have hκ : 0 < κ := by rw [hk];positivity
  have he := (eq_div_iff ha.ne').mp hk
  rw [show -(κ:ℂ)*φ - -(κ:ℂ)*θ = κ*(θ-φ) by ring]
  simp only [leadingTwist,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  by_cases hl : l = 0
  · subst l
    simp only [diagLead,diagDiff,ite_true,mul_one]
    rw [Nat.cast_zero,zero_add] at he
    intro hn
    apply h₂ rfl
    apply mul_left_cancel₀ (pow_ne_zero 2 hκ.ne')
    linear_combination -hn + κ*(θ-φ).re * he
  simp only [diagLead,diagDiff,ite_eq_right hl,mul_zero,zero_mul,sub_zero]
  have hp : 0 < (l:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hl
  exact (mul_pos hp (add_pos_of_pos_of_nonneg (sq_pos_of_pos (mul_pos hκ ha))
    (sq_nonneg _))).ne'

end Auto

end CyclicDelay
