module

public import Delay.CloseRates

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

theorem zero_diag (d K : ℝ) (z : ℂ) :
    diagRate 0 d K z = 1/(z*rootSlope 0 d K z) := by simp [diagRate,tilt]

theorem zero_diag_diff (h : CloseRate 0 d G Y Z u) (k : CloseRate 0 d G Y W v)
    (hw : Tendsto (fun n => W n-Z n) along (𝓝 (g*I))) :
    Tendsto (fun n => (Y n:ℂ)^2*(diagRate 0 d (G n) (W n)-diagRate 0 d (G n) (Z n))) along
      (𝓝 (g*I-(1-(d:ℂ))*(I*v-I*u))) := by
  have hh := (hw.sub ((k.gain_mul.sub h.gain_mul).const_mul (1-(d:ℂ)))).neg.div
    ((h.ratio.mul h.slope).mul (k.ratio.mul k.slope)) (by simp)
  rw [mul_one,Complex.I_mul_I,div_neg,div_one,neg_neg] at hh
  apply hh.congr'
  filter_upwards [h.large.eventually (eventually_gt_atTop 0),h.basic.nz,k.basic.nz,
    h.slope.eventually_ne one_ne_zero,k.slope.eventually_ne one_ne_zero]
    with n hn hz hw h₁ h₂
  have hn' := Complex.ofReal_ne_zero.mpr hn.ne'
  dsimp only [Pi.div_apply,Pi.neg_apply,Pi.sub_apply]
  rw [zero_diag,zero_diag,show W n - Z n - (1-(d:ℂ))*(W n*feedback d (G n) (W n) -
      Z n*feedback d (G n) (Z n)) =
      W n*rootSlope 0 d (G n) (W n) - Z n*rootSlope 0 d (G n) (Z n) by
    rw [rootSlope_mul hw,rootSlope_mul hz];ring]
  field_simp
  ring

theorem diag_diff (h : CloseRate l d G Y Z u) (k : CloseRate l d G Y W v)
    (hw : Tendsto (fun n => W n-Z n) along (𝓝 (g*I))) :
    Tendsto (fun n => (Y n:ℂ)^2*(diagRate l d (G n) (W n)-diagRate l d (G n) (Z n))) along
      (𝓝 (I*((diagLead l:ℂ)*g-diagDiff l d*(v-u)))) := by
  by_cases hl : l = 0
  · subst l
    simpa only [diagLead,diagDiff,ite_true,Complex.ofReal_one,Complex.ofReal_sub,
      one_mul,show (g:ℂ)*I-(1-(d:ℂ))*(I*v-I*u) = I*(g-(1-(d:ℂ))*(v-u)) by ring] using
      zero_diag_diff h k hw
  have hh := (k.high_diag (Nat.pos_of_ne_zero hl)).sub (h.high_diag (Nat.pos_of_ne_zero hl))
  simp only [diagLead,diagDiff,ite_eq_right hl,Complex.ofReal_zero,Complex.ofReal_natCast,
    zero_mul,zero_sub]
  rw [show I*(-((l:ℂ)*(v-u))) = -(l:ℂ)*I*v - -(l:ℂ)*I*u by ring]
  exact hh.congr' (Eventually.of_forall fun _ => (mul_sub _ _ _).symm)

theorem diag_turn (h : CloseRate l d G Y Z u) (k : CloseRate l d G Y W v)
    (hw : Tendsto (fun n => W n-Z n) along (𝓝 (g*I))) :
    Tendsto (fun n => Y n*turnRate (Z n) (W n)
      (diagRate l d (G n) (Z n)) (diagRate l d (G n) (W n))) along
      (𝓝 (-2*diagLead l*g+diagDiff l d*(v-u).re)) := by
  have hh := ((to_imag hw).mul (to_imag h.low_diag)).sub
    (h.basic.imag.mul (to_imag (diag_diff h k hw)))
  rw [show (g*I).im * (-(diagLead l:ℂ)*I).im -
      1*(I*((diagLead l:ℂ)*g-diagDiff l d*(v-u))).im =
      -2*diagLead l*g+diagDiff l d*(v-u).re by simp;ring] at hh
  apply hh.congr'
  filter_upwards [h.large.eventually (eventually_gt_atTop 0)] with n hn
  simp only [turnRate,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,← Complex.ofReal_pow]
  field_simp
  ring

end Auto

end CyclicDelay
