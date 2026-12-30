module

public import Delay.PoleSystem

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

namespace Pole
variable {ρ : ℂ} {X : ℕ → ℝ} {f : ℕ → PairVars}

def low (ρ : ℂ) (p : PairVars) (x : ℝ) := (x:ℂ)*ρ+moving ρ p
def high (ρ : ℂ) (p : PairVars) (x y : ℝ) := baseRoot (x*ρ.re) y p.1
def q (p : PairVars) (x : ℝ) := 1+x⁻¹*p.2.2
def gain (l : ℕ) (B x : ℝ) (p : PairVars) := B/x^l*q p x
def part (l : ℕ) (B x : ℝ) (z : ℂ) := z^2*Complex.exp z*x^l/B

theorem same_real (ρ : ℂ) (p : PairVars) (x y : ℝ) :
    (low ρ p x).re = (high ρ p x y).re := by
  rw [high,base_re]
  unfold low moving
  split <;> simp [correction]

theorem real_pole (hρ : ρ.im = 0) (p : PairVars) (x : ℝ) :
    (low ρ p x).im = 0 := by simp [low,moving,hρ]

theorem low_eq (hx : 0 < x) (ρ : ℂ) (p : PairVars) :
    low ρ p x / x = lowRatio ρ p x⁻¹ := by
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [low,lowRatio,Complex.ofReal_inv]
  field_simp

theorem high_eq (hx : 0 < x) (hy : 0 < y) (ρ : ℂ) (p : PairVars) :
    high ρ p x y / y = highRatio ρ p x⁻¹ (x/y) := by
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [high,baseRoot,highRatio,Complex.ofReal_inv,Complex.ofReal_div,Complex.ofReal_mul]
  have hn' := Complex.ofReal_ne_zero.mpr hy.ne'
  field_simp
  ring

theorem scalar_eq (hx : 0 < x) (hy : 0 < y) (hB : 0 < B)
    (l : ℕ) (δ : ℝ) (p : PairVars) (z : ℂ) :
    sparseDet l 1 (δ*B) (gain l B x p) 0 z = 0 ↔
      (part l B x z - q p x)*(z/y)^l - δ*((x:ℂ)/y)^l = 0 := by
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  have hm := Complex.ofReal_ne_zero.mpr hy.ne'
  have hb := Complex.ofReal_ne_zero.mpr hB.ne'
  rw [sparse_exp,part,gain,Complex.ofReal_one,sub_self,mul_zero,Complex.exp_zero,
    mul_one,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
    div_pow,div_pow,sub_eq_zero]
  field_simp

theorem part_feedback (hx : 0 < x) (hB : 0 < B)
    (l : ℕ) (p : PairVars) (z : ℂ) :
    feedback 1 (gain l B x p) z = q p x / part l B x z := by
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  have hb := Complex.ofReal_ne_zero.mpr hB.ne'
  have he := Complex.exp_ne_zero z
  rw [feedback,gain,part,Complex.ofReal_one,mul_one,Complex.exp_neg,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_pow]
  field_simp

theorem part_high (hx : 0 < x) (hy : 0 < y) (he : roll y = -1)
    (l : ℕ) (ρ : ℂ) (p : PairVars) (B : ℝ) :
    part l B x (high ρ p x y) =
      (highRatio ρ p x⁻¹ (x/y))^2 * (-(fastFactor l ρ B x y:ℂ)*Complex.exp p.1) := by
  have hn := Complex.ofReal_ne_zero.mpr hy.ne'
  have hh : Complex.exp ((y:ℂ)*I) = -1 := by
    rw [show Complex.exp ((y:ℂ)*I) = roll (-y) by simp [roll],roll_neg,he,map_neg,map_one]
  rw [part,← high_eq hx hy,high,baseRoot,Complex.exp_add,Complex.exp_add,hh,fastFactor,
    ← Complex.ofReal_exp]
  push_cast
  field_simp

theorem part_low (hx : 0 < x) (l : ℕ) (ρ : ℂ) (p : PairVars) (B : ℝ) :
    part l B x (low ρ p x) =
      (x:ℂ)⁻¹*((lowRatio ρ p x⁻¹)^2*slowFactor l ρ B x*Complex.exp (moving ρ p)) := by
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [part,← low_eq hx,low,Complex.exp_add,slowFactor,pow_add]
  field_simp

end Pole
end Auto

end CyclicDelay
