module

public import Delay.TwoAngles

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

def depth (l : ℕ) (B y : ℝ) := Real.log B - ((l:ℝ)+2)*Real.log y

def baseRoot (x Y : ℝ) (u : ℂ) : ℂ := x+(Y:ℂ)*I+u

def placed (l : ℕ) (B y Y : ℝ) (u : ℂ) := baseRoot (depth l B y) Y u

def scaledGain (l : ℕ) (d B y A : ℝ) :=
  A*y^2*Real.exp (depth l B y*d)

def residual (l : ℕ) (d : ℝ) (S A r u : ℂ) :=
  r^(l+2) - A*Complex.exp (-u*d)*r^l - S*Complex.exp (-u)

theorem base_re (x Y : ℝ) (u : ℂ) : (baseRoot x Y u).re = x+u.re := by simp [baseRoot]
theorem depth_exp (l : ℕ) (hB : 0 < B) (hy : 0 < y) :
    Real.exp (-depth l B y) = y^(l+2)/B := by
  rw [depth,neg_sub,Real.exp_sub,Real.exp_log hB,
    show (l:ℝ)+2 = ↑(l+2) by push_cast;rfl,Real.exp_nat_mul,Real.exp_log hy]

theorem placed_exp (l : ℕ) (hB : 0 < B) (hy : 0 < y) (t : ℝ) (u : ℂ) :
    (B:ℂ)*Complex.exp (-placed l B y t u) =
    (y:ℂ)^(l+2)*roll t*Complex.exp (-u) := by
  have he := congrArg Complex.ofReal (depth_exp l hB hy)
  rw [Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_pow] at he
  have hn := Complex.ofReal_ne_zero.mpr hB.ne'
  simp only [placed,baseRoot,neg_add,Complex.exp_add,he,roll,neg_mul]
  field_simp

theorem base_exp (x Y : ℝ) (u : ℂ) (d : ℝ) :
    Complex.exp (-baseRoot x Y u*d) =
    Complex.exp (-(x:ℂ)*d) * roll (d*Y) * Complex.exp (-u*d) := by
  rw [baseRoot,roll,Complex.ofReal_mul,← Complex.exp_add,← Complex.exp_add]
  congr 1
  ring

theorem gain_exp (l : ℕ) (d B y t A : ℝ) (u : ℂ) :
    (scaledGain l d B y A:ℂ)*Complex.exp (-placed l B y t u*d) =
    (y:ℂ)^2*(A*roll (d*t)*Complex.exp (-u*d)) := by
  rw [placed,base_exp,scaledGain,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul,
    Complex.ofReal_mul,Complex.ofReal_pow,neg_mul,Complex.exp_neg]
  have hh := Complex.exp_ne_zero ((depth l B y:ℂ)*d)
  field_simp

theorem placed_feedback (l : ℕ) (d B y t A : ℝ) (u : ℂ) :
    feedback d (scaledGain l d B y A) (placed l B y t u) =
    A*roll (d*t)*Complex.exp (-u*d)/(placed l B y t u/y)^2 := by
  rw [feedback,gain_exp,div_pow,div_div_eq_mul_div]
  ring

theorem placed_zero (l : ℕ) (d δ : ℝ) (hB : 0 < B) (hy : 0 < y) (t A : ℝ) (u : ℂ) :
    sparseDet l d (δ*B) (scaledGain l d B y A) 0 (placed l B y t u) = 0 ↔
    residual l d (δ*roll t) (A*roll (d*t)) (placed l B y t u/y) u = 0 := by
  rw [sparse_zero,Complex.ofReal_mul,mul_assoc _ (B:ℂ),placed_exp l hB hy,gain_exp,residual,
    ← mul_eq_zero_iff_right (pow_ne_zero (l+2) (Complex.ofReal_ne_zero.mpr hy.ne')),
    div_pow,div_pow,pow_add (y:ℂ),pow_add (placed _ _ _ _ _)]
  have hn := Complex.ofReal_ne_zero.mpr hy.ne'
  field_simp
  constructor <;> intro h <;> linear_combination h

end Auto

end CyclicDelay
