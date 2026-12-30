module

public import Delay.ScaleLimits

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

/-- The two divided differences used to retain the first-order gap at infinite
frequency. Polynomial recursion keeps the diagonal value smooth in both arguments. -/
def polyDiff : ℕ → ℂ → ℂ → ℂ
  | 0,_,_ => 0
  | n+1,x,y => x^n+y*polyDiff n x y

theorem polyDiff_step (n : ℕ) (z w : ℂ) :
    (z-w)*polyDiff n z w = z^n-w^n := by
  induction n with
  | zero => simp [polyDiff]
  | succ n ih =>
    rw [polyDiff,pow_succ,pow_succ]
    linear_combination w * ih

theorem polyDiff_same (n : ℕ) (z : ℂ) :
    z*polyDiff n z z = n*z^n := by
  induction n with
  | zero => simp [polyDiff]
  | succ n ih =>
    rw [polyDiff,ih,Nat.cast_succ,pow_succ]
    ring

def expDiff := dslope Complex.exp 0

theorem expDiff_step (z : ℂ) : z*expDiff z = Complex.exp z-1 := by
  simpa [expDiff] using sub_smul_dslope Complex.exp 0 z

theorem expDiff_same : expDiff 0 = 1 := by
  rw [expDiff,dslope_same,Complex.deriv_exp,Complex.exp_zero]

@[fun_prop] theorem smooth_expDiff : ContDiff ℝ 1 expDiff := by
  have h : AnalyticOnNhd ℂ expDiff univ :=
    fun z _ => ((Complex.differentiable_exp.analyticAt z).dslope 0)
  exact h.contDiff.restrict_scalars ℝ

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

@[fun_prop] theorem smooth_polyDiff (n : ℕ) {f g : X → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun x => polyDiff n (f x) (g x)) := by
  induction n with
  | zero => simp only [polyDiff];exact contDiff_const
  | succ n ih =>
    simp only [polyDiff]
    exact (hf.pow n).add (hg.mul ih)

def mixed (l : ℕ) (d : ℝ) (S θ φ r u h v k e : ℂ) :=
  h*polyDiff (l+2) (r+e*h) r -
    S*Complex.exp (-u)*(-v)*expDiff (-v*e) +
    k*(θ*Complex.exp (-u*d)*r^l - φ*Complex.exp (-(u+e*v)*d)*(r+e*h)^l)

theorem mixed_step (l : ℕ) (d : ℝ) (S θ φ r u h v k e : ℂ) :
    e*mixed l d S θ φ r u h v k e =
      residual l d S (k*e*φ) (r+e*h) (u+e*v) -
      residual l d S (k*e*θ) r u := by
  have hh := polyDiff_step (l+2) (r+e*h) r
  rw [add_sub_cancel_left] at hh
  have he := expDiff_step (-v*e)
  unfold mixed residual
  rw [show -(u+e*v) = -u + -v*e by ring,Complex.exp_add]
  linear_combination hh - S * Complex.exp (-u) * he

end Auto

end CyclicDelay
