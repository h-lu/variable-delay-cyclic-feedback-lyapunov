module

public import Delay.RealiseGains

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

def feedback (d K : ℝ) (z : ℂ) := K*Complex.exp (-z*d)/z^2

def rootSlope (l : ℕ) (d K : ℝ) (z : ℂ) :=
  1 - (1-(d:ℂ))*feedback d K z + ((l:ℂ)+2-l*feedback d K z)/z

/-- Derivatives with respect to log gain and diagonal parameter, respectively. -/
def gainRate (l : ℕ) (d K : ℝ) (z : ℂ) := feedback d K z/rootSlope l d K z

def diagRate (l : ℕ) (d K : ℝ) (z : ℂ) :=
  ((tilt l:ℂ)-l+l*feedback d K z)/(z*rootSlope l d K z)

theorem diagRate_posdim (hl : 0 < l) :
    diagRate l d K z = l*gainRate l d K z/z := by
  simp only [diagRate,gainRate,tilt,ite_eq_right hl.ne',Complex.ofReal_natCast,sub_self,
    zero_add]
  ring

def turnRate (z w x y : ℂ) : ℝ := w.im*x.im-z.im*y.im

def twist (z w u v a b : ℂ) :=
  (v-u).re * turnRate z w a b - (b-a).re * turnRate z w u v

structure GoodRoot (l : ℕ) (d C K : ℝ) (z : ℂ) : Prop where
  ne : z ≠ 0
  eq : sparseDet l d C K 0 z = 0
  slope : rootSlope l d K z ≠ 0

structure GoodPair (l : ℕ) (d C K : ℝ) (z w : ℂ) : Prop where
  left : GoodRoot l d C K z
  right : GoodRoot l d C K w
  equal : z.re = w.re
  lower : 0 ≤ z.im
  higher : z.im < w.im
  real : z.im = 0 → d = 1 ∧ (gainRate l d K w-gainRate l d K z).re ≠ 0
  complex : 0 < z.im →
    twist z w (gainRate l d K z) (gainRate l d K w)
      (diagRate l d K z) (diagRate l d K w) ≠ 0

def Abundant (l : ℕ) (d C : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, ∃ (K : ℝ) (z w : ℂ),
    K ∈ Ioo 0 ε ∧ z.re < R ∧ GoodPair l d C K z w

theorem sparse_zero :
    sparseDet l d C K 0 z = 0 ↔
      (z^2-K*Complex.exp (-z*d))*z^l = C*Complex.exp (-z) := by
  simp [sparseDet,sq,sub_eq_zero]

theorem sparse_exp :
    sparseDet l d C K 0 z = 0 ↔
      (z^2*Complex.exp z-K*Complex.exp (z*(1-d)))*z^l = C := by
  rw [sparse_zero,Complex.exp_neg,← div_eq_mul_inv,eq_div_iff (Complex.exp_ne_zero _),
    show z*(1-(d:ℂ)) = -z*d+z by ring,Complex.exp_add]
  ring_nf

theorem power_drop (hz : z ≠ 0) (l : ℕ) :
    (l:ℂ)*z^(l-1) = l*z^l/z := by
  cases l with
  | zero => simp
  | succ n => rw [Nat.add_sub_cancel,pow_succ,← mul_assoc,mul_div_cancel_right₀ _ hz]

theorem GoodRoot.deriv (h : GoodRoot l d C K z) (hK : K ≠ 0)
    {k t : ℝ → ℝ} {u : ℝ → ℂ} {e a : ℝ} {v : ℂ}
    (hk : k 0 = K) (ht : t 0 = 0) (hu : u 0 = z)
    (h₁ : HasDerivAt k e 0) (h₂ : HasDerivAt t a 0) (h₃ : HasDerivAt u v 0)
    (hf : HasDerivAt (fun s => sparseDet l d C (k s) (t s) (u s)) 0 0) :
    v = gainRate l d K z * (e/K:ℝ) + diagRate l d K z * a := by
  have hh := ((h₃.fun_mul (h₃.sub (h₂.ofReal_comp.const_mul (tilt l:ℂ)))).sub
    (h₁.ofReal_comp.fun_mul (h₃.neg.mul_const (d:ℂ)).cexp)).fun_mul
    ((h₃.add h₂.ofReal_comp).fun_pow l)
  have he := (hh.sub (h₃.neg.cexp.const_mul (C:ℂ))).unique hf
  simp only [Pi.neg_apply,Pi.sub_apply,Pi.add_apply,hk,ht,hu,Complex.ofReal_zero,mul_zero,sub_zero,add_zero,
    power_drop h.ne] at he
  rw [← mul_assoc (C:ℂ),← sparse_zero.mp h.eq] at he
  rw [gainRate,diagRate,Complex.ofReal_div]
  have hz := h.ne
  have hD := h.slope
  have hK' := Complex.ofReal_ne_zero.mpr hK
  field_simp
  unfold rootSlope feedback
  field_simp at he ⊢
  apply mul_right_cancel₀ (pow_ne_zero l hz)
  linear_combination he

end Auto

end CyclicDelay
