module

public import Delay.SparsePair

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

/-- Fix the ratio of the imaginary parts and use the real part of the upper root. -/
def tuned (r : ℝ) (w : ℂ) : ℂ := w.re + (r*w.im:ℝ)*Complex.I

theorem tuned_re (r : ℝ) (w : ℂ) : (tuned r w).re = w.re := by simp [tuned]
theorem tuned_im (r : ℝ) (w : ℂ) : (tuned r w).im = r*w.im := by simp [tuned]

theorem tuned_deriv {f : ℝ → ℂ} {v : ℂ} (h : HasDerivAt f v 0) (r : ℝ) :
    HasDerivAt (fun t => tuned r (f t)) (tuned r v) 0 :=
  (derivative_re h).ofReal_comp.add
    (((derivative_im h).const_mul r).ofReal_comp.mul_const Complex.I)

theorem GoodPair.top (h : GoodPair l d C K z w) : 0 < w.im :=
  h.lower.trans_lt h.higher

theorem GoodPair.tuned_eq (h : GoodPair l d C K z w) : tuned (z.im/w.im) w = z := by
  rw [Complex.ext_iff,tuned_re,tuned_im,div_mul_cancel₀ _ h.top.ne']
  exact ⟨h.equal.symm,rfl⟩

theorem GoodPair.injective (h : GoodPair l d C K z w) {r a : ℝ} {v : ℂ}
    (hr : z.im = 0 → a = 0)
    (hz : tuned (z.im/w.im) v =
      gainRate l d K z * r + diagRate l d K z * a)
    (hw : v = gainRate l d K w * r + diagRate l d K w * a) :
    r = 0 ∧ a = 0 ∧ v = 0 := by
  let u := gainRate l d K z
  let x := gainRate l d K w
  let b := diagRate l d K z
  let y := diagRate l d K w
  have hf : (x-u).re*r + (y-b).re*a = 0 := by
    have he := congrArg Complex.re hz
    rw [tuned_re,hw] at he
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero] at he
    simp only [x,u,y,b,Complex.sub_re]
    linear_combination he
  have hi : turnRate z w u x*r + turnRate z w b y*a = 0 := by
    have he := congrArg Complex.im hz
    rw [tuned_im,hw,div_mul_eq_mul_div,div_eq_iff h.top.ne'] at he
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_add] at he
    unfold turnRate u x b y
    linear_combination -he
  suffices hh : r = 0 ∧ a = 0 from ⟨hh.1,hh.2,by rw [hw];simp [hh]⟩
  rcases h.lower.eq_or_lt with he|hp
  · have ha := hr he.symm
    rw [ha,mul_zero,add_zero] at hf
    exact ⟨(mul_eq_zero.mp hf).resolve_left (h.real he.symm).2,ha⟩
  have ht : twist z w u x b y ≠ 0 := h.complex hp
  constructor
  · apply mul_left_cancel₀ ht
    unfold twist
    linear_combination turnRate z w b y * hf - (y-b).re * hi
  apply mul_left_cancel₀ ht
  unfold twist
  linear_combination (x-u).re * hi - turnRate z w u x * hf

abbrev PairVars := ℂ × ℝ × ℝ
abbrev PairParams := ℝ × ℝ

namespace Design

variable (a : Design c)

/-- At a real lower root use the redundant imaginary component to set the
diagonal variation to zero. The ratio parameter then stays zero. -/
def equations (realRoot : Prop) (v : PairVars × PairParams) :=
  let w := v.1.1
  let k := v.1.2.1
  let t := v.1.2.2
  let r := v.2.1
  let p := v.2.2
  (a.det k t p (tuned r w) + if realRoot then t*Complex.I else 0, a.det k t p w)

theorem equations_smooth (R : Prop) : ContDiff ℝ 1 (a.equations R) := by
  unfold equations
  dsimp only
  refine ContDiff.prodMk (ContDiff.add (a.smooth (by fun_prop) (by fun_prop)
    (by fun_prop) (by unfold tuned;fun_prop)) ?_)
    (a.smooth (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  split_ifs <;> fun_prop

theorem diagonal_real (x : ℂ) (k t p : ℝ) :
    (a.det k t p (tuned 0 x) + t*Complex.I).im = t := by
  simp [tuned,a.real_det]

end Design
end Auto

end CyclicDelay
