module

public import Delay.DividedResidual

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

variable {θ φ : ℂ}

namespace AdjacentSystem

abbrev Params := ℝ × ℝ × ℂ × ℂ

def divided (l : ℕ) (d g : ℝ) (p : PairVars × Params) :=
  let u := p.1.1
  let v := (p.1.2.1:ℂ)*I
  let k := (p.1.2.2:ℂ)
  let e := (p.2.1:ℂ)
  let x := (p.2.2.1:ℂ)
  let θ := p.2.2.2.1
  let φ := p.2.2.2.2
  let r := I+x+e*u
  let h := (g:ℂ)*I+e*v
  (residual l d (-I^l) (k*e*θ) r u, mixed l d (-I^l) θ φ r u h v k e)

theorem smooth (l : ℕ) (d g : ℝ) : ContDiff ℝ 1 (divided l d g) := by
  unfold divided residual mixed
  dsimp only
  fun_prop

theorem limit_form (l : ℕ) (d g : ℝ) (θ φ u : ℂ) (v k : ℝ) :
    divided l d g ((u,v,k),0,0,θ,φ) =
      (I^l*(Complex.exp (-u)-1),
       I^l*(-((l:ℂ)+2)*g-Complex.exp (-u)*v*I+k*(θ-φ)*Complex.exp (-u*d))) := by
  have hh := polyDiff_same (l+2) I
  rw [pow_add,Complex.I_sq,Nat.cast_add,Nat.cast_ofNat] at hh
  simp only [divided,residual,mixed,Complex.ofReal_zero,mul_zero,zero_mul,add_zero,
    expDiff_same,pow_add,Complex.I_sq,sub_zero]
  apply Prod.ext
  · dsimp;ring
  dsimp
  linear_combination (g:ℂ) * hh

theorem at_limit (l : ℕ) (d g : ℝ) (θ φ : ℂ) (ha : 0 < (θ-φ).re)
    (hk : κ = ((l:ℝ)+2)*g/(θ-φ).re) :
    divided l d g ((0,κ*(θ-φ).im,κ),0,0,θ,φ) = 0 := by
  have he : ((l:ℂ)+2)*g = κ*(↑(θ-φ).re:ℂ) := by
    exact_mod_cast (div_eq_iff ha.ne').mp hk.symm
  rw [limit_form,neg_mul,he,← Complex.re_add_im (θ-φ)]
  simp only [neg_zero,zero_mul,Complex.exp_zero,sub_self,mul_zero,Prod.mk_eq_zero,
    Complex.ofReal_mul,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_one,add_zero,Complex.add_im,
    Complex.mul_im,zero_add]
  exact ⟨trivial,by ring⟩

theorem at_limit_reg (l : ℕ) (d g : ℝ) (θ φ : ℂ) (ha : 0 < (θ-φ).re)
    (v k : ℝ) : Regular (divided l d g) (0,v,k) (0,0,θ,φ) := by
  intro u b hu hb hf
  have h₁ := derivative_left hb
  have h₂ := derivative_left (derivative_right hb)
  have h₃ := derivative_right (derivative_right hb)
  have h₄ := derivative_left hf
  have h₅ := derivative_right hf
  simp only [limit_form l d g θ φ (u _).1 (u _).2.1 (u _).2.2,Prod.fst_zero] at h₄
  have he := ((h₁.neg.cexp.sub_const 1).const_mul (I^l)).unique h₄
  have hi := pow_ne_zero l Complex.I_ne_zero
  simp only [Pi.neg_apply,hu,neg_zero,Complex.exp_zero,one_mul,mul_eq_zero,hi,false_or,neg_eq_zero] at he
  simp only [limit_form l d g θ φ (u _).1 (u _).2.1 (u _).2.2,Prod.snd_zero] at h₅
  have hh := ((hasDerivAt_const (0:ℝ) (-((l:ℂ)+2)*g)).sub
    ((h₁.neg.cexp.fun_mul h₂.ofReal_comp).mul_const I)).add
    ((h₃.ofReal_comp.mul_const (θ-φ)).fun_mul (h₁.neg.mul_const (d:ℂ)).cexp)
  have hh' := (hh.const_mul (I^l)).unique h₅
  simp only [Pi.neg_apply,hu,he,neg_zero,Complex.exp_zero,one_mul,mul_zero,zero_mul,
    add_zero,zero_add,zero_sub,mul_one,mul_eq_zero,hi,false_or] at hh'
  have hk := congrArg Complex.re hh'
  simp only [Complex.add_re,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,neg_zero,
    zero_add,Complex.zero_re] at hk
  have hk' := (mul_eq_zero.mp hk).resolve_right ha.ne'
  rw [hk',Complex.ofReal_zero,zero_mul,add_zero,neg_eq_zero] at hh'
  exact Prod.ext he (Prod.ext (Complex.ofReal_eq_zero.mp
    ((mul_eq_zero.mp hh').resolve_right Complex.I_ne_zero)) hk')

end AdjacentSystem
end Auto

end CyclicDelay
