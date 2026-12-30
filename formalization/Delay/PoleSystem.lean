module

public import Delay.PoleScales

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

/-- The imaginary correction of a real pole is fixed to zero. The free auxiliary
coordinate remains in the divided difference and is eliminated by taking real parts. -/
def correction (p : PairVars) := (p.1.re:ℂ)+(p.2.1:ℂ)*I
def moving (ρ : ℂ) (p : PairVars) :=
  if ρ.im = 0 then (p.1.re:ℂ) else correction p

abbrev Params := ℝ × ℝ × ℝ × ℂ

def params (l : ℕ) (ρ : ℂ) (B x y : ℝ) : Params :=
  (x⁻¹,x/y,fastFactor l ρ B x y,slowFactor l ρ B x)

def highRatio (ρ : ℂ) (p : PairVars) (e r : ℝ) :=
  I + r*((ρ.re:ℂ)+e*p.1)

def lowRatio (ρ : ℂ) (p : PairVars) (e : ℝ) := ρ + e*moving ρ p

def highEq (l : ℕ) (δ : ℝ) (W q m r : ℂ) := (W^2*m-q)*W^l-δ*r^l

def lowEq (l : ℕ) (ρ Z A s : ℂ) (p : PairVars) :=
  Z^(l+2)*A*Complex.exp (moving ρ p) - Z^l*p.2.2 - s*polyDiff l Z ρ

def system (l : ℕ) (δ : ℝ) (ρ : ℂ) (a : PairVars × Params) :=
  let p := a.1
  let e := a.2.1
  let r := a.2.2.1
  let m := a.2.2.2.1
  let A := a.2.2.2.2
  (highEq l δ (highRatio ρ p e r) (1+e*(p.2.2:ℂ)) (-m*Complex.exp p.1) r,
    lowEq l ρ (lowRatio ρ p e) A (correction p) p)

theorem smooth (l : ℕ) (δ : ℝ) (ρ : ℂ) : ContDiff ℝ 1 (system l δ ρ) := by
  unfold system highEq highRatio lowEq lowRatio moving correction
  dsimp only
  split_ifs <;> fun_prop

theorem limit_form (hl : 0 < l) (δ : ℝ) (ρ : ℂ) (p : PairVars) :
    system l δ ρ (p,0,0,1,0) =
      ((Complex.exp p.1-1)*I^l,-(ρ^l*(p.2.2:ℂ))-correction p*polyDiff l ρ ρ) := by
  simp only [system,highEq,lowEq,highRatio,lowRatio,Complex.ofReal_zero,Complex.ofReal_one,
    zero_mul,add_zero,mul_zero,zero_sub,zero_pow hl.ne',sub_zero,Complex.I_sq]
  ring_nf

theorem at_zero (hl : 0 < l) (δ : ℝ) (ρ : ℂ) :
    system l δ ρ (0,0,0,1,0) = 0 := by
  simp [limit_form hl,correction]

theorem simple (hl : 0 < l) (hρ : ρ.re < 0) (p : PairVars) (hf : p.1 = 0)
    (he : -(ρ^l*(p.2.2:ℂ))-correction p*polyDiff l ρ ρ = 0) : p = 0 := by
  have hn : ρ ≠ 0 := fun e => by rw [e,Complex.zero_re] at hρ;exact lt_irrefl _ hρ
  have hh : ρ*p.2.2 + l*correction p = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero l hn)
    rw [zero_mul]
    linear_combination -ρ * he - correction p * polyDiff_same l ρ
  have h₁ := congrArg Complex.re hh
  have h₂ := congrArg Complex.im hh
  simp [correction,hf] at h₁ h₂
  have ha := h₁.resolve_left hρ.ne
  simp [ha,hl.ne'] at h₂
  exact Prod.ext hf (Prod.ext h₂ ha)

theorem regular (hl : 0 < l) (hρ : ρ.re < 0) (δ : ℝ) :
    Regular (system l δ ρ) 0 (0,0,1,0) := by
  intro u v hu hv hf
  have he := derivative_left hf
  have hh := derivative_right hf
  simp only [limit_form hl,Prod.fst_zero,Prod.snd_zero] at he hh
  have h₁ := derivative_left hv
  have h₂ := derivative_left (derivative_right hv)
  have h₃ := derivative_right (derivative_right hv)
  have hz := ((h₁.cexp.sub_const 1).mul_const (I^l)).unique he
  rw [hu,Prod.fst_zero,Complex.exp_zero,one_mul] at hz
  apply simple hl hρ v ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ Complex.I_ne_zero))
  exact (((h₃.ofReal_comp.const_mul (ρ^l)).neg).sub
    (((derivative_re h₁).ofReal_comp.add
      (h₂.ofReal_comp.mul_const I)).mul_const (polyDiff l ρ ρ))).unique hh

end Pole
end Auto

end CyclicDelay
