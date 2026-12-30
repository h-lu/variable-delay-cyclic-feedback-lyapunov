module

public import Delay.FourRows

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

def frozenMinor (q : Coeff c) (η : Arguments c) (i : Row c) := (retained q η i:ℂ)

theorem frozen_first (q : Coeff c) (η : Arguments c) : frozenMinor q η (first c) = 0 := by
  simp [frozenMinor,retained,gain_zero]

def doubleMinor (q : Coeff c) (η : Arguments c) :=
  retained q η (second c)*retained q η (lastRow c)
def sumMinor (q : Coeff c) (η : Arguments c) :=
  retained q η (second c) + retained q η (third c) + retained q η (lastRow c)

def principal (q : Coeff c) (η : Arguments c) (w : ℂ) :=
  finish (fun _ : Row c => w) (frozenMinor q η)

theorem two_principal (hm : c.m = 2) (q : Coeff c) (η : Arguments c) (w : ℂ) :
    principal q η w = w^c.m - (retained q η (lastRow c):ℂ) := by
  rw [principal,two_finish hm _ _ (frozen_first _ _),show w^c.m = w*w by rw [hm,sq]]
  rfl

theorem four_principal (hm : c.m = 4) (q : Coeff c) (η : Arguments c) (w : ℂ) :
    principal q η w = ((w^2)^2 - (sumMinor q η:ℂ)*w^2) - (-(doubleMinor q η:ℂ)) := by
  rw [principal,four_finish hm _ _ (frozen_first _ _)]
  simp only [frozenMinor,sumMinor,doubleMinor,Complex.ofReal_add,Complex.ofReal_mul]
  ring

def RadiusEstimate (η : Arguments c) (Z : ℕ → ℂ) (R : ℕ → ℝ) :=
  Tendsto (fun n => ‖Z n‖ * (‖anchor η (Z n)‖^c.m - R n)) along (𝓝 0)

variable {R : ℕ → ℝ} {a : ℝ}

theorem radius_estimate (ha : a ≠ 0)
    (h : Tangential (fun n => ‖Z n‖) (fun n => (R n:ℂ))
      (fun n => anchor η (Z n)^c.m) (a:ℂ)) :
    RadiusEstimate η Z (fun n => |R n|) := by
  have he := (h.modulus (Complex.ofReal_ne_zero.mpr ha)).neg
  rw [neg_zero] at he
  apply he.congr
  intro n
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs]
  ring

theorem four_estimate (hm : c.m = 4) (ha : a < 0)
    (hv : VanishingGains b J Q)
    (he : Tendsto (fun n => anchor η (Z n)) along (𝓝 z)) (hw : z^c.m = (a:ℂ))
    (h : Tangential (fun n => ‖Z n‖) (fun n => (fullGain (Q n):ℂ))
      (fun n => principal (Q n) η (anchor η (Z n))) (a:ℂ)) :
    RadiusEstimate η Z (fun n => doubleMinor (Q n) η - fullGain (Q n)) := by
  simp only [four_principal hm] at h
  have hd : Tendsto (fun n => -(doubleMinor (Q n) η:ℂ)) along (𝓝 0) := by
    simpa only [doubleMinor,zero_mul,Complex.ofReal_zero,neg_zero]
      using ((hv.retained_limit η (second c)).mul (hv.retained_limit η (lastRow c))).ofReal.neg
  have hh := h.shift hd
  have hw' : (z^2)^2 = (a:ℂ) := by rw [← pow_mul,show 2*2 = c.m by omega,hw]
  simp only [← sub_eq_add_neg,← Complex.ofReal_sub] at hh
  have ht := hh.quadratic (he.pow 2) hw' ha
  apply ht.congr
  intro n
  rw [norm_pow,← pow_mul,show 2*2 = c.m by omega]
  ring

end Auto

end CyclicDelay
