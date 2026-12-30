module

public import Delay.RotatingPairs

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

namespace Separated
variable {S P S' P' : ℂ} {a b Q : ℝ}

def slope (d a : ℝ) := 1-(1-d)*a
def velocity (d a : ℝ) := a/slope d a

/-- The limiting feedback and closing terms at a fixed frequency multiple. -/
structure Balance (l : ℕ) (d κ t : ℝ) (u S P : ℂ) (a : ℝ) : Prop where
  pos : 0 < t
  minor : κ*P*Complex.exp (-u*d) = a*((t:ℂ)*I)^2
  closing : S*Complex.exp (-u) = (1-(a:ℂ))*((t:ℂ)*I)^(l+2)
  simple : slope d a ≠ 0

namespace Balance
variable (h : Balance l d κ t u S P a)
include h

theorem ratio :
    κ*P*Complex.exp (-u*d)/((t:ℂ)*I)^2 = (a:ℂ) := by
  rw [h.minor,mul_div_cancel_right₀ _ (pow_ne_zero _ <|
    mul_ne_zero (Complex.ofReal_ne_zero.mpr h.pos.ne') Complex.I_ne_zero)]

theorem root : residual l d S (κ*P) (t*I) u = 0 := by
  rw [residual,h.minor,h.closing,pow_add]
  ring

theorem deriv (hk : 0 < κ) {f : ℝ → ℂ} {k : ℝ → ℝ}
    (hf : f 0 = u) (h₀ : k 0 = κ) (h₁ : HasDerivAt f v 0) (h₂ : HasDerivAt k b 0)
    (he : HasDerivAt (fun s => residual l d S (k s*P) (t*I) (f s)) 0 0) :
    v = (velocity d a:ℂ)*(b/κ:ℝ) := by
  let r := (t:ℂ)*I
  have hr := mul_ne_zero (Complex.ofReal_ne_zero.mpr h.pos.ne') Complex.I_ne_zero
  have hκ := Complex.ofReal_ne_zero.mpr hk.ne'
  have hs := Complex.ofReal_ne_zero.mpr h.simple
  have hh := (((hasDerivAt_const (0:ℝ) (r^(l+2))).sub
    (((h₂.ofReal_comp.mul_const P).fun_mul
      (h₁.neg.mul_const (d:ℂ)).cexp).mul_const (r^l))).sub
    (h₁.neg.cexp.const_mul S)).unique he
  simp only [Pi.neg_apply,hf,h₀,zero_sub,r] at hh
  have hv : (κ:ℂ)*(slope d a:ℂ)*v = a*b := by
    apply mul_right_cancel₀ (pow_ne_zero (l+2) hr)
    rw [slope,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_one,pow_add]
    have hc := h.closing
    rw [pow_add] at hc
    linear_combination (κ:ℂ) * hh - (κ:ℂ)*v * hc -
      ((κ:ℂ)*v*d-b)*((t:ℂ)*I)^l * h.minor
  rw [velocity,Complex.ofReal_div,Complex.ofReal_div]
  field_simp
  linear_combination hv

theorem limit {T : ℕ → ℝ} (hy : Tendsto Y along atTop) (hκ : Tendsto H along (𝓝 κ))
    (hu : Tendsto U along (𝓝 u)) (ht : Tendsto (fun n => T n/Y n) along (𝓝 t))
    (hp : ∀ n, roll (d*T n) = P) (B : ℝ) :
    RateLimit l d (fun n => scaledGain l d B (Y n) (H n)) Y
      (fun n => placed l B (Y n) (T n) (U n)) t a := by
  have hr := placed_lim hy hu ht l B
  have hθ : Tendsto (fun n => roll (d*T n)) along (𝓝 P) := by simp [hp]
  refine ⟨hy,hr,h.pos,?_,?_⟩
  · rw [← h.ratio]
    exact feedback_limit hκ hθ hu hr h.pos
  simpa only [slope,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one] using
    Complex.ofReal_ne_zero.mpr h.simple

end Balance
end Separated
end Auto

end CyclicDelay
