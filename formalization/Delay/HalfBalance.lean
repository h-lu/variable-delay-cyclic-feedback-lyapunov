module

public import Delay.FourFull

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

theorem half_values (hl : 2 < l) :
    ∃ t a b : ℝ, 0 < t ∧ 2 < a ∧ 0 < b ∧ b < 2 ∧ a = 9*b ∧
      1/t^2 = a-1 ∧ 1/t^2 = (b-1)*(3:ℝ)^l*9 := by
  have hh : 2 < (3:ℝ)^l := by
    have he : (3:ℝ)^1 ≤ 3^l := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at he
    linarith
  let t := Real.sqrt ((1-1/(3:ℝ)^l)/8)
  have hp : 0 < (3:ℝ)^l := by positivity
  have h₁ : 0 < 1-1/(3:ℝ)^l := sub_pos.mpr (by rw [div_lt_iff₀ hp];linarith)
  have ht : 0 < t := Real.sqrt_pos_of_pos (by positivity)
  have ht' : t^2 = (1-1/(3:ℝ)^l)/8 := Real.sq_sqrt (by positivity)
  have ht₁ : t^2 < 1 := by linarith [one_div_pos.mpr hp]
  have ht₂ : 1 < 17*t^2 := by
    have : 1/(3:ℝ)^l < 1/2 := by rw [div_lt_div_iff₀ hp (by norm_num : (0:ℝ) < 2)];linarith
    linarith
  let a := 1+1/t^2
  have ha : 2 < a := by
    have hh' : 1 < 1/t^2 := by rw [lt_div_iff₀ (by positivity : 0 < t^2)];linarith
    unfold a
    linarith
  have ha' : a < 18 := by
    have hh' : 1/t^2 < 17 := (div_lt_iff₀ (by positivity : 0 < t^2)).mpr ht₂
    unfold a
    linarith
  refine ⟨t,a,a/9,ht,ha,by linarith,by linarith,by ring,by unfold a;ring,?_⟩
  unfold a
  field_simp at ht' ⊢
  linear_combination ht'

def half_offset (t : ℝ) : ℂ := 2*(Real.log t:ℂ)

theorem half_exp (ht : 0 < t) :
    Complex.exp (-half_offset t*(↑(1/2:ℝ):ℂ)) = (t:ℂ)⁻¹ ∧
    Complex.exp (-half_offset t) = (↑(1/t^2:ℝ):ℂ) := by
  have he := log_exp_neg ht
  unfold half_offset
  push_cast
  constructor
  · convert he using 2;ring
  rw [show -(2*(Real.log t:ℂ)) = -Real.log t + -(Real.log t:ℂ) by ring,
    Complex.exp_add,he,one_div,← inv_pow,sq]

theorem half_first (ht : 0 < t) (ha : 2 < a) (he : 1/t^2 = a-1) :
    Balance l (1/2) (a*t) 1 (half_offset t) (I^l) (-1) a := by
  have hn := Complex.ofReal_ne_zero.mpr ht.ne'
  refine ⟨one_pos,?_,?_,by unfold slope;linarith⟩
  · rw [(half_exp ht).1,Complex.ofReal_one,one_mul,Complex.I_sq,Complex.ofReal_mul]
    field_simp
  rw [(half_exp ht).2,he,Complex.ofReal_one,one_mul,pow_add,Complex.I_sq]
  push_cast
  ring

theorem half_second (ht : 0 < t) (hb : b < 2) (ha : a = 9*b)
    (he : 1/t^2 = (b-1)*(3:ℝ)^l*9) :
    Balance l (1/2) (a*t) 3 (half_offset t) (I^l) (-1) b := by
  have hn := Complex.ofReal_ne_zero.mpr ht.ne'
  refine ⟨by norm_num,?_,?_,by unfold slope;linarith⟩
  · rw [(half_exp ht).1,ha,mul_pow,Complex.I_sq]
    push_cast
    field_simp
    ring
  rw [(half_exp ht).2,he,mul_pow,pow_add,pow_add,Complex.I_sq]
  push_cast
  ring

end Separated
end Auto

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

theorem half (hl : 2 < l) (hB : 0 < B) (hδ : (δ:ℂ) = I^l) :
    Abundant l (1/2) (δ*B) := by
  obtain ⟨t,a,b,ht,ha,hb,hb',ha',hx,hy⟩ := half_values hl
  have ha₀ : 0 < a := by linarith
  let Y := fun n => 2*(harmonic n+π)
  have hY : Tendsto Y along atTop := odd_large.const_mul_atTop (by norm_num)
  have hs (n) : roll (Y n) = 1 := by
    rw [show Y n = 2*(harmonic n+π) from rfl,two_mul,roll_add,odd_neg,neg_mul_neg,one_mul]
  have hp (n) : roll (1/2*Y n) = -1 := by
    rw [show 1/2*Y n = harmonic n+π by unfold Y;ring,odd_neg]
  let T := fun n => 3*Y n
  have he (n) : roll (T n) = 1 := by
    rw [show T n = Y n+Y n+Y n by unfold T;ring,roll_add,roll_add,hs,one_mul,one_mul]
  have hf (n) : roll (1/2*T n) = -1 := by
    rw [show 1/2*T n = 1/2*Y n+Y n by unfold T;ring,roll_add,hp,hs,mul_one]
  have hT : Tendsto (fun n => T n/Y n) along (𝓝 3) := by
    simpa only [T,add_zero] using affine_lim hY 3 0
  have h₁ : velocity (1/2) a < 0 :=
    div_neg_of_pos_of_neg ha₀ (by unfold slope;linarith)
  have h₂ : 0 < velocity (1/2) b := div_pos hb (by unfold slope;linarith)
  exact abundant (by omega) (by have : (2:ℝ) < l := by exact_mod_cast hl
                                linarith) hB (mul_pos ha₀ ht) (by norm_num)
    (half_first ht ha hx) (half_second ht hb' ha' hy) h₁ h₂ hY hT
    (fun n => by rw [hs,hδ,mul_one]) hp (fun n => by rw [he,hδ,mul_one]) hf

end Separated
end Auto

namespace Auto
open Asymptotic
open scoped ComplexConjugate
variable {l : ℕ} {K d C B τ p ε : ℝ} {z w : ℂ}

open scoped Real
open Complex (I)
variable {δ x y : ℝ}

variable {u v : ℂ} {κ g t R : ℝ} {Y H : ℕ → ℝ} {U V : ℕ → ℂ}

variable {θ φ : ℂ} {Z W : ℕ → ℂ} {G : ℕ → ℝ}

theorem partial_delay (hd : 1/((l:ℝ)+2) < d) (ht : d < 1) (hB : 0 < B)
    (hδ : δ = 1 ∨ δ = -1) (hex : ¬(l = 2 ∧ δ = -1 ∧ d = 1/2)) :
    Abundant l d (δ*B) := by
  have hm : 0 < (l:ℝ)+2 := by positivity
  have hr := (div_lt_iff₀' hm).mp hd
  by_cases h : Rotating l d δ
  · exact h.abundant hB hr
  have hn : l ≠ 0 := by
    intro he
    subst l
    exact h (two_angles ⟨by simpa using hd,ht⟩ hδ)
  have hp := (div_pos one_pos hm).trans hd
  obtain ⟨rfl,he⟩ := fixed_cosine (Nat.pos_of_ne_zero hn) ⟨hp,ht⟩ hδ h
  apply Separated.half _ hB he
  by_contra! hl
  rcases (by omega : l = 1 ∨ l = 2) with e | e
  · rw [e,pow_one] at he
    simpa using congrArg Complex.im he
  rw [e,Complex.I_sq] at he
  exact hex ⟨e,by exact_mod_cast he,rfl⟩

end Auto

end CyclicDelay
