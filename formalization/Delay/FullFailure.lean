module

public import Delay.PoleTwist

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

theorem pole_near_minus_one (hl : 2 < l) :
    ∃ ρ : ℂ, ρ.re < 0 ∧ 0 ≤ ρ.im ∧ ρ^l = -(-1:ℂ)^l := by
  have hp := Real.pi_pos
  have hl' : (2:ℝ) < l := by exact_mod_cast hl
  have h₀ : 0 < (l:ℝ) := by linarith
  have hh : 0 < π/l := div_pos hp h₀
  have h₁ := div_lt_div_of_pos_left hp (by norm_num) hl'
  have h₂ : π/l < π := by linarith
  have hc := Real.strictAntiOn_cos (show π/l ∈ Icc 0 π from ⟨hh.le,h₂.le⟩)
    (show π/2 ∈ Icc 0 π by constructor <;> linarith) h₁
  rw [Real.cos_pi_div_two] at hc
  refine ⟨-1*roll (π/l),?_,?_,?_⟩
  · simpa only [neg_one_mul,Complex.neg_re,roll_re] using neg_neg_of_pos hc
  · rw [neg_one_mul,Complex.neg_im,roll_im,neg_neg]
    exact (Real.sin_pos_of_pos_of_lt_pi hh h₂).le
  rw [mul_pow,← roll_nat,mul_div_cancel₀ _ h₀.ne',roll_pi,mul_neg_one]

theorem pole_other (hδ : δ = 1 ∨ δ = -1) (h : (δ:ℂ) ≠ (-1:ℂ)^l) :
    ∃ ρ : ℂ, ρ.re < 0 ∧ 0 ≤ ρ.im ∧ ρ^l = -(δ:ℂ) := by
  refine ⟨-1,by simp,by simp,?_⟩
  have he : ((-1:ℂ)^l)^2 = (δ:ℂ)^2 := by
    rw [← pow_mul,mul_comm, pow_mul,neg_sq,one_pow,one_pow]
    rcases hδ with e|e <;> simp [e]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left (Ne.symm h)

theorem full_delay (hB : 0 < B) (hδ : δ = 1 ∨ δ = -1) (hl : 0 < l)
    (hex : ¬(l = 1 ∧ δ = -1)) : Abundant l 1 (δ*B) := by
  by_cases h : (δ:ℂ) = (-1:ℂ)^l
  · by_cases he : 2 < l
    · obtain ⟨ρ,hr,hi,hp⟩ := pole_near_minus_one he
      rw [← h] at hp
      exact Pole.abundant hl hr hi hp hB
    rcases (by omega : l = 1 ∨ l = 2) with e | e
    · rw [e,pow_one] at h
      exact (hex ⟨e,by exact_mod_cast h⟩).elim
    rw [e,neg_sq,one_pow] at h
    rw [e,show δ = 1 by exact_mod_cast h]
    exact Separated.four_full hB
  obtain ⟨ρ,hr,hi,hp⟩ := pole_other hδ h
  exact Pole.abundant hl hr hi hp hB

end Auto

end CyclicDelay
