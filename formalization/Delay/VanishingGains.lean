module

public import Delay.RowElimination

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

structure VanishingGains (b : Bounds) (J : Set (Link c)) (Q : ℕ → Coeff c) : Prop where
  bounds : ∀ n, ConstantCase b J (Q n)
  tiny : ∀ n, Tiny J (Q n) (small n)

namespace VanishingGains
variable {Q : ℕ → Coeff c} (h : VanishingGains b J Q)
include h

theorem diagonal (i : Row c) : ∃ a : ℝ, Tendsto (fun n => (Q n).a i 0) along (𝓝 a) := by
  obtain ⟨a,_,ha⟩ := compact_limit (u := fun n => (Q n).a i 0) isCompact_Icc
    (Eventually.of_forall fun n => (h.bounds n).a i)
  exact ⟨a,ha⟩

theorem positive (i : Row c) : ∃ a : ℝ, 0 < a ∧ Tendsto (fun n => (Q n).b i 0) along (𝓝 a) := by
  obtain ⟨a,ha,hh⟩ := compact_limit (u := fun n => (Q n).b i 0) isCompact_Icc
    (Eventually.of_forall fun n => (h.bounds n).bval i)
  exact ⟨a,b.hβ.trans_le ha.1,hh⟩

theorem signed (i : Row c) : ∃ a : ℝ, a ≠ 0 ∧ Tendsto (fun n => forward (Q n) i) along (𝓝 a) := by
  obtain ⟨a,ha,hg⟩ := h.positive i
  exact ⟨_,mul_ne_zero (show rowSign i ≠ 0 from abs_pos.mp (by rw [rowSign_abs];exact one_pos))
    ha.ne',hg.const_mul _⟩

theorem back (j : Link c) : Tendsto (fun n => (Q n).back j 0) along (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small_zero
    (fun n => ((h.bounds n).back j).1) (fun n => (h.bounds n).small (small_pos n).le (h.tiny n) j)

theorem backward (i : Row c) : Tendsto (fun n => reverse (Q n) i) along (𝓝 0) := by
  by_cases hi : i.val = 0
  · simp only [reverse,backCoeff,dite_eq_left hi];exact tendsto_const_nhds
  simp only [reverse,backCoeff,dite_eq_right hi]
  exact h.back _

theorem at_zero (η : Arguments c) (i : Row c) :
    ∃ a : ℂ, Tendsto (fun n => atZero (Q n) η i) along (𝓝 a) := by
  obtain ⟨a,ha,hg⟩ := h.signed i
  exact ⟨_,(hg.ofReal.inv₀ (Complex.ofReal_ne_zero.mpr ha)).const_mul _⟩

theorem finish_zero (hp : ∃ j, 0 < lag η j 0) :
    Tendsto (fun n => finish (frozenA (Q n) η) (frozenB (Q n) η)) along (𝓝 0) := by
  choose A hA using h.at_zero η
  choose d hd using h.diagonal
  have h₁ (i) : Tendsto (fun n => frozenA (Q n) η i) along (𝓝 (A i * (0-(d i:ℂ)))) :=
    (hA i).mul ((hd i).ofReal.const_sub _)
  have h₂ (i) : Tendsto (fun n => frozenB (Q n) η i) along (𝓝 ((0:Row c → ℂ) i)) := by
    simpa only [frozenB,Complex.ofReal_zero,mul_zero,Pi.zero_apply] using (hA i).mul (h.backward i).ofReal
  have hl := finish_limit h₁ h₂
  obtain ⟨j,hj⟩ := hp
  have hr : A (receiver j) = 0 := by
    apply tendsto_nhds_unique (hA _)
    simp only [atZero,sender_receiver,delay,ite_eq_right hj.ne',zero_mul]
    exact tendsto_const_nhds
  rw [conti_zero _ ⟨receiver j,by rw [hr,zero_mul]⟩] at hl
  exact hl

end VanishingGains

theorem extinction_common (b : Bounds) (J : Set (Link c)) (hd : ∀ j, Static (lag η j))
    (hp : ∃ j, 0 < lag η j 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q, ConstantCase b J q → Tiny J q ε → ZeroFrom q η := by
  by_contra! he
  choose Q hQ ht hz using fun n => he (small n) (small_pos n)
  have h : VanishingGains b J Q := ⟨hQ,ht⟩
  obtain ⟨n,hn⟩ := ((h.finish_zero hp).eventually_ne zero_ne_one).exists
  exact hz n (zero_from_closure (hQ n) hd hn)

end Auto

end CyclicDelay
