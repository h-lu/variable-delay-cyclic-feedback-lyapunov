module

public import Delay.StripExpansion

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
variable {S : ℕ → ℝ} {U V X Y : ℕ → ℂ} {u v : ℂ}

theorem pair_sq {a : ℝ} (ha : a < 0) (hu : u^2 = (a:ℂ)) :
    u.re = 0 ∧ u.im ≠ 0 := by
  have hr := congrArg Complex.re hu
  have hi := congrArg Complex.im hu
  simp only [sq,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] at hr hi
  have hn : u.im ≠ 0 := by intro hn;rw [hn] at hr;nlinarith
  exact ⟨(mul_eq_zero.mp (by linear_combination hi/2 : u.re*u.im = 0)).resolve_right hn,hn⟩

theorem Tangential.quadratic {P K : ℕ → ℝ} {a : ℝ}
    (h : Tangential S (fun n => (P n:ℂ)) (fun n => Y n^2-(K n:ℂ)*Y n) (a:ℂ))
    (hy : Tendsto Y along (𝓝 u)) (hu : u^2 = (a:ℂ)) (ha : a < 0) :
    Tendsto (fun n => S n * (‖Y n‖^2+P n)) along (𝓝 0) := by
  obtain ⟨b,hb⟩ := h.speed
  obtain ⟨hr,hi⟩ := pair_sq ha hu
  have he := to_imag (hb.mul (to_conj hy))
  rw [show ((b:ℂ)*Complex.I*a * conj u).im = 0 by simp [hr]] at he
  have hg : Tendsto (fun n => S n * (‖Y n‖^2 + P n) * (Y n).im) along (𝓝 0) := by
    have hk := he.neg
    rw [neg_zero] at hk
    apply hk.congr
    intro n
    rw [Complex.sq_norm]
    simp only [Complex.normSq_apply,sq,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have ht := hg.div (to_imag hy) hi
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards [(to_imag hy).eventually_ne hi] with n hn
  exact mul_div_cancel_right₀ _ hn

def second (c : Cycle) := sender (first c)
def third (c : Cycle) := sender (second c)

theorem second_val (c : Cycle) : (second c).val = 1 := by
  have he : (first c).val+1 < c.m := c.hm
  rw [second,sender,dite_eq_left he];rfl

theorem two_finish (hm : c.m = 2) (A B : Row c → ℂ) (hb : B (first c) = 0) :
    finish A B = A (first c)*A (lastRow c)-B (lastRow c) := by
  have he : lastRow c = sender (first c) := Fin.ext (by
    change c.m - 1 = (second c).val;rw [second_val,hm])
  have hn : first c ≠ lastRow c := by
    intro h;have hh := congrArg Fin.val h
    change 0 = c.m - 1 at hh;omega
  have hp : previous (lastRow c) = first c := by rw [he,prev_sender hn]
  have hg : conti A B (lastRow c) = A (first c) := by
    rw [he,conti_next _ _ hn,stepC,conti_first,hb];ring
  rw [finish,stepC,hg,hp,conti_first];ring

theorem four_finish (hm : c.m = 4) (A B : Row c → ℂ) (hb : B (first c) = 0) :
    finish A B = (A (first c)*A (second c)-B (second c)) *
      (A (third c)*A (lastRow c)-B (lastRow c)) -
      A (first c)*A (lastRow c)*B (third c) := by
  have hn : first c ≠ lastRow c := by
    intro h;have hh := congrArg Fin.val h
    change 0 = c.m - 1 at hh;omega
  have hl : (lastRow c).val = 3 := by change c.m-1 = 3;omega
  have hs : second c ≠ lastRow c := by
    intro h;have hh := congrArg Fin.val h;rw [hl,second_val] at hh;contradiction
  have ht : (third c).val = 2 := by rw [third,(successor_nonlast _ hs).1,second_val]
  have hh : third c ≠ lastRow c := fun he => by rw [he,hl] at ht;contradiction
  have he : lastRow c = sender (third c) := Fin.ext (by rw [hl,(successor_nonlast _ hh).1,ht])
  have he₁ : conti A B (second c) = A (first c) := by
    rw [second,conti_next _ _ hn,stepC,conti_first,hb];ring
  have he₂ : conti A B (third c) = A (second c)*A (first c) - B (second c) := by
    rw [third,conti_next _ _ hs,stepC,he₁,show previous (second c) = first c from prev_sender hn,
      conti_first,mul_one]
  rw [finish,stepC,he,conti_next _ _ hh,prev_sender hh,he₂,stepC,he₂,
    show previous (third c) = second c from prev_sender hs,he₁]
  ring

end Auto

end CyclicDelay
