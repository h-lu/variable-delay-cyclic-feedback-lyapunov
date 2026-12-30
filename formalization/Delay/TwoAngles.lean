module

public import Delay.FixedCosine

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

theorem one_flat (h : ¬ angled d (1-z)) (hz : z.re^2+z.im^2 = 1)
    (hl : z.re < 1) : z.re = 2*d-1 := by
  unfold angled at h
  have he := not_not.mp h
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im] at he
  apply mul_left_cancel₀ (sub_ne_zero.mpr hl.ne)
  linear_combination he - (d-1)*hz

theorem two_negative (hd : d ∈ Ioo (1/2) 1) : Rotating 0 d (-1) := by
  have h₀ : d ∈ Ioo 0 1 := ⟨(by norm_num : (0:ℝ) < 1/2).trans hd.1,hd.2⟩
  let r := roll (d*(2*π))
  have hh : r.re < 1 := (rotation_re h₀).1
  have hp := Real.two_pi_pos
  have hr : r.re^2+r.im^2 = 1 := roll_square _
  by_cases ha : angled d (1-r)
  · refine ⟨0,2*π,hp,by simp [roll_zero],by rw [roll_two,roll_zero],?_,?_⟩
    · rw [mul_zero,roll_zero,Complex.sub_re,Complex.one_re];exact sub_pos.mpr hh
    intro _
    rw [mul_zero,roll_zero];exact ha
  have he := one_flat ha hr hh
  let s := 2*π + 2*π
  have hs : roll (d*s) = r*r := by rw [show s = 2*π+2*π from rfl,mul_add,roll_add]
  have ht : (roll (d*s)).re < 1 := by
    rw [hs,Complex.mul_re]
    nlinarith [hd.1]
  refine ⟨0,s,add_pos hp hp,by simp [roll_zero],by unfold s;rw [roll_add,roll_two,one_mul,
    roll_zero],?_,?_⟩
  · rw [mul_zero,roll_zero,Complex.sub_re,Complex.one_re];exact sub_pos.mpr ht
  intro _
  rw [mul_zero,roll_zero]
  by_contra hn
  have he' := one_flat hn (roll_square _) ht
  rw [hs,Complex.mul_re] at he'
  nlinarith [hd.1]

theorem conjugate_choice (hd : d ∈ Ioo (1/2) 1)
    (hz : z.re^2+z.im^2 = 1) (hw : w.re^2+w.im^2 = 1)
    (hl : -1 < w.re) (hr : w.re < 0) (hi : w.im ≠ 0) (he : w.re < z.re) :
    angled d (z-w) ∨ angled d (z-conj w) := by
  by_contra! h
  have h₁ := not_not.mp h.1
  have h₂ := not_not.mp h.2
  simp only [Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im] at h₁ h₂
  have h₃ : (1-d)*w.im*z.im = 0 := by linear_combination (h₁-h₂)/4
  have h₄ := (mul_eq_zero.mp h₃).resolve_left (mul_ne_zero (sub_ne_zero.mpr hd.2.ne') hi)
  have h₅ : z.re = 1 := by nlinarith
  rw [show z = 1 by exact Complex.ext h₅ h₄] at h
  have := one_flat h.1 hw (hr.trans zero_lt_one)
  linarith [hd.1]

theorem two_positive (hd : d ∈ Ioo (1/2) 1) : Rotating 0 d 1 := by
  have h₀ : d ∈ Ioo 0 1 := ⟨(by norm_num : (0:ℝ) < 1/2).trans hd.1,hd.2⟩
  obtain ⟨hl,_,hi,_,ht⟩ := roll_half h₀
  let r := roll (d*(-π))
  have hr : r = conj (roll (d*π)) := by unfold r;rw [mul_neg,roll_neg]
  have hn : r.re < 0 := by rw [hr,Complex.conj_re];exact ht hd.1
  have hm : r.im ≠ 0 := by rw [hr,Complex.conj_im];exact neg_ne_zero.mpr hi.ne
  have hl' : -1 < r.re := by rw [hr,Complex.conj_re];exact hl
  let x := (-π)+(-π)+(-π)
  have hx : roll x = -1 := by
    simp [x,roll_add,roll_neg,roll_pi]
  have hu : roll (d*x) = r*r*r := by unfold x;rw [mul_add,mul_add,roll_add,roll_add]
  have hw := roll_square (d*(-π))
  change r.re^2+r.im^2 = 1 at hw
  have he : r.re < (roll (d*x)).re := by
    rw [hu,Complex.mul_re,Complex.mul_re,Complex.mul_im]
    have hh := mul_pos (neg_pos.mpr hn) (sq_pos_of_ne_zero hm)
    linarith [congrArg (fun t => r.re*t) hw]
  have hδ : (↑(1:ℝ):ℂ)*roll x = -I^0 := by simp [hx]
  rcases conjugate_choice hd (roll_square _) hw hl' hn hm he with h|h
  · exact ⟨x,-π,by unfold x;linarith [Real.pi_pos],hδ,
      by simp [hx,roll_neg,roll_pi],by rw [Complex.sub_re];exact sub_pos.mpr he,fun _ => h⟩
  rw [hr,starRingEnd_self_apply] at h
  refine ⟨x,π,by unfold x;linarith [Real.pi_pos],hδ,by rw [hx,roll_pi],?_,fun _ => h⟩
  rw [hr,Complex.conj_re] at he
  rw [Complex.sub_re];exact sub_pos.mpr he

theorem two_angles (hd : d ∈ Ioo (1/2) 1) (hδ : δ = 1 ∨ δ = -1) :
    Rotating 0 d δ := by
  rcases hδ with rfl|rfl
  · exact two_positive hd
  exact two_negative hd

end Auto

end CyclicDelay
