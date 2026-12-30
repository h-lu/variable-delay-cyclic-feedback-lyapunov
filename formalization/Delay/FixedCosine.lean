module

public import Delay.Rotations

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

theorem roll_half (hd : d ∈ Ioo 0 1) :
    -1 < (roll (d*π)).re ∧ (roll (d*π)).re < 1 ∧
    (roll (d*π)).im < 0 ∧ ((roll (d*π)).re = 0 → d = 1/2) ∧
    (1/2 < d → (roll (d*π)).re < 0) := by
  have hp := Real.pi_pos
  have h0 := mul_pos hd.1 hp
  have h1 : d*π < π := mul_lt_of_lt_one_left hp hd.2
  have hx : d*π ∈ Icc (0:ℝ) π := ⟨h0.le,h1.le⟩
  have hy : π/2 ∈ Icc (0:ℝ) π := by constructor <;> linarith
  rw [roll_re,roll_im]
  refine ⟨Real.cos_pi ▸ Real.strictAntiOn_cos hx ⟨hp.le,le_rfl⟩ h1,
    Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl,hp.le⟩ hx h0,
    neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi h0 h1),?_,?_⟩
  · intro h
    have he := Real.strictAntiOn_cos.injOn hx hy (h.trans Real.cos_pi_div_two.symm)
    exact mul_right_cancel₀ hp.ne' (show d*π = 1/2*π by linarith)
  intro h
  rw [← Real.cos_pi_div_two]
  exact Real.strictAntiOn_cos hy hx (by linarith [mul_lt_mul_of_pos_right h hp])

theorem roll_double (x : ℝ) : roll (x*(2*π)) = roll (x*π)^2 := by
  rw [two_mul,mul_add,roll_add,sq]

theorem rotation_re (hd : d ∈ Ioo 0 1) :
    (roll (d*(2*π))).re < 1 ∧ ((roll (d*(2*π))).im = 0 → d = 1/2) := by
  obtain ⟨_,_,hi,hz,_⟩ := roll_half hd
  rw [roll_double,sq,Complex.mul_re,Complex.mul_im]
  constructor
  · nlinarith [roll_square (d*π)]
  intro h
  apply hz
  exact (mul_eq_zero.mp (by nlinarith : (roll (d*π)).re*(roll (d*π)).im = 0)).resolve_right hi.ne

theorem same_real (hl : 0 < l) (h : ¬ Rotating l d δ)
    (hx : (δ:ℂ)*roll x = -I^l) (hy : roll y = roll x) :
    (roll (d*x)).re ≤ (roll (d*y)).re := by
  by_contra! hn
  obtain ⟨u,hu,he,ht⟩ := roll_shift d y
  obtain ⟨n,h₁,h₂⟩ := ((hu.eventually (eventually_gt_atTop x)).and
    ((to_real ht).eventually (gt_mem_nhds hn))).exists
  exact h ⟨x,u n,h₁,hx,(he n).trans hy,by rw [Complex.sub_re];exact sub_pos.mpr h₂,
    fun e => (hl.ne' e).elim⟩

theorem fixed_cosine (hl : 0 < l) (hd : d ∈ Ioo 0 1)
    (hδ : δ = 1 ∨ δ = -1) (h : ¬ Rotating l d δ) :
    d = 1/2 ∧ (δ:ℂ) = I^l := by
  obtain ⟨x,hx⟩ := roll_start hδ l
  have hs (y) (hy : roll y = roll x) : (roll (d*y)).re = (roll (d*x)).re :=
    le_antisymm (same_real hl h (by rw [hy,hx]) hy.symm) (same_real hl h hx hy)
  have h₁ := hs (x+2*π) (by rw [roll_add,roll_two,mul_one])
  have h₂ := hs (x-2*π) (by rw [roll_sub,roll_two,map_one,mul_one])
  rw [mul_add,roll_add,Complex.mul_re] at h₁
  rw [mul_sub,roll_sub,Complex.mul_re,Complex.conj_re,Complex.conj_im] at h₂
  have h₃ := (rotation_re hd).1
  have h₀ : (roll (d*x)).re = 0 :=
    (mul_eq_zero.mp (show (roll (d*x)).re*((roll (d*(2*π))).re-1) = 0 by linarith)).resolve_right
      (sub_ne_zero.mpr h₃.ne)
  have h₄ := roll_square (d*x)
  rw [h₀,zero_pow (by decide : 2 ≠ 0),zero_add] at h₄
  have hi : (roll (d*x)).im ≠ 0 := fun he => by rw [he] at h₄;norm_num at h₄
  have hd' := (rotation_re hd).2 ((mul_eq_zero.mp
    (show (roll (d*x)).im*(roll (d*(2*π))).im = 0 by linarith)).resolve_left hi)
  have he : roll x = -1 := by
    conv_lhs => rw [show x = d*x+d*x by rw [hd'];ring,roll_add]
    apply Complex.ext <;> simp [h₀,show (roll (d*x)).im*(roll (d*x)).im = 1 by rwa [← sq]]
  rw [he,mul_neg_one] at hx
  exact ⟨hd',neg_injective hx⟩

end Auto

end CyclicDelay
