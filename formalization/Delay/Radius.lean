module

public import Delay.ConeAngle

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Separation

variable {p : Parameters} {k : Constants} {w : RankBounds} {a s t r : ℝ}
  {x y : History c} {n : ℕ}

namespace System

variable (H : System c p k w)

/-- Push a single point on the line through x in direction y farther
into the sublevel at every step. No maximizer of a radius is needed. -/
theorem stretch (hn : Level c k.P n) (ha : a ≤ s) (ht : s+k.D+k.D ≤ t)
    (hi : H.Cone n a x) (he : x ≠ 0) (hh : H.Outside n t (H.U t a y))
    (hv : H.Cone n s (H.U s a x + r • H.U s a y)) :
    H.Cone n (s+k.D) (H.U (s+k.D) a x +
      (r * Real.exp (rate p k w * k.D)) • H.U (s+k.D) a y) := by
  have hs : s ≤ s+k.D := le_add_of_nonneg_right H.Dpos.le
  have hst : s ≤ t := by linarith [H.Dpos]
  have hz := H.sum_live (H.forward ha hi) (H.live ha hi he) (H.scale_out (H.backward ha hst hh) r)
  apply (H.strict_entry hn le_rfl hv hz ?_).2
  rw [map_add,map_smul,H.comp ha hs,H.comp ha hs,add_sub_add_left_eq_sub,
    H.rates.step,mul_add,mul_one,add_smul,add_sub_cancel_left,mul_comm r, mul_smul,norm_smul,
    Real.norm_eq_abs,abs_of_pos (div_pos (δpos w) H.rates.Apos)]
  have hb := H.angle_until hn (ha.trans hs) ht (H.forward (ha.trans hs) hi) hh r
  apply (mul_le_mul_of_nonneg_left hb (div_pos (δpos _) H.rates.Apos).le).trans
  rw [← mul_assoc,div_mul_cancel₀ _ H.rates.Apos.ne']

theorem radius_bound (hn : Level c k.P n) (ha : a ≤ s) (ht : s+k.D ≤ t)
    (hi : H.Cone n s (H.U s a x + r • H.U s a y)) (hh : H.Outside n t (H.U t a y))
    (hr : 0 < r) (he : H.U s a x ≠ 0) :
    ‖H.U s a y‖ / ‖H.U s a x‖ ≤ A p k w / r := by
  have hb := H.angle_until hn ha ht (H.neg hi) hh r
  rw [neg_add,add_assoc,neg_add_cancel,add_zero,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at hb
  exact (div_le_div_iff₀ (norm_pos_iff.mpr he) hr).mpr (by rwa [mul_comm])

theorem initial_radius (hn : Level c k.P n)
    (hi : H.Cone n a x) (he : x ≠ 0) (hr : 0 < r)
    (hb : r * (R p k * (‖y‖/‖x‖)) ≤ δ w) :
    H.Cone n (a+k.D) (H.U (a+k.D) a x + r • H.U (a+k.D) a y) := by
  have ht : a ≤ a+k.D := le_add_of_nonneg_right H.Dpos.le
  have hq := H.short_ratio ht (by linarith [H.Dpos]) hi he y
  apply (H.strict_entry hn le_rfl hi he ?_).2
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
    ← div_le_iff₀ (norm_pos_iff.mpr (H.live ht hi he)),mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hq hr.le).trans hb

def date (k : Constants) (a : ℝ) (j : ℕ) := a+k.D+j*k.D

theorem steps (hn : Level c k.P n) (hi : H.Cone n a x) (he : x ≠ 0)
    (hh : H.Outside n t (H.U t a y)) (hr : 0 < r)
    (hb : r * (R p k * (‖y‖/‖x‖)) ≤ δ w)
    (j : ℕ) (ht : date k a j+k.D ≤ t) :
    H.Cone n (date k a j) (H.U (date k a j) a x +
      (r * Real.exp (rate p k w * (j*k.D))) • H.U (date k a j) a y) := by
  induction j with
  | zero =>
    simpa [date] using H.initial_radius hn hi he hr hb
  | succ j ih =>
    have hj : date k a (j+1) = date k a j + k.D := by unfold date; push_cast; ring
    rw [hj] at ht ⊢
    rw [Nat.cast_succ,add_mul,one_mul,mul_add,Real.exp_add,← mul_assoc]
    exact H.stretch hn (by
      unfold date; have := H.Dpos; exact le_add_of_le_of_nonneg
        (le_add_of_nonneg_right this.le) (by positivity)) ht hi he hh
      (ih (by linarith [H.Dpos]))

end System


end CyclicDelay
