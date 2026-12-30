module

public import Delay.Rates

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Separation
variable {p : Parameters} {k : Constants} {w : RankBounds} {s t a : ℝ}
  {x y z : History c} {n : ℕ}

namespace System

variable (H : System c p k w)

/-- On intervals of length at most 2D, compare expansion relative
to the nonzero history in the sublevel. -/
theorem short_ratio (ht : s ≤ t) (hl : t-s ≤ 2*k.D)
    (hi : H.Cone n s x) (he : x ≠ 0) (y : History c) :
    ‖H.U t s y‖ / ‖H.U t s x‖ ≤ R p k * (‖y‖/‖x‖) := by
  rw [R,div_mul_div_comm]
  exact div_le_div₀ (mul_nonneg (Gpos _ _).le (norm_nonneg _)) (H.grow ht hl _)
    (mul_pos H.rates.positive (norm_pos_iff.mpr he)) (H.lower ht H.rates.two hl hi)

theorem strict_entry (hn : Level c k.P n) (ht : s+k.D ≤ t) (hi : H.Cone n s x)
    (he : x ≠ 0) (hh : ‖y - H.U t s x‖ ≤ δ w * ‖H.U t s x‖) :
    y ≠ 0 ∧ H.Cone n t y := by
  have hp := norm_pos_iff.mpr (H.live (by linarith [H.Dpos] : s ≤ t) hi he)
  refine ⟨?_,H.strong hn ht hi he (hh.trans
    (mul_le_mul_of_nonneg_right (δκ w) hp.le))⟩
  rintro rfl
  rw [zero_sub,norm_neg] at hh
  exact (mul_lt_of_lt_one_left hp (δlt w)).not_ge hh

/-- Avoidance after D forces a uniform lower bound on the distance
to every history in the cone. This includes extinction after D. -/
theorem angle_first (hn : Level c k.P n) (hi : H.Cone n s x)
    (hh : H.Outside n (s+k.D) (H.U (s+k.D) s y)) :
    ‖x‖ ≤ (R p k / δ w) * ‖x+y‖ := by
  by_cases he : x = 0
  · rw [he,norm_zero]
    exact mul_nonneg (div_pos H.rates.Rpos (δpos w)).le (norm_nonneg _)
  have ht := (le_add_of_nonneg_right H.Dpos.le : s ≤ s+k.D)
  have hl : s+k.D-s ≤ 2*k.D := by linarith [H.Dpos]
  have hv := H.scale_out hh (-1)
  rw [neg_one_smul] at hv
  have hneg : δ w * ‖H.U (s+k.D) s x‖ < ‖H.U (s+k.D) s (x+y)‖ := by
    by_contra! h
    refine hv (H.strict_entry hn le_rfl hi he ?_)
    rw [neg_sub_left,norm_neg,← map_add]
    exact h
  have hb := (lt_div_iff₀ (norm_pos_iff.mpr (H.live ht hi he))).mpr hneg
  have hr := hb.trans_le (H.short_ratio ht hl hi he (x+y))
  rw [← mul_div_assoc,lt_div_iff₀ (norm_pos_iff.mpr he)] at hr
  rw [div_mul_eq_mul_div,le_div_iff₀ (δpos w),mul_comm]
  exact hr.le

theorem angle (hn : Level c k.P n) (hi : H.Cone n s x)
    (hh : H.Outside n (s+k.D) (H.U (s+k.D) s y)) :
    ‖x‖ ≤ A p k w * ‖x+y‖ ∧ ‖y‖ ≤ A p k w * ‖x+y‖ := by
  have he := H.angle_first hn hi hh
  rw [A,add_mul,one_mul]
  exact ⟨he.trans (le_add_of_nonneg_right (norm_nonneg _)),by
    have hb := norm_sub_le (x+y) x
    rw [add_sub_cancel_left] at hb
    linarith⟩

theorem angle_until (hn : Level c k.P n) (ha : a ≤ s) (ht : s+k.D ≤ t)
    (hi : H.Cone n s x) (hh : H.Outside n t (H.U t a y)) (b : ℝ) :
    ‖b • H.U s a y‖ ≤ A p k w * ‖x+b • H.U s a y‖ := by
  apply (H.angle hn hi ?_).2
  rw [map_smul,H.comp ha (le_add_of_nonneg_right H.Dpos.le)]
  exact H.scale_out (H.backward (by linarith [H.Dpos]) ht hh) b

end System


end CyclicDelay
