module

public import Delay.Radius

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Separation
variable {p : Parameters} {k : Constants} {w : RankBounds} {a s t u q : ℝ}
  {x y : History c} {n : ℕ}

theorem Rates.combine (hr : Rates p k w) (hq : 0 < q) (ht : t-a ≤ u+3*k.D) :
    R p k * (A p k w / (δ w / (R p k * q) * Real.exp (rate p k w * u))) ≤
      decay p k w (t-a) * q := by
  have hδ := δpos w
  have hR := hr.Rpos
  have he := Real.exp_pos (rate p k w*u)
  calc
    _ = prefactor p k w * Real.exp (-rate p k w*u) * q := by
      rw [neg_mul,Real.exp_neg,prefactor]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (add_pos hr.Apos hR).le) (Real.exp_pos _).le).trans
      (hr.local_le ht)) hq.le

namespace System

variable (H : System c p k w)
include H

theorem last_step (ht : 2*k.D ≤ t-a) :
    ∃ j : ℕ, a ≤ date k a j ∧ date k a j+k.D ≤ t ∧ t-date k a j ≤ 2*k.D ∧
      t-a ≤ j*k.D+3*k.D := by
  let z := (t-a-2*k.D)/k.D
  have hp : 0 ≤ z := div_nonneg (sub_nonneg.mpr ht) H.Dpos.le
  have hl := (le_div_iff₀ H.Dpos).mp (Nat.floor_le hp)
  have hu := (div_lt_iff₀ H.Dpos).mp (Nat.lt_floor_add_one z)
  have hh : 0 ≤ (⌊z⌋₊:ℝ)*k.D := mul_nonneg (Nat.cast_nonneg _) H.Dpos.le
  refine ⟨⌊z⌋₊,?_⟩
  unfold date z at *
  constructor
  · linarith [H.Dpos]
  refine ⟨by linarith,by linarith,by linarith⟩

theorem separate (hn : Level c k.P n) (ht : a ≤ t) (hi : H.Cone n a x) (he : x ≠ 0)
    (hh : H.Outside n t (H.U t a y)) :
    ‖H.U t a y‖ / ‖H.U t a x‖ ≤ decay p k w (t-a) * (‖y‖/‖x‖) := by
  rcases le_total (t-a) (2*k.D) with hl|hl
  · apply (H.short_ratio ht hl hi he y).trans
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (norm_nonneg _) (norm_nonneg _))
    exact le_trans (by linarith [H.rates.Apos,H.rates.pref_pos])
      (H.rates.short (d := t-a) (by linarith [H.Dpos]))
  by_cases hy : y = 0
  · simp [hy]
  have hq := div_pos (norm_pos_iff.mpr hy) (norm_pos_iff.mpr he)
  have hp := mul_pos H.rates.Rpos hq
  have hr := div_pos (δpos w) hp
  obtain ⟨j,ha,hj,hb,hu⟩ := H.last_step hl
  have hst : date k a j ≤ t := by linarith [H.Dpos]
  have hs := H.steps hn hi he hh hr (div_mul_cancel₀ _ hp.ne').le j hj
  have hx := H.live ha hi he
  have hv := H.radius_bound hn ha hj hs hh (mul_pos hr (Real.exp_pos _)) hx
  have hm := H.short_ratio hst hb (H.forward ha hi) hx (H.U (date k a j) a y)
  rw [H.comp ha hst,H.comp ha hst] at hm
  exact hm.trans ((mul_le_mul_of_nonneg_left hv H.rates.Rpos.le).trans
    (H.rates.combine hq hu))

theorem separates_mul (hn : Level c k.P n) (ht : a ≤ t) (hi : H.Cone n a x) (he : x ≠ 0)
    (hh : H.Outside n t (H.U t a y)) :
    ‖H.U t a y‖ * ‖x‖ ≤ decay p k w (t-a) * ‖y‖ * ‖H.U t a x‖ := by
  have h := H.separate hn ht hi he hh
  rw [← mul_div_assoc] at h
  exact (div_le_div_iff₀ (norm_pos_iff.mpr (H.live ht hi he)) (norm_pos_iff.mpr he)).mp h

end System


end CyclicDelay
