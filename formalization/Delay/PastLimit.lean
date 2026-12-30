module

public import Delay.AdvancePlane

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Separation
variable {p : Parameters} {k : Constants} {w : RankBounds} {s t a : ℝ}
  {x y : History c} {n : ℕ}

namespace System

variable (H : System c p k w)

theorem P_bounds (hn : Level c k.P n) (a s : ℝ) (x : History c) :
    ‖H.P hn a s x‖ ≤ A p k w * ‖x‖ ∧ ‖x - H.P hn a s x‖ ≤ A p k w * ‖x‖ := by
  have hh := H.angle_slow hn ((H.past_full hn a s).inside _ (H.projected hn a s x))
    (H.residual hn a s x)
  rwa [add_sub_cancel] at hh

theorem P_close (hn : Level c k.P n) (ha : a ≤ s) (ht : s ≤ t) (hi : H.Cone n s x) :
    ‖H.U t s x - H.P hn a t (H.U t s x)‖ ≤
      decay p k w (t-s) * A p k w * ‖H.U t s x‖ := by
  rw [H.P_comm hn ha ht,← map_sub]
  by_cases he : x = 0
  · simp [he]
  have hh := H.separates_mul hn ht hi he
    ((H.mem_slow hn).mp (H.residual hn a s x) _ ht)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr he)
  apply hh.trans
  have hd := (H.rates.decay_pos (t-s)).le
  calc
    _ ≤ decay p k w (t-s) * (A p k w * ‖x‖) * ‖H.U t s x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (H.P_bounds hn a s x).2 hd)
        (norm_nonneg _)
    _ = _ := by ring

theorem projections_close (hn : Level c k.P n) (ha : a ≤ s) (ht : s ≤ t) (x : History c) :
    dist (H.P hn a t x) (H.P hn s t x) ≤
      decay p k w (t-s) * A p k w * (A p k w * ‖x‖) := by
  have he : H.P hn a t (H.P hn s t x) = H.P hn a t x := by
    have hh := H.P_kills hn a (H.residual hn s t x)
    rw [map_sub] at hh
    exact (sub_eq_zero.mp hh).symm
  obtain ⟨y,hy,hy'⟩ := (H.past_mem ht).mp (H.projected hn s t x)
  have hh := H.P_close hn ha ht (H.seed_in hn hy)
  rw [hy',he] at hh
  rw [dist_comm,dist_eq_norm]
  exact hh.trans (mul_le_mul_of_nonneg_left (H.P_bounds hn s t x).1
    (mul_pos (H.rates.decay_pos _) H.rates.Apos).le)

def projectionSeq (hn : Level c k.P n) (t : ℝ) (x : History c) (i : ℕ) :=
  H.P hn (-i) t x

theorem past_time (t : ℝ) : ∀ᶠ i : ℕ in atTop, -(i:ℝ) ≤ t :=
  (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-t))).mono
    fun _ h => neg_le.mp h

include H in
theorem past_decay (t : ℝ) :
    Tendsto (fun i : ℕ => decay p k w (t- -(i:ℝ))) atTop (𝓝 0) := by
  apply H.rates.decay_zero.comp
  simp only [sub_neg_eq_add]
  exact tendsto_atTop_add_const_left atTop t tendsto_natCast_atTop_atTop

theorem projection_limit (hn : Level c k.P n) (t : ℝ) (x : History c) :
    ∃ z, Tendsto (H.projectionSeq hn t x) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε he
  have hz := ((H.past_decay t).mul_const (A p k w)).mul_const (A p k w*‖x‖)
  rw [zero_mul,zero_mul] at hz
  obtain ⟨j,hj,hh⟩ := ((past_time t).and (hz.eventually_lt_const he)).exists
  exact ⟨j,fun i hi => (H.projections_close hn (neg_le_neg (Nat.cast_le.mpr hi)) hj x).trans_lt hh⟩

end System


end CyclicDelay
