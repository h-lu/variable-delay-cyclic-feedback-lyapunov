module

public import Delay.Trim

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation

/-- Duration for a search for an ordinary cut. -/
def searchTime (c : Cycle) (k : ℕ) := ((k:ℝ)+1)*(5*breadth c)

theorem searchTime_pos (c : Cycle) (k : ℕ) : 0 < searchTime c k := by
  have := breadth_pos c
  unfold searchTime
  positivity

variable {p : Parameters} {η : Arguments c} {q : Coeff c} {x : Curve c}
  {a z s t : ℝ} {k : ℕ} {b : Bounds}

theorem Active.ne (ha : Active η x s) : segment x s ≠ 0 := by
  obtain ⟨i,v,hv,hv'⟩ := active_iff.mp ha
  intro he
  have hh := activeBound_history η x s i v hv
  rw [he,norm_zero] at hh
  exact hv' (abs_nonpos_iff.mp hh)

theorem count_drop_one {S : Set (Sample c)} (h : count S < ((k+1:ℕ) : ℕ∞)) :
    count S ≤ (k:ℕ∞) := by
  obtain ⟨j,hj,_,_⟩ := count_spec (h.trans (ENat.natCast_lt_top _))
  rw [hj,ENat.natCast_lt_natCast] at h
  rw [hj,ENat.natCast_le_natCast]
  omega

theorem ExactOn.pick (h : ExactOn η q b x a z) (hk : count (atTime η x a) ≤ (k:ℕ∞))
    (hz : Active η x z) (hl : a+searchTime c k ≤ z) :
    ∃ t ∈ Icc (a+4*breadth c) z, OrdinaryCut η x t := by
  have hb := breadth_pos c
  induction k generalizing a with
  | zero =>
    simp only [searchTime,Nat.cast_zero,zero_add,one_mul] at hl
    have hm := move_common h
    have he : count (atTime η x a) = count (atTime η x z) :=
      le_antisymm (hk.trans (by simp)) hm.le
    have hf : Flat η q b x a z := ⟨h,hz,hm.le.trans_lt (hk.trans_lt (ENat.natCast_lt_top _)),he⟩
    obtain ⟨t,ht,hc⟩ := hf.ordinary le_rfl (by linarith : a+4*breadth c < z) le_rfl
    exact ⟨t,Ioo_subset_Icc_self ht,hc⟩
  | succ k ih =>
    let u := a+5*breadth c
    have hu : a+4*breadth c < u := by unfold u; linarith
    have hu' : u+searchTime c k ≤ z := by
      unfold searchTime at hl ⊢
      rw [Nat.cast_succ] at hl
      unfold u; linarith
    have huz : u ≤ z := by linarith [searchTime_pos c k]
    have he := h.restrict le_rfl (show a ≤ u by linarith) huz
    have he' := h.restrict (show a ≤ u by linarith) huz le_rfl
    have hm := move_common he
    rcases hm.le.eq_or_lt with h₁|h₁
    · have hf : Flat η q b x a u :=
        ⟨he,(move_common he').active hz,hm.le.trans_lt (hk.trans_lt (ENat.natCast_lt_top _)),h₁.symm⟩
      obtain ⟨t,ht,hc⟩ := hf.ordinary le_rfl hu le_rfl
      exact ⟨t,⟨ht.1.le,ht.2.le.trans huz⟩,hc⟩
    · obtain ⟨t,ht,hc⟩ := ih he' (count_drop_one (h₁.trans_le hk)) hu'
      exact ⟨t,⟨by linarith [ht.1],ht.2⟩,hc⟩

namespace Asymptotic
variable {d : ℕ → Trial c p} {x : ℕ → Curve c} {y : Curve c}

def Starts (d : ℕ → Trial c p) (x : ℕ → Curve c) (a : ℝ) :=
  ∀ s t, a ≤ s → s ≤ t → ∀ᶠ n in along, (d n).run (x n) s t

theorem Starts.after (h : Starts d x a) (ha : a ≤ s) : Starts d x s :=
  fun _ _ hs ht => h _ _ (ha.trans hs) ht

theorem starts_of_forward (h : ∀ n, Forward (d n).run (x n) a) : Starts d x a :=
  fun _ t hs ht => Eventually.of_forall fun n => (h n t (hs.trans ht)).restrict hs ht le_rfl

theorem starts_of_past {l : ℕ → ℝ} (hl : Tendsto l along atTop)
    (h : ∀ n, Forward (d n).run (x n) (-(l n))) (a : ℝ) : Starts d x a := by
  intro s t _ ht
  filter_upwards [hl.eventually (eventually_ge_atTop (-s))] with n hn
  exact (h n t (by linarith)).restrict (by linarith) ht le_rfl

theorem Limit.later (h : Limit d x η y) (ha : Starts d x a) (hh : Active η y a) (ht : a ≤ t) :
    Active η y t :=
  (h.equation (ha a t le_rfl ht)).active_later h.reg.kind_strict hh

theorem Limit.pick (h : Limit d x η y) (ha : Starts d x a) (hh : Active η y a)
    (hk : count (atTime η y a) ≤ (k:ℕ∞)) (hb : a ≤ s) :
    ∃ t ∈ Icc s (s+searchTime c k), segment y t ≠ 0 ∧
      ∀ᶠ n in along, trimmedCount (d n).η (cost (d n)) t (segment (x n) t) ≤ (k:ℕ∞) := by
  let z := s+searchTime c k
  have hz : s ≤ z := le_add_of_nonneg_right (searchTime_pos c _).le
  have hs := (move_common (h.equation (ha _ _ le_rfl hb))).le.trans hk
  obtain ⟨t,ht,hc⟩ := (h.equation (ha _ _ hb hz)).pick hs
    (h.later ha hh (hb.trans hz)) le_rfl
  have hs' : s ≤ t := by linarith [ht.1,breadth_pos c]
  have ht' := hb.trans hs'
  have hne := (h.later ha hh ht').ne
  have hle := (move_common (h.equation (ha a t le_rfl ht'))).le.trans hk
  have he := h.trim (ha (t-c.r) t (by linarith [ht.1,breadth_ge c,c.hr])
    (sub_le_self _ c.hr.le)) hne hc
  exact ⟨t,⟨hs',ht.2⟩,hne,he.mono fun _ hn => hn.trans hle⟩

end Asymptotic

end CyclicDelay
