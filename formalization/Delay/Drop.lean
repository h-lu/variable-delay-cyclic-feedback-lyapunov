module

public import Delay.NoCollapse

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c}
  {a z u s t v : ℝ} {i : Row c}

theorem observe_segment (x : Curve c) (η : Arguments c) (t : ℝ) (i : Row c) :
    observe η t (segment x t) i = (x t i,x (η.read (sender i) t) (sender i)) :=
  Prod.ext (by simp only [observe,segment_at]) (segment_read x η t i)

theorem adjacent_iff_drive :
    Adjacent η t (segment x t) ↔ ∃ i, x t i = 0 ∧ drive η x i t = 0 := by
  simp only [Adjacent,observe_segment,drive_eq_zero,Prod.mk_eq_zero]

namespace Variation

theorem Flat.first_regular (h : Flat η q b x a z)
    (ha : a < s-2*breadth c) (hs : s ≤ z) (hx : x s (first c) = 0) :
    drive η x (first c) s ≠ 0 := by
  intro hd
  have he (i : Row c) :
      x (aligned η s i) i = 0 ∧ drive η x i (aligned η s i) = 0 := by
    apply row_induction (P := fun k => x (aligned η s k) k = 0 ∧ drive η x k (aligned η s k) = 0)
    · exact ⟨hx,hd⟩
    intro k hk hpair
    have hn := drive_eq_zero.mp hpair.2
    rw [aligned_succ _ _ hk]
    refine ⟨hn,h.pair_next_zero hk ?_ ((aligned_band η s k).2.trans hs) hpair.1 hn⟩
    rw [← aligned_succ _ _ hk]
    exact lt_of_lt_of_le (by linarith [breadth_pos c,(circuit_band η s).1])
      (aligned_band η s _).1
  exact h.no_collapse ha hs (funext fun i => (he i).1)

def remaining (i : Row c) : ℝ := ((c.m-i.val : ℕ) : ℝ)*c.r

theorem remaining_le (i : Row c) : remaining i ≤ breadth c :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) c.hr.le

theorem remaining_last (c : Cycle) : remaining (lastRow c) = c.r := by
  have := c.hm
  simp [remaining,lastRow,show c.m-(c.m-1) = 1 by omega]

theorem remaining_succ (hi : i ≠ lastRow c) :
    remaining i = remaining (sender i) + c.r := by
  unfold remaining
  rw [show c.m-i.val = (c.m-(sender i).val)+1 by
    rw [(successor_nonlast _ hi).1]; omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

theorem remaining_nonneg (i : Row c) : 0 ≤ remaining i :=
  mul_nonneg (Nat.cast_nonneg _) c.hr.le

theorem Flat.all_regular (h : Flat η q b x a z) (i : Row c) :
    ∀ t, a < t-2*breadth c-remaining i → t ≤ z → x t i = 0 → drive η x i t ≠ 0 := by
  apply row_reverse (P := fun k => ∀ t, a < t-2*breadth c-remaining k → t ≤ z →
    x t k = 0 → drive η x k t ≠ 0)
  · intro t ha ht hx hd
    rw [remaining_last] at ha
    rw [drive_eq_zero,(successor_last _).1] at hd
    have ha' : a < η.read (first c) t-2*breadth c := by linarith [(η.band (first c) t).1]
    exact h.closing (by linarith [breadth_pos c]) ht hx hd (h.first_regular ha'
      ((sub_nonpos.mp (η.band _ _).2).trans ht) hd)
  · intro k hk ih t ha ht hx hd
    rw [remaining_succ hk] at ha
    have ha' : a < η.read (sender k) t-2*breadth c-remaining (sender k) := by
      linarith [(η.band (sender k) t).1]
    have hn := drive_eq_zero.mp hd
    exact ih _ ha' ((sub_nonpos.mp (η.band _ _).2).trans ht) hn
      (h.pair_next_zero hk (by linarith [breadth_pos c,remaining_nonneg (sender k)]) ht hx hn)

theorem Flat.no_adjacent (h : Flat η q b x a z) (ha : a < t-3*breadth c) (ht : t ≤ z) :
    ¬ Adjacent η t (segment x t) := by
  intro had
  obtain ⟨i,hx,hd⟩ := adjacent_iff_drive.mp had
  exact h.all_regular i t (by linarith [remaining_le i]) ht hx hd

theorem graphIndex_drop (hη : Clocks η) (hb : BoundedBy q b) (hg : Gated η q) :
    Drop (Solves (rhs q η)) η (graphIndex η) (4*breadth c) := by
  intro x t hsol hn hf had
  by_contra! hnd
  have h := flat_of_no_drop (ExactOn.mk hη hb hg hsol)
    (by linarith [breadth_ge c,breadth_pos c]) hn hf hnd
  exact h.no_adjacent (by linarith [breadth_pos c] : t-4*breadth c < t-3*breadth c) le_rfl had

end Variation

end CyclicDelay
