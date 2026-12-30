module

public import Delay.Design

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Asymptotic
open Variation

variable {p : Parameters} {d : ℕ → Trial c p} {x : ℕ → Curve c} {η : Arguments c}
  {y : Curve c} {a t s : ℝ} {k : ℕ}

namespace Limit
variable (hl : Limit d x η y)
include hl

theorem compact_segment (w : Design c p) (ha : Starts d x a)
    (hk : count (atTime η y a) ≤ (w.P:ℕ∞)) (ht : a+w.B ≤ t) (hne : segment y t ≠ 0) :
    ∀ᶠ n in along, ∀ u ∈ Icc (t-c.r) t,
      ‖segment (x n) u‖ ≤ 2*w.I*‖segment (x n) t‖ := by
  apply compact_all isCompact_Icc
  intro s hs u hu _
  have he := hl.equation (ha a t le_rfl (by linarith [w.Bpos]))
  have hh := w.inverse.history hl.reg he hk ht (activeBound_history η y t) hs
  have hh' : ‖segment y s‖ < 2*w.I*‖segment y t‖ :=
    hh.trans_lt (mul_lt_mul_of_pos_right (by linarith [w.Ipos]) (norm_pos_iff.mpr hne))
  exact ((hl.path.history hu).norm.eventually_lt
    (((hl.at_cut t).norm).const_mul _) hh').mono fun _ h' => h'.le

theorem sharp_lip (w : Design c p) (ha : Starts d x a)
    (hk : count (atTime η y a) ≤ (w.P:ℕ∞)) (ht : a+w.B ≤ t) (hne : segment y t ≠ 0) :
    ∀ᶠ n in along, Relaxed (segment (x n) t) (w.K/2) (cost (d n)) := by
  have ht' : a ≤ t-c.r := by linarith [w.inverse.wait,c.hr]
  filter_upwards [hl.compact_segment w ha hk ht hne,ha _ _ ht' (sub_le_self _ c.hr.le)]
    with n hh he
  intro u v
  have hs (w : Window c) : t+w.val ∈ Icc (t-c.r) t :=
    ⟨by linarith [w.property.1],by linarith [w.property.2]⟩
  have hg := (d n).law_bounds.increment he hh (hs u) (hs v)
  rw [add_sub_add_left_eq_sub,← mul_assoc,mul_right_comm _ ‖segment (x n) t‖] at hg
  refine hg.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by linarith [w.margin])
    (abs_nonneg _)) (cost_bound _)

theorem sharp (w : Design c p) (ha : Starts d x a)
    (hk : count (atTime η y a) ≤ (w.P:ℕ∞)) (ht : a+w.B ≤ t) (hne : segment y t ≠ 0)
    (hc : ∀ᶠ n in along,
      trimmedCount (d n).η (cost (d n)) t (segment (x n) t) ≤ (k:ℕ∞)) :
    ∀ᶠ n in along, segment (x n) t ≠ 0 ∧ w.Tight (d n).η (cost (d n)) k t (segment (x n) t) := by
  have he := hl.equation (ha a t le_rfl (by linarith [w.Bpos]))
  have hs := w.slack hl.reg he hk ht hne ((move_common he).le.trans hk)
  have hh := hl.at_cut t
  have hard := hh.upper (hh.norm.div_const (w.K/2))
    (div_lt_div_of_pos_left (norm_pos_iff.mpr hne)
      (by linarith [w.Kpos]) (by linarith [w.Kpos])) hs.active_segment
  filter_upwards [hard,hl.sharp_lip w ha hk ht hne,hc,
    (hl.path.history.at_point t).eventually_ne hne] with n hn h1 h2 h3
  exact ⟨h3,(visible_segment _ _ _ _).mpr hn,h1,h2⟩

/-- One common limiting time gives the return at every sufficiently
advanced index of the contradiction family. -/
theorem returns (w : Design c p) (ha : Starts d x a) (hh : Active η y a)
    (hk : count (atTime η y a) ≤ (k:ℕ∞)) (hp : k ≤ w.P) :
    ∃ t ∈ Icc (a+w.B) (a+w.L),
      ∀ᶠ n in along, segment (x n) t ≠ 0 ∧ w.Tight (d n).η (cost (d n)) k t (segment (x n) t) := by
  obtain ⟨t,ht,hne,hc⟩ := hl.pick ha hh hk (le_add_of_nonneg_right w.Bpos.le)
  have hT : t ≤ a+w.L := by
    apply ht.2.trans
    unfold Design.L searchTime
    rw [add_assoc]
    have := breadth_pos c
    gcongr
  exact ⟨t,⟨ht.1,hT⟩,hl.sharp w ha (hk.trans (ENat.natCast_le_natCast.mpr hp)) ht.1 hne hc⟩

end Limit

end Asymptotic

end CyclicDelay
