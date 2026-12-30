module

public import Delay.Sites

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Asymptotic
open Variation

theorem small_left (t : ℝ) : Tendsto (fun n => t-small n) along (𝓝[<] t) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using (small_zero.const_sub t),
    Eventually.of_forall fun n => sub_lt_self _ (small_pos n)⟩

theorem small_right (t : ℝ) : Tendsto (fun n => t+small n) along (𝓝[>] t) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using (small_zero.const_add t),
    Eventually.of_forall fun n => lt_add_of_pos_right _ (small_pos n)⟩

namespace Site

variable {e : Site c} {η : Arguments c} {q : Coeff c} {y : Curve c}
  {b : Bounds} {s a z : ℝ}

theorem inner_left (ht : e.time ∈ Ioo (η.read e.row s) s)
    (hd : e.input η y < 0) (hp : ∀ᶠ r in 𝓝[<] e.time, 0 < e.σ*y r e.row) :
    ∃ u m, e.Match η y s u m := by
  let u (n) := e.time-small n
  have hu := small_left e.time
  refine ⟨u,fun n => e.pin y (u n),hu.mono_right nhdsWithin_le_nhds,?_,?_,
    fun _ _ => Eventually.of_forall fun n => e.pin_lt y (sub_lt_self _ (small_pos n)),
    fun _ he => (hd.not_ge he.le).elim⟩
  · filter_upwards [hu.eventually hp,hu.eventually (Ioo_mem_nhdsLT ht.1)] with n hn hr
    exact e.pin_near y ⟨hr.1.le,(hr.2.trans ht.2).le⟩ (right_ne_zero_of_mul hn.ne')
  · filter_upwards [hu.eventually hp] with n hn
    rwa [pin_val]

theorem inner_right (ht : e.time ∈ Ioo (η.read e.row s) s)
    (hd : 0 < e.input η y) (hp : ∀ᶠ r in 𝓝[>] e.time, 0 < e.σ*y r e.row) :
    ∃ u m, e.Match η y s u m := by
  let u (n) := e.time+small n
  have hu := small_right e.time
  refine ⟨u,fun n => e.pin y (u n),hu.mono_right nhdsWithin_le_nhds,?_,?_,
    fun _ he => (hd.not_ge he.le).elim,fun _ _ => Eventually.of_forall fun n =>
      e.pin_lt y (lt_add_of_pos_right _ (small_pos n))⟩
  · filter_upwards [hu.eventually hp,hu.eventually (Ioo_mem_nhdsGT ht.2)] with n hn hr
    exact e.pin_near y ⟨(ht.1.trans hr.1).le,hr.2.le⟩ (right_ne_zero_of_mul hn.ne')
  · filter_upwards [hu.eventually hp] with n hn
    rwa [pin_val]

theorem singleton_left (he : e.time = s) (hl : η.read e.row s = s) (hz : y s e.row = 0)
    (hd : e.input η y < 0) (hi : e.row.val ≠ 0) (hp : 0 < e.σ*y s (previous e.row)) :
    ∃ u m, e.Match η y s u m := by
  subst s
  refine ⟨fun _ => e.time,fun _ => toLeft (commonTime c e.time) y e.row,tendsto_const_nhds,
    Eventually.of_forall fun _ => ?_,Eventually.of_forall fun _ => ?_,
    fun _ _ => Eventually.of_forall fun _ => left_lt_current hi _ _,
    fun _ hh => (hd.not_ge hh.le).elim⟩
  · apply near_left (w := fun _ => 0) (common_feasible _ _) hi hl
    · change |y e.time e.row| ≤ 0
      rw [hz,abs_zero]
    · exact abs_pos.mpr (right_ne_zero_of_mul hp.ne')
  · rw [left_val]; exact hp

theorem singleton_right (he : e.time = s) (hd : 0 < e.input η y) :
    ∃ u m, e.Match η y s u m := by
  subst s
  refine ⟨fun _ => e.time,fun _ => toRight η (commonTime c e.time) y e.row,tendsto_const_nhds,
    Eventually.of_forall fun _ => ?_,Eventually.of_forall fun _ => ?_,
    fun _ hh => (hd.not_ge hh.le).elim,fun _ _ => Eventually.of_forall fun _ =>
      current_lt_right η (commonTime c e.time) y e.row⟩
  · exact near_right (w := fun _ => 0) (common_feasible _ _)
      (abs_pos.mpr (drive_eq_zero.not.mp (right_ne_zero_of_mul hd.ne')))
  · rw [right_val]; exact hd

theorem ValidAt.represent (h : e.ValidAt η y s) (he : ExactOn η q b y a z)
    (ha : a ≤ s-c.r) (hz : s ≤ z) (hc : OrdinaryCut η y s) :
    ∃ u m, e.Match η y s u m := by
  by_cases hn : y e.time e.row = 0
  · have hd := hc.regular _ _ h.stored hn
    have hσ : e.σ ≠ 0 := abs_pos.mp (by rw [e.sign]; exact one_pos)
    have h₀ : e.input η y ≠ 0 := mul_ne_zero hσ hd
    have h₁ : a ≤ η.read e.row s := by linarith [(η.band e.row s).1]
    rcases hc.ends _ _ h.stored hn with ht|⟨hl,ht,hs⟩
    · rcases h₀.lt_or_gt with h₂|h₂
      · exact inner_left ht h₂ ((he.stored_cross h.stored h₁ hz hn e.sign h₂).1 ht.1)
      · have h₃ := he.stored_cross h.stored h₁ hz hn
          (show |-e.σ| = 1 by rw [abs_neg,e.sign])
          (by rw [neg_mul]; exact neg_neg_of_pos h₂)
        exact inner_right ht h₂ ((h₃.2 ht.2).mono fun _ hv => neg_neg_iff_pos.mp (by rwa [← neg_mul]))
    · subst s
      rcases h₀.lt_or_gt with h₂|h₂
      · obtain ⟨hi,hp⟩ := he.silent_left (by linarith [c.hr]) hz hn hs e.sign h₂
        exact singleton_left rfl hl hn h₂ hi hp
      · exact singleton_right rfl h₂
  · exact h.nonzero hn

end Site
end Asymptotic

end CyclicDelay
