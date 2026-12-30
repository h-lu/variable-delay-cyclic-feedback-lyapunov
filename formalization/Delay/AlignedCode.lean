module

public import Delay.Oscillation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Variation

variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c} {a z s t : ℝ}
  {p r : Sample c}

theorem aligned_single (hp : p ∈ available η (aligned η t) x) (hi : p.row ≠ first c) :
    p.time = aligned η t p.row := by
  have ht := hp.1
  unfold Valid at ht
  rw [lower_aligned _ _ hi] at ht
  exact le_antisymm ht.2 ht.1

theorem aligned_first_mem (hp : p ∈ available η (aligned η t) x) (hi : p.row = first c) :
    p.time ∈ Icc (circuit η t) t := by
  have ht := hp.1
  unfold Valid at ht
  rwa [hi,lower_aligned_first,aligned_first] at ht

def rowLabel (ℓ : ℝ → ℕ) (t : ℝ) (p : Sample c) : ℕ :=
  if p.row = first c then ℓ p.time else digit p.value + 2*(ℓ t + p.row.val)

theorem rowLabel_order {ℓ : ℝ → ℕ} (hm : Monotone ℓ)
    (hp : p ∈ available η (aligned η t) x) (hr : r ∈ available η (aligned η t) x)
    (he : p.loc ≤ r.loc) : rowLabel ℓ t p ≤ rowLabel ℓ t r := by
  rw [loc_le] at he
  by_cases hi : p.row = first c
  · have hpt := hm (aligned_first_mem hp hi).2
    rw [rowLabel,ite_eq_left hi,rowLabel]
    split
    · next hj =>
      rcases he with hl|⟨_,ht⟩
      · rw [hi,hj] at hl; exact (lt_irrefl _ hl).elim
      · exact hm ht
    · omega
  · rcases he with hl|⟨hrow,_⟩
    · have hj : r.row ≠ first c := fun he => hl.not_ge (he ▸ first_le _)
      rw [rowLabel,ite_eq_right hi,rowLabel,ite_eq_right hj]
      have := digit_le p.value
      rw [Fin.lt_def] at hl
      omega
    · have h : p = r := by
        apply unique_loc hp hr
        have hj : r.row ≠ first c := hrow ▸ hi
        rw [Sample.loc,Sample.loc,aligned_single hp hi,aligned_single hr hj,hrow]
      rw [h]

theorem aligned_count (hc : Coded (fun u => x u (first c)) (circuit η t) t) :
    count (untrimmed η (aligned η t) x) < ⊤ := by
  obtain ⟨ℓ,hm,hs⟩ := hc
  apply Colorable.finite (n := 1+2*(ℓ t+c.m))
  refine ⟨fun p => rowLabel ℓ t p,?_,?_,?_⟩
  · intro p hp
    have hn := abs_pos.mp hp.2
    rw [rowLabel]
    split
    · next hi =>
      rw [hp.1.2,hi] at hn ⊢
      exact hs _ (aligned_first_mem hp.1 hi) hn
    · rw [shade_pad]; exact digit_sign _ hn
  · intro p hp r hr he
    exact Nat.cast_le.mpr (rowLabel_order hm hp.1 hr.1 he)
  · intro p hp r hr
    have he : rowLabel ℓ t r ≤ 1+2*(ℓ t+c.m) := by
      rw [rowLabel]
      split
      · next hi => have := hm (aligned_first_mem hr.1 hi).2; omega
      · have := digit_le r.value
        have := r.row.isLt
        omega
    exact (Nat.cast_le.mpr he).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem circuit_gap_on {η : Arguments c} (hη : Clocks η)
    (ht : circuit η t < t) (hs : s ∈ Icc (circuit η t) t) : circuit η s < s := by
  rcases hs.2.lt_or_eq with h|h
  · exact (hη.circuit_strict h).trans_le hs.1
  · rwa [h]

theorem osc_of_infinite (h : ExactOn η q b x a t) (ha : a ≤ circuit η t)
    (hf : ¬count (atTime η x t) < ⊤) :
    ∃ s ≤ t, circuit η s < s ∧ Osc (fun v => x v (first c)) s := by
  have hm := move h (aligned_feasible η t) (common_feasible η t) (fun i => (aligned_band _ _ i).2)
    (fun i => ha.trans (aligned_band _ _ i).1) (fun _ => le_rfl)
  have he : ¬Coded (fun u => x u (first c)) (circuit η t) t :=
    fun hc => hf (hm.le.trans_lt (aligned_count hc))
  have hu := (circuit_band η t).2
  have ht : circuit η t < t := hu.lt_of_ne fun hz => he (by rw [hz]; exact Coded.point _ _)
  by_contra! hn
  apply he
  exact coded_of_no_osc hu fun s hs => hn s hs.2 (circuit_gap_on h.clocks ht hs)

end Variation

end CyclicDelay
