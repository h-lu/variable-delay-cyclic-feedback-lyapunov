module

public import Delay.MomentSign

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation
variable {S : Set (Sample c)} {n : ℕ} {η : Arguments c} {t : ℝ} {x : Curve c}

/-- Each pair in an alternating witness has to move to a later slot. -/
theorem slot_count (h : ∀ p ∈ S, p.value ≠ 0)
    (slot : Sample c → ℕ) (hb : ∀ p ∈ S, slot p ≤ n)
    (hs : ∀ p ∈ S, ∀ q ∈ S, p.loc ≤ q.loc → p.value*q.value < 0 → slot p < slot q) :
    Colorable n S := by
  apply (colorable_iff_no_zigzag h).mpr
  intro f hf
  have he (j : ℕ) (hj : j ≤ n+1) : j ≤ slot (f j) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
        (hs _ (hf.mem j (by omega)) _ (hf.mem _ hj) (hf.order j hj) (hf.opp j hj)))
  exact (Nat.not_succ_le_self n) ((he _ le_rfl).trans (hb _ (hf.mem _ le_rfl)))

theorem slot_of_exists {ι : Type} (h : ∀ p ∈ S, p.value ≠ 0)
    (R : Sample c → ι → Prop) (hr : ∀ p ∈ S, ∃ j, R p j)
    (val : ι → ℕ) (hb : ∀ i, val i ≤ n)
    (hs : ∀ p ∈ S, ∀ q ∈ S, ∀ i j, R p i → R q j →
      p.loc ≤ q.loc → p.value*q.value < 0 → val i < val j) : Colorable n S := by
  choose v hv using hr
  let slot (p : Sample c) := if hp : p ∈ S then val (v p hp) else 0
  refine slot_count h slot (fun p hp => by rw [show slot p = _ from dite_eq_left hp]; exact hb _)
    (fun p hp q hq => ?_)
  simp only [slot,dite_eq_left hp,dite_eq_left hq]
  exact hs p hp q hq _ _ (hv p hp) (hv q hq)

theorem color_identity (he : IdentityClocks η) (x : Curve c) (t : ℝ)
    (hb : ∀ p ∈ atTime η x t, p.row.val ≤ n) : Colorable n (atTime η x t) := by
  have hz (p : Sample c) (hp : p ∈ atTime η x t) : p.time = t := by
    have hv : p.time ∈ Icc (η.read p.row t) t := hp.1.1
    rw [he] at hv
    exact le_antisymm hv.2 hv.1
  refine slot_count (fun _ hp => abs_pos.mp hp.2) (fun p => p.row.val) hb ?_
  intro p hp q hq hle hneg
  rcases loc_le.mp hle with hl|⟨hr,_⟩
  · exact hl
  have ht : p.value = q.value := by rw [hp.1.2,hq.1.2,hz p hp,hz q hq,hr]
  rw [ht] at hneg
  exact (hneg.not_ge (mul_self_nonneg _)).elim

theorem rank_positive (η : Arguments c) (n : ℕ) : 0 < rankAt η n := by
  unfold rankAt
  split <;> have := c.hm <;> omega

theorem rank_mono (η : Arguments c) : Monotone (rankAt η) := by
  intro j k hj
  unfold rankAt; split <;> omega

theorem rank_bound (h : count (atTime η x t) ≤ (n:ℕ∞)) :
    Colorable (rankAt η n - 1) (atTime η x t) := by
  unfold rankAt
  split
  next he =>
    rcases le_total (n+1) c.m with hl|hl
    · rw [min_eq_left hl,Nat.add_sub_cancel]
      exact count_colorable h
    rw [min_eq_right hl]
    exact color_identity he x t fun p _ => Nat.le_sub_one_of_lt p.row.isLt
  simpa using count_colorable h


end CyclicDelay
