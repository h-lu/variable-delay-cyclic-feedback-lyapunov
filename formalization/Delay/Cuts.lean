module

public import Delay.Gap
public import Delay.Gate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

def lastRow (c : Cycle) : Row c := ⟨c.m-1, by have := c.hm; omega⟩

def receiver (i : Row c) : Row c := if i.val = 0 then lastRow c else previous i

theorem receiver_sender (i : Row c) : receiver (sender i) = i := by
  apply Fin.ext
  unfold sender
  split
  · simp [receiver,previous]
  · simp [receiver,first,lastRow]
    omega

theorem sender_receiver (i : Row c) : sender (receiver i) = i := by
  apply Fin.ext
  unfold receiver
  split
  · next hi =>
    have := c.hm
    simp [sender,lastRow,first,hi,show ¬(c.m-1+1 < c.m) by omega]
  · next hi =>
    have ht : (previous i).val+1 < c.m := by
      simp only [previous]
      omega
    rw [sender,dite_eq_left ht]
    simp only [previous]
    omega

theorem previous_lt {i : Row c} (hi : i.val ≠ 0) : previous i < i := by
  change i.val - 1 < i.val
  omega

theorem first_le (i : Row c) : first c ≤ i := Nat.zero_le _
theorem le_last (i : Row c) : i ≤ lastRow c := by
  change i.val ≤ c.m - 1
  omega

theorem successor_nonlast (i : Row c) (h : i ≠ lastRow c) :
    (sender i).val = i.val+1 ∧ rowSign i = 1 := by
  have ht : i.val+1 < c.m := by
    have hh := (le_last i).lt_of_ne h
    change i.val < c.m-1 at hh
    omega
  simp [sender,rowSign,ht,ht.ne]

theorem successor_last (c : Cycle) :
    sender (lastRow c) = first c ∧ rowSign (lastRow c) = c.δ := by
  have he : (lastRow c).val + 1 = c.m := by
    have := c.hm
    simp only [lastRow]
    omega
  simp [sender,rowSign,he]

abbrev Cut (c : Cycle) := Row c → ℝ

def lowerTime (η : Arguments c) (d : Cut c) (i : Row c) := η.read i (d (receiver i))

structure FeasibleCut (η : Arguments c) (d : Cut c) : Prop where
  decreasing : Antitone d
  valid : ∀ i, lowerTime η d i ≤ d i

def commonTime (c : Cycle) (t : ℝ) : Cut c := fun _ => t

theorem common_feasible (η : Arguments c) (t : ℝ) : FeasibleCut η (commonTime c t) :=
  ⟨antitone_const,fun i => sub_nonpos.mp (η.band i t).2⟩

def advance (d e : Cut c) (u : ℝ) : Cut c := fun i => min (e i) (max (d i) u)

variable {η : Arguments c} {d e : Cut c} {u v : ℝ}

theorem lowerTime_sender (η : Arguments c) (d : Cut c) (i : Row c) :
    lowerTime η d (sender i) = η.read (sender i) (d i) := by
  rw [lowerTime,receiver_sender]

theorem lowerTime_mono (hη : Clocks η) (he : d ≤ e) : lowerTime η d ≤ lowerTime η e :=
  fun i => (hη i).2.monotone (he _)

theorem advance_mono (d e : Cut c) {u v : ℝ} (hu : u ≤ v) : advance d e u ≤ advance d e v :=
  fun _ => min_le_min le_rfl (max_le_max le_rfl hu)

theorem le_advance (he : d ≤ e) (u : ℝ) : d ≤ advance d e u :=
  fun i => le_min (he i) (le_max_left _ _)

theorem advance_le (d e : Cut c) (u : ℝ) : advance d e u ≤ e :=
  fun _ => min_le_left _ _

theorem advance_left (he : d ≤ e) (h : ∀ i, u ≤ d i) : advance d e u = d := by
  funext i
  rw [advance,max_eq_left (h i),min_eq_right (he i)]

theorem advance_right (d : Cut c) (h : ∀ i, e i ≤ u) : advance d e u = e := by
  funext i
  exact min_eq_left ((h i).trans (le_max_right _ _))

theorem advance_continuous (d e : Cut c) (i : Row c) :
    Continuous (fun u => advance d e u i) :=
  continuous_const.min (continuous_const.max continuous_id)

theorem FeasibleCut.advance (hd : FeasibleCut η d) (he : FeasibleCut η e)
    (hη : Clocks η) (u : ℝ) : FeasibleCut η (CyclicDelay.advance d e u) := by
  refine ⟨fun i j hij => min_le_min (he.decreasing hij)
    (max_le_max (hd.decreasing hij) le_rfl), fun i => ?_⟩
  apply le_min ((lowerTime_mono hη (advance_le d e u) i).trans (he.valid i))
  have hl : η.read i u ≤ u := sub_nonpos.mp (η.band i u).2
  unfold lowerTime CyclicDelay.advance
  apply le_trans ((hη i).2.monotone (min_le_right _ _))
  rw [(hη i).2.monotone.map_max]
  exact max_le_max (hd.valid i) hl

theorem FeasibleCut.singleton (hd : FeasibleCut η d) (hη : Clocks η) {i : Row c}
    (hi : i.val ≠ 0) (hl : lag η i (d i) = 0) :
    d (previous i) = d i ∧ lowerTime η d i = d i := by
  have hu := hd.valid i
  rw [lowerTime,receiver,ite_eq_right hi] at hu
  have hp := hd.decreasing (previous_lt hi).le
  have he : d (previous i) = d i :=
    le_antisymm ((hη i).2.le_iff_le.mp (hu.trans (lag_zero_read hl).ge)) hp
  rw [lowerTime,receiver,ite_eq_right hi,he,lag_zero_read hl]
  exact ⟨rfl,rfl⟩

namespace Variation

abbrev Valid (η : Arguments c) (d : Cut c) (p : Sample c) :=
  p.time ∈ Icc (lowerTime η d p.row) (d p.row)

def entry (x : Curve c) (i : Row c) (s : ℝ) : Sample c := ⟨i,s,x s i⟩

def available (η : Arguments c) (d : Cut c) (x : Curve c) : Set (Sample c) :=
  {p | Valid η d p ∧ p.value = x p.time p.row}

def samples (η : Arguments c) (d : Cut c) (x : Curve c) (w : ℝ → ℝ) : Set (Sample c) :=
  {p | p ∈ available η d x ∧ w p.time < |p.value|}

def untrimmed (η : Arguments c) (d : Cut c) (x : Curve c) : Set (Sample c) :=
  samples η d x (fun _ => 0)

theorem mem_entry (η : Arguments c) (d : Cut c) (x : Curve c) (w : ℝ → ℝ) (i : Row c) (t : ℝ) :
    entry x i t ∈ samples η d x w ↔ t ∈ Icc (lowerTime η d i) (d i) ∧ w t < |x t i| :=
  ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,rfl⟩,h.2⟩⟩

theorem untrimmed_entry (η : Arguments c) (d : Cut c) (x : Curve c) (i : Row c) (t : ℝ) :
    entry x i t ∈ untrimmed η d x ↔ t ∈ Icc (lowerTime η d i) (d i) ∧ x t i ≠ 0 := by
  rw [untrimmed,mem_entry,abs_pos]

theorem unique_loc {p q : Sample c} {x : Curve c}
    (hp : p ∈ available η d x) (hq : q ∈ available η d x) (he : p.loc = q.loc) :
    p = q := by
  have hh : (p.row,p.time) = (q.row,q.time) := toLex.injective he
  obtain ⟨hi,ht⟩ := Prod.mk.inj hh
  have hv : p.value = q.value := by rw [hp.2,hq.2,hi,ht]
  cases p; cases q; congr

end Variation

end CyclicDelay
