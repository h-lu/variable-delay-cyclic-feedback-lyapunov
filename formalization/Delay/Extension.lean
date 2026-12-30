module

public import Delay.Neighbor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Variation

variable {η : Arguments c} {d e : Cut c} {x : Curve c} {w : ℝ → ℝ}

/-- For each row, all retained points in the newly exposed part can be read
with one sign from a single old point. -/
def ExtendsRow (η : Arguments c) (d : Cut c) (x : Curve c) (w : ℝ → ℝ)
    (i : Row c) (s : ℝ) (z : Mark c) : Prop :=
  ∀ t ∈ Icc (d i) s, w t < |x t i| →
    Near (available η d x) (samples η d x w) (current d x i) z ∧ 0 < z.val * x t i

def pullEnd (d : Cut c) (z : Row c → Mark c) (p : Sample c) : Mark c :=
  if p.time < d p.row then ⟨0,p⟩ else z p.row

theorem extend_map (hη : Clocks η) (_hd : FeasibleCut η d) (he : d ≤ e)
    (hw : ∀ u, 0 ≤ w u) {z : Row c → Mark c}
    (hz : ∀ i, ExtendsRow η d x w i (e i) (z i))
    (p : Sample c) (hp : p ∈ samples η e x w) :
    Near (available η d x) (samples η d x w)
      (⟨0,project η d x p⟩ : Mark c) (pullEnd d z p) ∧ 0 < (pullEnd d z p).val * p.value := by
  have hl := hp.1.1
  have hv := hp.1.2
  have ht := hp.2
  have hr : 0 < |p.value| := (hw _).trans_lt ht
  rw [pullEnd,project,clamped_old hη hl he]
  split
  · next hlt =>
    have hp' : p ∈ samples η d x w :=
      ⟨⟨⟨(lowerTime_mono hη he _).trans hl.1, hlt.le⟩,hv⟩,ht⟩
    rw [min_eq_right hlt.le, show entry x p.row p.time = p from by
      cases p; simp_all [entry]]
    refine ⟨Near.self hp'.1 hp',?_⟩
    simpa [Mark.val] using mul_self_pos.mpr (abs_pos.mp hr)
  · next hge =>
    rw [min_eq_left (le_of_not_gt hge),hv]
    rw [hv] at ht
    exact hz p.row p.time ⟨le_of_not_gt hge,hl.2⟩ ht

theorem pullEnd_same (hη : Clocks η) (he : d ≤ e)
    {p q : Sample c} (hp : p ∈ samples η e x w) (hq : q ∈ samples η e x w)
    (h : (project η d x p).loc = (project η d x q).loc) (z : Row c → Mark c) :
    (pullEnd d z p).loc = (pullEnd d z q).loc := by
  have hi : p.row = q.row := (Prod.mk.inj (toLex.injective h)).1
  have ht : clamped η d p = clamped η d q := (Prod.mk.inj (toLex.injective h)).2
  rw [clamped_old hη hp.1.1 he,clamped_old hη hq.1.1 he,hi] at ht
  rw [pullEnd,pullEnd,hi]
  by_cases h₁ : p.time < d q.row
  · rw [ite_eq_left h₁]
    rw [min_eq_right h₁.le] at ht
    have h₂ : q.time < d q.row := by
      by_contra! he'
      rw [min_eq_left he'] at ht
      linarith
    rw [ite_eq_left h₂]
    rw [min_eq_right h₂.le] at ht
    simp only [Mark.loc,Sample.loc,ht,hi]
  · have h₂ : ¬q.time < d q.row := by
      intro hh
      rw [min_eq_left (le_of_not_gt h₁),min_eq_right hh.le] at ht
      linarith
    rw [ite_eq_right h₁,ite_eq_right h₂]

theorem extend_count (hη : Clocks η) (hd : FeasibleCut η d) (he : d ≤ e)
    (hw : ∀ u, 0 ≤ w u) (hz : ∀ i, ∃ z, ExtendsRow η d x w i (e i) z) :
    count (samples η e x w) ≤ count (samples η d x w) := by
  choose z h using hz
  have hv : samples η d x w ⊆ available η d x := fun _ hp => hp.1
  have hm := extend_map hη hd he hw h
  refine count_compare fun n hn hc =>
    hc.wrap hn (pullEnd d z) (fun p hp => (hm p hp).1.kept) (fun p hp => (hm p hp).2) ?_ ?_
  · intro p hp q hq hle
    rcases (project_order η d x hle).lt_or_eq with hl|hl
    · exact (hm p hp).1.order (hm q hq).1 hv (mark_lt.mpr (.inr ⟨rfl,hl⟩))
    · exact (pullEnd_same hη he hp hq hl z).le
  · intro p hp q hq
    exact (hm q hq).1.wrap (hm p hp).1 hv (mark_lt.mpr (.inl (by change (0:ℤ) < 0+1; decide)))

end Variation

end CyclicDelay
