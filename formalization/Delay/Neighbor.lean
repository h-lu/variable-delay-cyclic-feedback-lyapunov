module

public import Delay.Pins

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Variation

/-- The image may move to an immediate neighbor, but cannot pass any old
position, or leave a retained endpoint to its right. -/
structure Near (V S : Set (Sample c)) (a b : Mark c) : Prop where
  base : a.point ∈ V
  kept : b.point ∈ S
  left : ∀ z : Mark c, z.point ∈ V → z.loc < a.loc → z.loc ≤ b.loc
  right : ∀ z : Mark c, z.point ∈ V → a.loc < z.loc → b.loc ≤ z.loc
  equal : ∀ z : Mark c, z.point ∈ S → z.loc = a.loc → z.loc ≤ b.loc

variable {S V : Set (Sample c)} {a b p q : Mark c}

theorem Near.self (h : a.point ∈ V) (hs : a.point ∈ S) : Near V S a a :=
  ⟨h,hs,fun _ _ h => h.le,fun _ _ h => h.le,fun _ _ h => h.le⟩

theorem Near.order (h : Near V S a b) (g : Near V S p q) (hs : S ⊆ V)
    (he : a.loc < p.loc) : b.loc ≤ q.loc := by
  rcases (h.right p g.base he).lt_or_eq with h'|h'
  · exact g.left _ (hs h.kept) h'
  · exact g.equal _ h.kept h'

def Mark.prev (a : Mark c) : Mark c := ⟨a.turn-1,a.point⟩

theorem prev_le_next : a.prev.loc ≤ b.loc ↔ a.loc ≤ b.next.loc := by
  rw [mark_le,mark_le]
  simp only [Mark.prev,Mark.next, sub_lt_iff_lt_add, sub_eq_iff_eq_add]

theorem prev_lt_next : a.prev.loc < b.loc ↔ a.loc < b.next.loc := by
  rw [mark_lt,mark_lt]
  simp only [Mark.prev,Mark.next,sub_lt_iff_lt_add,sub_eq_iff_eq_add]

theorem Near.wrap (h : Near V S a b) (g : Near V S p q) (hs : S ⊆ V)
    (he : a.loc < p.next.loc) : b.loc ≤ q.next.loc := by
  have h' := prev_le_next.mpr (h.right p.next g.base he)
  rw [← prev_le_next]
  rcases h'.lt_or_eq with hl|hl
  · exact g.left _ (hs h.kept) hl
  · exact g.equal _ h.kept hl

def current (d : Cut c) (x : Curve c) (i : Row c) : Mark c :=
  ⟨0,entry x i (d i)⟩

def toRight (η : Arguments c) (d : Cut c) (x : Curve c) (i : Row c) : Mark c :=
  ⟨if i = lastRow c then 1 else 0,entry x (sender i) (η.read (sender i) (d i))⟩

def toLeft (d : Cut c) (x : Curve c) (i : Row c) : Mark c :=
  current d x (previous i)

variable {η : Arguments c} {d : Cut c} {x : Curve c} {i : Row c} {w : ℝ → ℝ}

theorem current_val (d : Cut c) (x : Curve c) (i : Row c) :
    (current d x i).val = x (d i) i := by simp [current,Mark.val,entry]

theorem left_val (d : Cut c) (x : Curve c) (i : Row c) :
    (toLeft d x i).val = x (d (previous i)) (previous i) := current_val _ _ _

theorem right_val (η : Arguments c) (d : Cut c) (x : Curve c) (i : Row c) :
    (toRight η d x i).val = rowSign i * x (η.read (sender i) (d i)) (sender i) := by
  by_cases h : i = lastRow c
  · simp [toRight,Mark.val,entry,h,(successor_last c).2]
  · simp [toRight,Mark.val,entry,h,(successor_nonlast i h).2]

theorem current_available (hd : FeasibleCut η d) (x : Curve c) (i : Row c) :
    (current d x i).point ∈ available η d x := ⟨⟨hd.valid i,le_rfl⟩,rfl⟩

theorem right_available (hd : FeasibleCut η d) (x : Curve c) (i : Row c) :
    (toRight η d x i).point ∈ available η d x := by
  refine ⟨?_,rfl⟩
  change η.read (sender i) (d i) ∈ Icc (lowerTime η d (sender i)) (d (sender i))
  rw [← lowerTime_sender]
  exact ⟨le_rfl,hd.valid _⟩

theorem current_lt_right (η : Arguments c) (d : Cut c) (x : Curve c) (i : Row c) :
    (current d x i).loc < (toRight η d x i).loc := by
  by_cases h : i = lastRow c
  · exact mark_lt.mpr (.inl (by simp [current,toRight,h]))
  · refine mark_lt.mpr (.inr ⟨by simp [current,toRight,h],loc_lt.mpr (.inl ?_)⟩)
    change i < sender i
    rw [Fin.lt_def,(successor_nonlast i h).1]
    omega

/-- The first time in the next stored interval immediately follows the
present upper endpoint, including the signed copy following the last row. -/
theorem next_immediate {z : Mark c} (hz : z.point ∈ available η d x)
    (he : (current d x i).loc < z.loc) :
    (toRight η d x i).loc ≤ z.loc := by
  have hzt := hz.1.2
  have hzl := hz.1.1
  rw [mark_lt] at he
  rw [mark_le]
  simp only [current,toRight,entry,loc_lt,loc_le] at he ⊢
  by_cases h : i = lastRow c
  · subst i
    rw [ite_eq_left rfl,(successor_last c).1]
    have ht : 0 < z.turn := by
      rcases he with r|⟨_,r|⟨hh,hl⟩⟩
      · exact r
      · exact False.elim (r.not_ge (le_last _))
      · rw [hh] at hl
        linarith
    rcases (show 1 ≤ z.turn by omega).lt_or_eq with r|r
    · exact .inl r
    refine .inr ⟨r,?_⟩
    rcases (first_le z.point.row).lt_or_eq with hrow|hrow
    · exact .inl hrow
    · refine .inr ⟨hrow,?_⟩
      rw [← hrow,lowerTime,receiver,ite_eq_left (show (first c).val = 0 from rfl)] at hzl
      exact hzl
  · rw [ite_eq_right h]
    rcases he with r|⟨ht,r|⟨hi,hr⟩⟩
    · exact .inl r
    · refine .inr ⟨ht,?_⟩
      have hle : sender i ≤ z.point.row := by
        rw [Fin.le_def,(successor_nonlast i h).1]
        exact r
      rcases hle.lt_or_eq with h'|h'
      · exact .inl h'
      · rw [← h',lowerTime_sender] at hzl
        exact .inr ⟨h',hzl⟩
    · rw [hi] at hr
      linarith

theorem left_lt_current {i : Row c} (hi : i.val ≠ 0) (d : Cut c) (x : Curve c) :
    (toLeft d x i).loc < (current d x i).loc :=
  mark_lt.mpr (.inr ⟨rfl,loc_lt.mpr (.inl (previous_lt hi))⟩)

theorem left_immediate (_hi : i.val ≠ 0) (h : lowerTime η d i = d i)
    {z : Mark c} (hz : z.point ∈ available η d x)
    (he : z.loc < (current d x i).loc) :
    z.loc ≤ (toLeft d x i).loc := by
  rw [mark_lt] at he
  rw [mark_le]
  simp only [toLeft,current,entry,loc_lt,loc_le] at he ⊢
  rcases he with r|⟨ht,r|⟨hr,hv⟩⟩
  · exact .inl r
  · refine .inr ⟨ht,?_⟩
    have hle : z.point.row ≤ previous i := by
      change z.point.row.val ≤ i.val-1
      change z.point.row.val < i.val at r
      omega
    rcases hle.lt_or_eq with hq|hq
    · exact .inl hq
    · exact .inr ⟨hq, hq ▸ hz.1.2⟩
  · have ht' := hz.1.1
    rw [hr,h] at ht'
    linarith

theorem near_current (hd : FeasibleCut η d) (h : w (d i) < |x (d i) i|) :
    Near (available η d x) (samples η d x w) (current d x i) (current d x i) :=
  Near.self (current_available hd _ _) ⟨current_available hd _ _,h⟩

theorem near_right (hd : FeasibleCut η d)
    (h : w (η.read (sender i) (d i)) < |x (η.read (sender i) (d i)) (sender i)|) :
    Near (available η d x) (samples η d x w) (current d x i) (toRight η d x i) := by
  have hl := current_lt_right η d x i
  exact ⟨current_available hd _ _,⟨right_available hd _ _,h⟩,
    fun _ _ he => (he.trans hl).le,fun _ hz he => next_immediate hz he,
    fun _ _ he => he.le.trans hl.le⟩

theorem near_left (hd : FeasibleCut η d) (hi : i.val ≠ 0) (hl : lowerTime η d i = d i)
    (hnow : |x (d i) i| ≤ w (d i)) (h : w (d (previous i)) < |x (d (previous i)) (previous i)|) :
    Near (available η d x) (samples η d x w) (current d x i) (toLeft d x i) := by
  refine ⟨current_available hd _ _,⟨current_available hd _ _,h⟩,
    fun _ hz he => left_immediate hi hl hz he,fun _ _ he =>
      ((left_lt_current hi d x).trans he).le,?_⟩
  intro z hz he
  have hu := unique_loc hz.1 (current_available hd _ _) (Prod.mk.inj (toLex.injective he)).2
  have h' := hz.2
  rw [hu] at h'
  exact False.elim (h'.not_ge hnow)

end Variation

end CyclicDelay
