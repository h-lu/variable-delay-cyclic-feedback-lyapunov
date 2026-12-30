module

public import Delay.ReachEnd

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Asymptotic
variable {p : Parameters} {w : Design c p} {d : Data c} {s t : ℝ} {φ : History c}
  {r : Tolerances w} {k j : ℕ}

namespace Tolerances

def index (r : Tolerances w) (d : Data c) : Index c := fun t φ =>
  if h : ∃ k, Level c w.P k ∧ r.Reach d k t φ then (Nat.find h : ℕ∞) else ⊤

theorem Reach.inside (hk : Level c w.P k) (hh : r.Reach d k t φ) :
    Inside (r.index d) k t φ := by
  have he : ∃ j, Level c w.P j ∧ r.Reach d j t φ := ⟨k,hk,hh⟩
  rw [Inside,index,dite_eq_left he]
  exact ENat.natCast_le_natCast.mpr (Nat.find_min' he ⟨hk,hh⟩)

theorem spec (hh : r.index d t φ < ⊤) :
    ∃ k : ℕ, r.index d t φ = (k:ℕ∞) ∧ Level c w.P k ∧ r.Reach d k t φ := by
  unfold index at hh ⊢
  split
  · next h => exact ⟨Nat.find h,rfl,Nat.find_spec h⟩
  · simp_all

theorem below (hh : Inside (r.index d) k t φ) :
    ∃ j, j ≤ k ∧ Level c w.P j ∧ r.Reach d j t φ := by
  obtain ⟨j,hj,hp,hℓ⟩ := spec (lt_of_le_of_lt hh (ENat.natCast_lt_top k))
  exact ⟨j,ENat.natCast_le_natCast.mp (hj.symm.trans_le hh),hp,hℓ⟩

theorem reached (hh : Inside (r.index d) k t φ) : r.Reach d k t φ := by
  obtain ⟨j,hj,_,hl⟩ := below hh
  exact hl.level hj

theorem below_of_finite (hh : r.index d t φ < ⊤) :
    Inside (r.index d) w.P t φ := by
  obtain ⟨k,he,hk,_⟩ := spec hh
  exact he.trans_le (ENat.natCast_le_natCast.mpr hk.2)

theorem closed (r : Tolerances w) (d : Data c) : ClosedSublevels (r.index d) := by
  intro k
  apply isClosed_of_closure_subset
  intro z hz
  obtain ⟨u,hu,he⟩ := of_closure hz
  have hf : ∀ᶠ n in along, ∃ j : Fin (k+1),
      Level c w.P j.val ∧ r.Reach d j.val (u n).1 (u n).2 := by
    apply Eventually.of_forall
    intro n
    obtain ⟨j,hj,hp,hj'⟩ := below (show Inside (r.index d) k (u n).1 (u n).2 from hu n)
    exact ⟨⟨j,Nat.lt_succ_of_le hj⟩,hp,hj'⟩
  obtain ⟨j,hj⟩ := along_exists.mp hf
  have hh : r.Reach d j.val z.1 z.2 :=
    (r.reach_closed d j.val).mem_of_tendsto he (hj.mono fun _ hn => hn.2)
  exact le_trans (hh.inside hj.exists.choose_spec.1)
    (ENat.natCast_le_natCast.mpr (Nat.le_of_lt_succ j.isLt))

theorem conic (hd : Admissible p r.ν d) : Conic (r.index d) := by
  intro k t φ hh α
  obtain ⟨j,hj,hp,hl⟩ := below (show Inside (r.index d) k t φ from hh)
  have hr : r.Reach d j t (α • φ) := by
    by_cases he : α = 0
    · rw [he,zero_smul]
      exact zero hd hp.1 _
    · exact hl.smul he
  exact le_trans (hr.inside hp) (ENat.natCast_le_natCast.mpr hj)

theorem index_shift (hd : Admissible p r.ν d) (h t : ℝ) :
    r.index (d.shift h) t = r.index d (t+h) := by
  funext φ
  apply le_antisymm
  · rcases lt_or_eq_of_le (le_top : r.index d (t+h) φ ≤ ⊤) with hh|hh
    · obtain ⟨j,hj,hp,hl⟩ := spec hh
      rw [hj]; exact ((reach_shift hd h).mpr hl).inside hp
    rw [hh]; exact le_top
  · rcases lt_or_eq_of_le (le_top : r.index (d.shift h) t φ ≤ ⊤) with hh|hh
    · obtain ⟨j,hj,hp,hl⟩ := spec hh
      rw [hj]; exact ((reach_shift hd h).mp hl).inside hp
    rw [hh]; exact le_top

theorem symmetries (hd : Admissible p r.ν d) : Symmetries d (r.index d) := by
  have hp (h : ℝ) (hl : ∀ j, Function.Periodic (lag d.η j) h)
      (hc : ∀ j, Function.Periodic (d.cover j) h) (he : Function.Periodic d.error h) :
      Function.Periodic (r.index d) h := by
    intro t
    rw [← index_shift hd,d.eq_of_period h hl hc he]
  refine ⟨?_,fun h _ => hp h⟩
  rintro ⟨hl,hc,he⟩ s t
  simpa only [add_sub_cancel] using hp (s-t) (fun j u => hl j _ _) (fun j u => hc j _ _)
    (fun u => he _ _) t

end Tolerances


end CyclicDelay
