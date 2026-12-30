module

public import Delay.Generic

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Asymptotic
open Variation

/-- Limit position and oriented sign of a sequence of retained samples.
The limiting value at the position is allowed to vanish. -/
structure Site (c : Cycle) where
  row : Row c
  time : ℝ
  σ : ℝ
  sign : |σ| = 1

namespace Site

def pin (e : Site c) (y : Curve c) (s : ℝ) : Mark c := ⟨0,entry y e.row s⟩
def atPin (e : Site c) (y : Curve c) := e.pin y e.time
def input (e : Site c) (η : Arguments c) (y : Curve c) := e.σ * drive η y e.row e.time

structure ValidAt (e : Site c) (η : Arguments c) (y : Curve c) (s : ℝ) : Prop where
  stored : e.time ∈ Icc (η.read e.row s) s
  orientation : 0 ≤ e.σ*y e.time e.row

structure Follows (e : Site c) (p : ℕ → Sample c) : Prop where
  row : ∀ᶠ n in along, (p n).row = e.row
  time : Tendsto (fun n => (p n).time) along (𝓝 e.time)
  oriented : ∀ᶠ n in along, 0 < e.σ*(p n).value

/-- Work inside the limiting list. A nonzero representative can be a
neighbor in the signed continuation, or an interior sample tending to the zero. -/
structure Match (e : Site c) (η : Arguments c) (y : Curve c) (s : ℝ)
    (u : ℕ → ℝ) (m : ℕ → Mark c) : Prop where
  tends : Tendsto u along (𝓝 e.time)
  near : ∀ᶠ n in along, Near (available η (commonTime c s) y) (atTime η y s)
    (e.pin y (u n)) (m n)
  oriented : ∀ᶠ n in along, 0 < e.σ*(m n).val
  before : y e.time e.row = 0 → e.input η y < 0 → ∀ᶠ n in along, (m n).loc < (e.atPin y).loc
  after : y e.time e.row = 0 → 0 < e.input η y → ∀ᶠ n in along, (e.atPin y).loc < (m n).loc

variable {e f : Site c} {η : Arguments c} {q : Coeff c} {y : Curve c}
  {b : Bounds} {s a z : ℝ} {u v : ℕ → ℝ} {m w : ℕ → Mark c}

theorem valid_pin (e : Site c) (y : Curve c) {r : ℝ} (h : r ∈ Icc (η.read e.row s) s) :
    (e.pin y r).point ∈ available η (commonTime c s) y := ⟨h,rfl⟩

theorem pin_val (e : Site c) (y : Curve c) (r : ℝ) : (e.pin y r).val = y r e.row := by
  simp [pin,Mark.val,entry]

theorem pin_lt (e : Site c) (y : Curve c) {r t : ℝ} (h : r < t) :
    (e.pin y r).loc < (e.pin y t).loc :=
  mark_lt.mpr (.inr ⟨rfl,loc_lt.mpr (.inr ⟨rfl,h⟩)⟩)

theorem pin_near (e : Site c) (y : Curve c) {r : ℝ} (h : r ∈ Icc (η.read e.row s) s)
    (hn : y r e.row ≠ 0) :
    Near (available η (commonTime c s) y) (atTime η y s) (e.pin y r) (e.pin y r) :=
  Near.self (e.valid_pin y h) ⟨e.valid_pin y h,abs_pos.mpr hn⟩

theorem ValidAt.nonzero (h : e.ValidAt η y s) (hn : y e.time e.row ≠ 0) :
    ∃ u m, e.Match η y s u m := by
  have hσ : e.σ ≠ 0 := abs_pos.mp (by rw [e.sign]; exact one_pos)
  refine ⟨fun _ => e.time,fun _ => e.pin y e.time,tendsto_const_nhds,
    Eventually.of_forall fun _ => e.pin_near y h.stored hn,Eventually.of_forall fun _ => ?_,
    fun he => (hn he).elim,fun he => (hn he).elim⟩
  rw [pin_val]
  exact h.orientation.lt_of_ne (mul_ne_zero hσ hn).symm

theorem Match.order (h : e.Match η y s u m) (g : f.Match η y s v w)
    (he : (e.atPin y).loc < (f.atPin y).loc) :
    ∀ᶠ n in along, (m n).loc ≤ (w n).loc := by
  have hh : ∀ᶠ n in along, (e.pin y (u n)).loc < (f.pin y (v n)).loc := by
    simp only [atPin,pin,entry,mark_lt,loc_lt,lt_self_iff_false,true_and,
      false_or] at he ⊢
    rcases he with hr|⟨hr,ht⟩
    · exact Eventually.of_forall fun _ => Or.inl hr
    · exact (h.tends.eventually_lt g.tends ht).mono fun _ hn => Or.inr ⟨hr,hn⟩
  filter_upwards [hh,h.near,g.near] with n hn hm hw
  exact hm.order hw (fun _ hp => hp.1) hn

theorem Match.wrap (h : e.Match η y s u m) (g : f.Match η y s v w) :
    ∀ᶠ n in along, (m n).loc ≤ (w n).next.loc := by
  filter_upwards [h.near,g.near] with n hm hw
  exact hm.wrap hw (fun _ hp => hp.1) (mark_lt.mpr (Or.inl (show (0:ℤ) < 0+1 by norm_num)))

end Site
end Asymptotic

end CyclicDelay
