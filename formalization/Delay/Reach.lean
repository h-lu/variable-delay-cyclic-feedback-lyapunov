module

public import Delay.MovingStart

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Asymptotic Variation
variable {p : Parameters} {w : Design c p} {d : Data c} {s t h α : ℝ}
  {φ : History c} {j k : ℕ}

theorem Data.cancel (d : Data c) (h : ℝ) : (d.shift h).shift (-h) = d := by
  simp [Data.shift,shift_cancel]

theorem Data.eq_of_period (d : Data c) (h : ℝ) (hl : ∀ j, Function.Periodic (lag d.η j) h)
    (hc : ∀ j, Function.Periodic (d.cover j) h) (he : Function.Periodic d.error h) :
    d.shift h = d := by
  have hη : d.η.shift h = d.η := by
    have hh : (d.η.shift h).read = d.η.read := by
      funext i t
      have ht := hl i t
      unfold lag at ht
      change d.η.read i (t+h)-h = d.η.read i t
      linarith
    exact (show ∀ x y : Arguments c, x.read = y.read → x = y from by
      rintro ⟨_,_⟩ ⟨_,_⟩; simp) _ _ hh
  simp only [Data.shift,hη,show (fun i t => d.cover i (t+h)) = d.cover from
    funext fun i => funext (hc i),show (fun t => d.error (t+h)) = d.error from funext he]

namespace Tolerances

/-- Reach by some full-time control from a wide starting test. -/
def Raw (r : Tolerances w) (d : Data c) (k : ℕ) (t : ℝ) (φ : History c) : Prop :=
  ∃ (g : Control p d) (x : Curve c) (a : ℝ), a ≤ t ∧ Forward g.run x a ∧
    w.Wide d.η r.ρ k a (segment x a) ∧ segment x t = φ

/-- Closure is in time and in the full sup norm of the history. -/
def Reach (r : Tolerances w) (d : Data c) (k : ℕ) (t : ℝ) (φ : History c) : Prop :=
  (t,φ) ∈ closure {z : ℝ × History c | r.Raw d k z.1 z.2}

variable {r : Tolerances w}

theorem reach_closed (r : Tolerances w) (d : Data c) (k : ℕ) :
    IsClosed {z : ℝ × History c | r.Reach d k z.1 z.2} := isClosed_closure

theorem Raw.reach (hh : r.Raw d k t φ) : r.Reach d k t φ := subset_closure hh

theorem of_wide (hd : Admissible p r.ν d) (hh : w.Wide d.η r.ρ k t φ) : r.Reach d k t φ := by
  let g := Control.defaultControl hd
  obtain ⟨x,he,hx⟩ := (g.bounds hd).exists_forward t φ
  exact Raw.reach ⟨g,x,t,le_rfl,hx,by rwa [he],he⟩

theorem zero (hd : Admissible p r.ν d) (hk : parity c k) (t : ℝ) :
    r.Reach d k t 0 := of_wide hd (Test.zero _ _ _ hk t)

theorem Reach.level (hh : r.Reach d j t φ) (hj : j ≤ k) : r.Reach d k t φ := by
  refine closure_mono ?_ hh
  rintro z ⟨g,x,a,ha,hx,hw,he⟩
  exact ⟨g,x,a,ha,hx,Test.level hw hj,he⟩

theorem Reach.smul (hh : r.Reach d k t φ) (ha : α ≠ 0) : r.Reach d k t (α • φ) := by
  obtain ⟨z,hz,he⟩ := of_closure hh
  apply mem_closure_of_tendsto (he.fst_nhds.prodMk_nhds (he.snd_nhds.const_smul α))
  refine Eventually.of_forall fun n => ?_
  obtain ⟨g,x,a,hl,hx,hw,hφ⟩ := hz n
  exact ⟨g.scale α,α • x,a,hl,g.scale_forward hx α,Test.smul_segment hw ha,
    by dsimp; rw [segment_smul,hφ]⟩

theorem Reach.shift (hd : Admissible p r.ν d) (hh : r.Reach d k t φ) (h : ℝ) :
    r.Reach (d.shift h) k (t-h) φ := by
  obtain ⟨z,hz,he⟩ := of_closure hh
  apply mem_closure_of_tendsto ((he.fst_nhds.sub_const h).prodMk_nhds he.snd_nhds)
  refine Eventually.of_forall fun n => ?_
  obtain ⟨g,x,a,hl,hx,hw,hφ⟩ := hz n
  refine ⟨g.shift h,shiftCurve x h,a-h,sub_le_sub hl le_rfl,
    g.translate hd h (by rwa [sub_add_cancel]),(test_shift _ _ _ _ _ _ _).mpr ?_,?_⟩
  · rwa [sub_add_cancel]
  · dsimp; rwa [segment_shift,sub_add_cancel]

theorem reach_shift (hd : Admissible p r.ν d) (h : ℝ) :
    r.Reach (d.shift h) k t φ ↔ r.Reach d k (t+h) φ := by
  constructor
  · intro hh
    simpa only [Data.cancel,sub_neg_eq_add] using hh.shift (hd.shift h) (-h)
  · intro hh
    simpa only [add_sub_cancel_right] using hh.shift hd h

end Tolerances


end CyclicDelay
