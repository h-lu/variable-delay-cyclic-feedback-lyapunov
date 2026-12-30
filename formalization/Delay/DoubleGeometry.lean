module

public import Delay.Block

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Prescribe

variable {η : Arguments c} {j : Row c} {t s v h b a : ℝ}

theorem slot_limits (ht : DoubleSlot η j h b v t) (hh : 0 < h) :
    4*h ≤ c.r ∧ t-2*c.r ≤ η.read j v ∧ η.read j v + 2*h ≤ t := by
  have h₀ := η.read_ge (first c) t
  have h₁ := ht.early
  have h₂ := ht.late
  exact ⟨by linarith, by linarith [η.read_ge j v], by linarith [η.read_le j v]⟩

def twoY (c : Cycle) (u t : ℝ) : Smooth :=
  blend (outerCut c) t 1 (quadratic u t)

def quadBound (c : Cycle) : ℝ := max 1 (10*c.r*(8*c.r))

theorem quad_pos (c : Cycle) : 0 < quadBound c :=
  one_pos.trans_le (le_max_left _ _)

theorem quad_small (ht : DoubleSlot η j h b v t) (hh : 0 < h)
    (s : ℝ) (hs : |s-t| ≤ 8*c.r) :
    |(quadratic (η.read j v) t).val s| ≤ quadBound c := by
  obtain ⟨_,hv,hu⟩ := slot_limits ht hh
  change |(s-η.read j v)*(s-t)| ≤ _
  have hd : |s-η.read j v| ≤ 10*c.r := by
    rw [abs_le] at hs ⊢
    constructor <;> linarith [c.hr]
  rw [abs_mul]
  exact (mul_le_mul hd hs (abs_nonneg _) (by linarith [c.hr])).trans (le_max_right _ _)

theorem quad_slope (ht : DoubleSlot η j h b v t) (hh : 0 < h)
    (s : ℝ) (hs : |s-t| ≤ 8*c.r) :
    |(quadratic (η.read j v) t).slope s| ≤ 18*c.r := by
  obtain ⟨_,hv,hu⟩ := slot_limits ht hh
  change |(s-t)+(s-η.read j v)| ≤ _
  rw [abs_le] at hs ⊢
  constructor <;> linarith [c.hr]

theorem twoY_bound (ht : DoubleSlot η j h b v t) (hh : 0 < h) (s : ℝ) :
    |(twoY c (η.read j v) t).val s| ≤ quadBound c :=
  blend_bound (outerCut c) t (a := 1)
    (by rw [abs_one]; exact le_max_left _ _) (quad_small ht hh) s

theorem twoY_eq (c : Cycle) (a t : ℝ) (hs : |s-t| ≤ 7*c.r) :
    (twoY c a t).val s = (s-a)*(s-t) := blend_core _ _ _ _ hs

theorem twoY_slope (c : Cycle) (a t : ℝ) (hs : |s-t| < 7*c.r) :
    (twoY c a t).slope s = (s-t)+(s-a) := blend_core_slope _ _ _ _ hs

def signal (η : Arguments c) (j : Row c) (v t s : ℝ) : ℝ :=
  (twoY c (η.read j v) t).val (η.read j s)

theorem signal_cont (hη : Clocks η) (j : Row c) (v t : ℝ) :
    Continuous (signal η j v t) :=
  (twoY c (η.read j v) t).continuous.comp (hη j).1

theorem signal_eq (η : Arguments c) (j : Row c) (v t : ℝ) (hs : |s-t| ≤ 5*c.r) :
    signal η j v t s = (η.read j s-η.read j v)*(η.read j s-t) := by
  apply twoY_eq
  rw [abs_le] at hs ⊢
  constructor <;> linarith [η.read_le j s,η.read_ge j s,c.hr]

theorem signal_early (hη : Clocks η) (ht : DoubleSlot η j h b v t) (hh : 0 < h) (hb : 0 < b)
    (hs : s ∈ Icc (t-5*c.r) (η.read (first c) t+h)) : b^2 ≤ signal η j v t s := by
  obtain ⟨_,_,hv⟩ := slot_limits ht hh
  have hle := ((hη j).2.monotone hs.2).trans ht.pre
  rw [signal_eq _ _ _ _ (abs_le.mpr ⟨by linarith [hs.1],
    by linarith [hs.2,ht.early,ht.late,c.hr]⟩), ← neg_mul_neg, neg_sub, neg_sub, sq]
  exact mul_le_mul (by linarith) (by linarith) hb.le (by linarith)

theorem signal_late (hη : Clocks η) (ht : DoubleSlot η j h b v t) (hh : 0 < h) (hb : 0 < b)
    (hs : s ∈ Icc (t+h) (t+2*h)) : signal η j v t s ≤ -(b^2) := by
  have hu := (slot_limits ht hh).1
  have hlo := ht.mid.trans ((hη j).2.monotone hs.1)
  have hhi := ((hη j).2.monotone hs.2).trans ht.post
  rw [signal_eq _ _ _ _ (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
  have he : b*b ≤ (η.read j s - η.read j v)*(t-η.read j s) :=
    mul_le_mul (by linarith) (by linarith) hb.le (by linarith)
  linarith

def twoMargin (h b : ℝ) := min 1 (min (h*b^2) (min h ((b/2)^2)))

theorem twoMargin_pos (hh : 0 < h) (hb : 0 < b) : 0 < twoMargin h b := by
  unfold twoMargin
  positivity

/-- A small ordinate can only occur near one of the two roots. Both regions
lie in the part where the polynomial is unchanged by the interpolation. -/
theorem near_root (ht : DoubleSlot η j h b v t) (hh : 0 < h) (hb : 0 < b) (hbh : b ≤ h)
    (hs : |(twoY c (η.read j v) t).val s| < twoMargin h b) :
    |s-t| < 7*c.r ∧ (|s-η.read j v| < b/2 ∨ |s-t| < b/2) := by
  obtain ⟨hr,hv,hu⟩ := slot_limits ht hh
  have he : (twoY c (η.read j v) t).val s < twoMargin h b :=
    (le_abs_self _).trans_lt hs
  have hsq : twoMargin h b ≤ (b/2)^2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc : |s-t| < 7*c.r := by
    by_contra! hh'
    apply he.not_ge
    apply blend_lower (outerCut c) t (min_le_left _ _)
    apply hsq.trans
    change (b/2)^2 ≤ (s-η.read j v)*(s-t)
    rw [sq]
    rw [le_abs] at hh'
    rcases hh' with r|r
    · exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    · rw [← neg_mul_neg (s-η.read j v)]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨hc,?_⟩
  rw [twoY_eq _ _ _ hc.le, abs_mul] at hs
  by_contra! hfar
  apply hs.not_ge
  rw [sq] at hsq
  exact hsq.trans (mul_le_mul hfar.1 hfar.2 (by positivity) (abs_nonneg _))

/-- Two smooth positive pads, supported on [a,a+h] and equal to one on
the middle half. This is used only for the input gain, not the clocks. -/
def padCut (hh : 0 < h) : Cut := ⟨h/4, h/2, by positivity, by linarith⟩

def pad (hh : 0 < h) (a s : ℝ) : ℝ := padCut hh (s - (a+h/2))

theorem pad_cont (hh : 0 < h) (a : ℝ) : Continuous (pad hh a) :=
  (padCut hh).continuous.comp (continuous_id.sub continuous_const)

theorem pad_ge (hh : 0 < h) (a s : ℝ) : 0 ≤ pad hh a s := (padCut hh).nonneg

theorem pad_le (hh : 0 < h) (a s : ℝ) : pad hh a s ≤ 1 := (padCut hh).le_one

theorem pad_off (hh : 0 < h) (hs : s ≤ a ∨ a+h ≤ s) : pad hh a s = 0 := by
  apply (padCut hh).zero_of_le_dist
  rw [Real.dist_eq,sub_zero]
  change h/2 ≤ |s-(a+h/2)|
  rw [le_abs]
  rcases hs with hs|hs
  · exact .inr (by linarith)
  · exact .inl (by linarith)

theorem pad_on (hh : 0 < h) (hs : s ∈ Icc (a+h/4) (a+3*h/4)) : pad hh a s = 1 := by
  apply (padCut hh).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq,sub_zero]
  change |s-(a+h/2)| ≤ h/4
  rw [abs_le]
  constructor <;> linarith [hs.1,hs.2]

end Prescribe

end CyclicDelay
