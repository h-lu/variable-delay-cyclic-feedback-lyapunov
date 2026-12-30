module

public import Delay.Model
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

/-- The pointwise band gives surjectivity without a quantitative inverse bound. -/
theorem Clocks.onto {η : Arguments c} (h : Clocks η) (j : Row c) :
    Function.Surjective (η.read j) := by
  intro t
  have ht : t ∈ Icc (η.read j t) (η.read j (t+c.r)) :=
    ⟨sub_nonpos.mp (η.band j t).2, by linarith [(η.band j (t+c.r)).1]⟩
  obtain ⟨a, _, ha⟩ := intermediate_value_Icc (a := t) (b := t+c.r)
    (le_add_of_nonneg_right c.hr.le) (h j).1.continuousOn ht
  exact ⟨a, ha⟩

theorem Clocks.left_inv {η : Arguments c} (h : Clocks η) (j : Row c) (t : ℝ) :
    inverseClock η j (η.read j t) = t :=
  Function.leftInverse_invFun (h j).2.injective t

theorem Clocks.right_inv {η : Arguments c} (h : Clocks η) (j : Row c) (t : ℝ) :
    η.read j (inverseClock η j t) = t :=
  Function.rightInverse_invFun (h.onto j) t

theorem lag_range (η : Arguments c) (j : Row c) (t : ℝ) :
    lag η j t ∈ Icc 0 c.r := by
  unfold lag
  exact ⟨by linarith [(η.band j t).2], by linarith [(η.band j t).1]⟩

theorem rowSign_abs (i : Row c) : |rowSign i| = 1 := by
  unfold rowSign
  split
  · rcases c.hδ with h|h <;> simp [h]
  · simp

theorem continuous_segment (x : Curve c) : Continuous (segment x) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact x.continuous.comp (continuous_fst.add (continuous_subtype_val.comp continuous_snd))

theorem segment_at (x : Curve c) (t : ℝ) :
    segment x t ⟨0, neg_nonpos.mpr c.hr.le, le_rfl⟩ = x t := by
  change x (t + 0) = _
  rw [add_zero]

theorem segment_read (x : Curve c) (η : Arguments c) (t : ℝ) (i : Row c) :
    (observe η t (segment x t) i).2 = x (η.read (sender i) t) (sender i) := by
  change x (t + (η.read (sender i) t - t)) (sender i) = _
  rw [add_sub_cancel]

theorem norm_coord_le (φ : History c) (θ : Window c) (i : Row c) :
    ‖φ θ i‖ ≤ ‖φ‖ :=
  (norm_le_pi_norm (φ θ) i).trans (φ.norm_coe_le_norm θ)

theorem norm_now_le (x : Curve c) (s : ℝ) : ‖x s‖ ≤ ‖segment x s‖ := by
  simpa only [segment_at] using (segment x s).norm_coe_le_norm
    ⟨0, neg_nonpos.mpr c.hr.le, le_rfl⟩

theorem segment_add (x y : Curve c) (s : ℝ) :
    segment (x+y) s = segment x s + segment y s := rfl

theorem segment_sub (x y : Curve c) (s : ℝ) :
    segment (x-y) s = segment x s - segment y s := rfl

theorem segment_smul (a : ℝ) (x : Curve c) (s : ℝ) :
    segment (a • x) s = a • segment x s := rfl

theorem Solves.restrict {F : Law c} {x : Curve c} {s t a b : ℝ}
    (h : Solves F x s t) (hsa : s ≤ a) (hab : a ≤ b) (hbt : b ≤ t) :
    Solves F x a b := by
  refine ⟨hab, fun i => ⟨(h.2 i).1.mono ?_, ?_⟩⟩
  · rw [uIcc_of_le hab, uIcc_of_le h.1]
    exact Icc_subset_Icc hsa hbt
  · exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hsa hbt) (h.2 i).2

end CyclicDelay
