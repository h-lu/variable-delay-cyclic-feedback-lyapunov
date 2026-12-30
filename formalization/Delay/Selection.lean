module

public import Delay.Envelope

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Envelope

def left (x : Curve c) (i : Row c) (t : ℝ) : ℝ :=
  if i.val = 0 then 0 else x t (previous i)

def gatedLeft (η : Arguments c) (x : Curve c) (i : Row c) (t : ℝ) : ℝ :=
  if 0 < lag η i t then 0 else left x i t

def mix (b : Bounds) (η : Arguments c) (x : Curve c) (i : Row c) (t : ℝ) :=
  fraction b (x t i) (gatedLeft η x i t) (drive η x i t) (deriv (fun s => x s i) t)

/-- A measurable selector in the original coefficient box, defined on ℝ. -/
def chooseCoeff (b : Bounds) (η : Arguments c) (x : Curve c) : Coeff c where
  a i t := diag b (mix b η x i t) (x t i)
  b i t := upper b (mix b η x i t) (drive η x i t)
  back j t := if 0 < lag η j.val t then 0 else
    back b (mix b η x j.val t) (gatedLeft η x j.val t)

variable {b : Bounds} {η : Arguments c} {x : Curve c} {i : Row c} {t : ℝ}

theorem continuous_left (x : Curve c) (i : Row c) : Continuous (left x i) := by
  unfold left
  by_cases h : i.val = 0
  · simp only [ite_eq_left h]; exact continuous_const
  · simp only [ite_eq_right h]; exact continuous_coord x _

theorem measurable_gatedLeft (h : Clocks η) (x : Curve c) (i : Row c) :
    Measurable (gatedLeft η x i) :=
  Measurable.ite (measurableSet_lt measurable_const (h.lag_continuous i).measurable)
    measurable_const (continuous_left x i).measurable

theorem measurable_mix (b : Bounds) (h : Clocks η) (x : Curve c) (i : Row c) :
    Measurable (mix b η x i) := by
  have hv := (continuous_coord x i).measurable
  have hl := measurable_gatedLeft h x i
  have hr := (h.continuous_drive x i).measurable
  have hd := measurable_deriv (fun s => x s i)
  unfold mix fraction center width
  fun_prop

theorem mix_le (b : Bounds) (η : Arguments c) (x : Curve c) (i : Row c) (t : ℝ) :
    |mix b η x i t| ≤ 1 := abs_fraction _ _ _ _ _

theorem chosen_bounds (b : Bounds) (h : Clocks η) (x : Curve c) :
    BoundedBy (chooseCoeff b η x) b := by
  constructor
  · intro i
    have hv := (continuous_coord x i).measurable
    have hr := (h.continuous_drive x i).measurable
    have hm := measurable_mix b h x i
    exact ⟨⟨Measurable.aemeasurable (by simp only [chooseCoeff,diag,unit]; fun_prop),
      Eventually.of_forall fun t => diag_bound b (mix_le b η x i t) _⟩,
      ⟨Measurable.aemeasurable (by simp only [chooseCoeff,upper,unit]; fun_prop),
      Eventually.of_forall fun t => upper_bound b (mix_le b η x i t) _⟩⟩
  · intro j
    have hl := measurable_gatedLeft h x j.val
    have hm := measurable_mix b h x j.val
    constructor
    · apply Measurable.aemeasurable
      refine Measurable.ite (measurableSet_lt measurable_const (h.lag_continuous j.val).measurable)
        measurable_const ?_
      unfold back unit
      fun_prop
    · filter_upwards with t
      simp only [chooseCoeff]
      split
      · exact ⟨le_rfl,b.pos.le⟩
      · exact back_bound b (mix_le _ _ _ _ _) _

theorem chosen_gate (b : Bounds) (η : Arguments c) (x : Curve c) :
    Gated η (chooseCoeff b η x) := by
  intro j
  filter_upwards with t
  rcases (lag_range η j.val t).1.eq_or_lt with h|h
  · exact Or.inl h.symm
  · exact Or.inr (ite_eq_left h)

theorem chosen_left (b : Bounds) (η : Arguments c) (x : Curve c) (i : Row c) (t : ℝ) :
    backCoeff (chooseCoeff b η x) i t * x t (previous i) =
      back b (mix b η x i t) (gatedLeft η x i t) * gatedLeft η x i t := by
  by_cases hi : i.val = 0 <;> by_cases hg : 0 < lag η i t <;>
    simp [backCoeff,chooseCoeff,gatedLeft,left,hi,hg]

def Velocity (b : Bounds) (η : Arguments c) (x : Curve c) (i : Row c) (t : ℝ) :=
  ∀ σ : ℝ, |σ| = 1 → σ*deriv (fun s => x s i) t ≤
    cap b σ (x t i) (gatedLeft η x i t) (drive η x i t)

theorem Velocity.chosen (h : Velocity b η x i t) :
    rhs (chooseCoeff b η x) η t (segment x t) i = deriv (fun s => x s i) t := by
  rw [rhs_segment,chosen_left]
  exact select h

theorem trial_cap {p : Parameters} (d : Trial c p) (drop : Prop)
    (x : Curve c) (i : Row c) {σ : ℝ} (hσ : |σ| = 1) :
    ∀ᵐ t, σ*d.mainTerm drop x i t ≤
      cap p.bounds σ (x t i) (if drop then 0 else left x i t) (drive d.ξ x i t) := by
  filter_upwards [(d.bounds.1 i).1.2,(d.bounds.1 i).2.2,(d.bounds.backCoeff i).2]
    with t ha hb hc
  have hh := velocity_bound (v := x t i) (l := if drop then 0 else left x i t)
    (r := drive d.ξ x i t) hσ ha hc hb
  by_cases hi : i.val = 0
  · simpa [Trial.mainTerm,backCoeff,hi] using hh
  · simpa [Trial.mainTerm,left,hi] using hh

end Envelope

end CyclicDelay
