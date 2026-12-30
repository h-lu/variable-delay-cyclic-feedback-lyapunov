module

public import Delay.Evolution

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

variable {q : Coeff c} {η ξ : Arguments c} {b : Bounds} {E : ℝ → ℝ} {u e : Signal c}
  {p : Parameters} {d : Data c} {ν ν₀ s t : ℝ} {x : Curve c}

def controlled (q : Coeff c) (ξ : Arguments c) (E : ℝ → ℝ) (u : Signal c) : Law c :=
  fun v φ i => rhs q ξ v φ i + u i v * E v * ‖φ‖

def controlSignal (E : ℝ → ℝ) (u : Signal c) (x : Curve c) : Signal c :=
  fun i v => u i v * E v * ‖segment x v‖

def normalized (E : ℝ → ℝ) (e : Signal c) (x : Curve c) : Signal c := fun i v =>
  max (-1) (min 1 (e i v / (E v * ‖segment x v‖)))

theorem normalized_bound {z w : ℝ} (h : |z| ≤ w) :
    max (-1) (min 1 (z / w)) * w = z := by
  have hw := (abs_nonneg _).trans h
  have hz : |z / w| ≤ 1 := by
    rw [abs_div, abs_of_nonneg hw]
    exact div_le_one_of_le₀ h hw
  rw [min_eq_right (abs_le.mp hz).2, max_eq_right (abs_le.mp hz).1]
  rcases hw.eq_or_lt with he|hp
  · subst w
    simp [abs_nonpos_iff.mp h]
  · exact div_mul_cancel₀ z hp.ne'

theorem normalized_range (hE : AEMeasurable E volume) (he : MeasurableSignal e)
    (x : Curve c) (i : Row c) : InRange (normalized E e x i) (-1) 1 := by
  refine ⟨aemeasurable_const.max (aemeasurable_const.min
    ((he i).div (hE.mul (continuous_segment x).norm.aemeasurable))), ?_⟩
  filter_upwards with v
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem Inclusion.normalized_eq (hx : Inclusion q ξ E e x s t) (i : Row c) :
    ∀ᵐ v ∂volume.restrict (Icc s t), controlSignal E (normalized E e x) x i v = e i v := by
  filter_upwards [hx.2 i] with v hv
  unfold controlSignal normalized
  rw [mul_assoc]
  exact normalized_bound hv

theorem Inclusion.controlled (hx : Inclusion q ξ E e x s t) :
    Solves (CyclicDelay.controlled q ξ E (normalized E e x)) x s t := by
  apply hx.1.congr_law
  intro i
  filter_upwards [hx.normalized_eq i] with v hv
  exact congrArg (rhs q ξ v (segment x v) i + ·) hv.symm

theorem Permitted.control_bounds (h : Permitted p d q ξ) (hd : Admissible p ν₀ d)
    (hu : ∀ i, InRange (u i) (-1) 1) :
    LawBounds (controlled q ξ d.error u) (4*p.bounds.M) := by
  rw [show 4*p.bounds.M = 3*p.bounds.M + p.bounds.M by ring]
  exact (h.1.lawBounds fun j => (h.2.2 j).1).add
    (CyclicDelay.control_bounds p.bounds hu hd.2.2.2.2.2.2.1)

theorem BoundedBy.constant_controlIVP (h : BoundedBy q b) (hξ : Actual η ξ ν) (hν : 0 ≤ ν) :
    ControlIVP q ξ (fun _ => ν) := by
  intro u hu
  let b' : Bounds := ⟨max 1 ν, 1, le_max_left _ _, one_pos, le_max_left _ _⟩
  have hν' : InRange (fun _ => ν) 0 b'.M :=
    ⟨aemeasurable_const, Eventually.of_forall fun _ => ⟨hν, le_max_right _ _⟩⟩
  exact ((h.lawBounds fun j => (hξ j).1).add (control_bounds b' hu hν')).wellPosed

end CyclicDelay
