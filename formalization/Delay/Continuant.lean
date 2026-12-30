module

public import Delay.SafeCircles

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open scoped ComplexConjugate
open Module End
variable {q : Coeff c} {η : Arguments c} {b : Bounds} {J : Set (Link c)}
  {ε rate T : ℝ} {U : Operators c} {z w : ℂ}

variable {u v : Row c → ℂ} {i : Row c} {s t : ℝ}


theorem prev_sender (hi : i ≠ lastRow c) : previous (sender i) = i :=
  (active_sender i (by rw [(successor_nonlast _ hi).1];omega)).1

theorem rows {P : Row c → Prop} (h₀ : P (first c))
    (h : ∀ i, i ≠ lastRow c → P i → P (previous i) → P (sender i)) (i : Row c) : P i := by
  have hg := row_induction (P := fun i => P i ∧ P (previous i)) ⟨h₀,h₀⟩
    (fun j hj hh => ⟨h j hj hh.1 hh.2,by rw [prev_sender hj];exact hh.1⟩) i
  exact hg.1

/-- Successive prefixes of a tridiagonal determinant. B at row zero is zero in
the applications. This convention also handles a common input column at m = 2. -/
def conti (A B : Row c → ℂ) (i : Row c) : ℂ :=
  if _h : i.val = 0 then 1 else
    A (previous i) * conti A B (previous i) -
      B (previous i) * conti A B (previous (previous i))
termination_by i.val
decreasing_by
  · exact previous_lt _h
  change i.val-1-1 < i.val
  omega

def stepC (A B : Row c → ℂ) (i : Row c) :=
  A i * conti A B i - B i * conti A B (previous i)

def finish (A B : Row c → ℂ) := stepC A B (lastRow c)

theorem conti_first (A B : Row c → ℂ) : conti A B (first c) = 1 := by
  rw [conti,dite_eq_left (show (first c).val = 0 from rfl)]

theorem conti_next (A B : Row c → ℂ) (hi : i ≠ lastRow c) :
    conti A B (sender i) = stepC A B i := by
  rw [conti,dite_eq_right (show (sender i).val ≠ 0 by rw [(successor_nonlast _ hi).1];omega),
    prev_sender hi]
  rfl

theorem conti_zero (A : Row c → ℂ) (h : ∃ i, A i = 0) : finish A 0 = 0 := by
  obtain ⟨i,hi⟩ := h
  have hh := row_reverse (P := fun i => stepC A 0 i = 0 → finish A 0 = 0) (fun h => h)
    (fun j hj hg he => hg (by rw [stepC,conti_next _ _ hj,he];simp)) i
  exact hh (by simp [stepC,hi])

theorem conti_limit {α : Type} {l : Filter α} {a b : α → Row c → ℂ} {A B : Row c → ℂ}
    (ha : ∀ j, Tendsto (fun n => a n j) l (𝓝 (A j)))
    (hb : ∀ j, Tendsto (fun n => b n j) l (𝓝 (B j))) (i : Row c) :
    Tendsto (fun n => conti (a n) (b n) i) l (𝓝 (conti A B i)) := by
  induction i using rows with
  | h₀ => simp [conti_first];exact tendsto_const_nhds
  | h i hi hp hq =>
    simp only [conti_next _ _ hi,stepC]
    exact ((ha i).mul hp).sub ((hb i).mul hq)

theorem finish_limit {α : Type} {l : Filter α} {a b : α → Row c → ℂ} {A B : Row c → ℂ}
    (ha : ∀ j, Tendsto (fun n => a n j) l (𝓝 (A j)))
    (hb : ∀ j, Tendsto (fun n => b n j) l (𝓝 (B j))) :
    Tendsto (fun n => finish (a n) (b n)) l (𝓝 (finish A B)) :=
  ((ha _).mul (conti_limit ha hb _)).sub ((hb _).mul (conti_limit ha hb _))

end Auto

end CyclicDelay
