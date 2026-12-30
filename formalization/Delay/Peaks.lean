module

public import Delay.Batch

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Asymptotic
open Chain

/-- All k alternating values exceed the requested threshold. -/
structure Peaks (f : ℝ → ℝ) (u v σ : ℝ) (k : ℕ) (T : ℕ → ℝ) (C : ℝ) : Prop
    extends Alt f u v σ k T where
  high : ∀ i < k, C < |f (T i)|

variable {f : ℝ → ℝ} {u v s t σ C B D : ℝ} {k i : ℕ} {T : ℕ → ℝ}

theorem Peaks.enlarge (h : Peaks f u v σ k T C) (hs : s ≤ u) (ht : v ≤ t) :
    Peaks f s t σ k T C :=
  ⟨⟨h.sign,fun i hi => Ioo_subset_Ioo hs ht (h.inside i hi),h.order,h.positive⟩,h.high⟩

def knot (u v : ℝ) (T : ℕ → ℝ) (k j : ℕ) :=
  if j ≤ k then prior u T j else v

theorem Peaks.gap (h : Peaks f u v σ k T C) (hk : 0 < k) (hi : i ≤ k) :
    u ≤ knot u v T k i ∧ knot u v T k i < knot u v T k (i+1) ∧ knot u v T k (i+1) ≤ v := by
  rw [knot,ite_eq_left hi,knot]
  refine ⟨h.prior_le hi,?_⟩
  rcases hi.eq_or_lt with rfl|hi
  · rw [ite_eq_right (by omega)]
    cases i with
    | zero => omega
    | succ j => exact ⟨(h.inside j (by omega)).2,le_rfl⟩
  · rw [ite_eq_left (show i+1 ≤ k from hi),prior]
    exact ⟨h.prior_lt hi,(h.inside _ hi).2.le⟩

theorem Peaks.jump (h : Peaks f u v σ k T (B+D)) (hk : 0 < k) (hi : i ≤ k)
    (hb : 0 ≤ B) (hu : |f u| ≤ B) (hv : |f v| ≤ B) :
    D ≤ phase σ i * (f (knot u v T k (i+1)) - f (knot u v T k i)) := by
  have bound (r : ℝ) (hr : |f r| ≤ B) :
      -B ≤ phase σ i*f r ∧ phase σ i*f r ≤ B :=
    abs_le.mp (by rw [abs_mul,phase_abs h.sign,one_mul]; exact hr)
  rw [knot,knot,ite_eq_left hi,mul_sub]
  rcases hi.eq_or_lt with rfl|hi
  · rw [ite_eq_right (by omega)]
    have hh := (bound v hv).1
    cases i with
    | zero => omega
    | succ j =>
      have hx : j < j+1 := by omega
      rw [prior,phase_step σ j,neg_mul,neg_mul,h.abs hx]
      rw [phase_step,neg_mul] at hh
      linarith [h.high j hx]
  · rw [ite_eq_left (show i+1 ≤ k from hi),prior,h.abs hi]
    have h0 : phase σ i*f (prior u T i) ≤ B := by
      cases i with
      | zero => exact (bound u hu).2
      | succ j =>
        rw [prior,phase_step,neg_mul]
        exact (neg_nonpos.mpr (h.positive _ (by omega)).le).trans hb
    linarith [h.high i hi]

theorem Peaks.gain {g : ℝ → ℝ} (h : Peaks f u v σ k T (B+D)) (hk : 0 < k)
    (hb : 0 ≤ B) (hu : |f u| ≤ B) (hv : |f v| ≤ B)
    (step : ∀ i ≤ k, ∀ r w, u ≤ r → r < w → w ≤ v → D ≤ phase σ i*(f w-f r) →
      ∃ x ∈ Ioo r w, 0 < phase σ i*g x ∧ C < |g x|) :
    ∃ U, Peaks g u v σ (k+1) U C := by
  have hh (i : ℕ) (hi : i ≤ k) :=
    step i hi _ _ (h.gap hk hi).1 (h.gap hk hi).2.1 (h.gap hk hi).2.2 (h.jump hk hi hb hu hv)
  choose! U hU hU' using hh
  refine ⟨U,⟨h.sign,?_,?_,fun i hi => (hU' i (by omega)).1⟩,fun i hi => (hU' i (by omega)).2⟩
  · intro i hi
    have he := h.gap hk (show i ≤ k by omega)
    exact ⟨he.1.trans_lt (hU i (by omega)).1,(hU i (by omega)).2.trans_le he.2.2⟩
  · intro i hi
    exact (hU i (by omega)).2.trans (hU (i+1) (by omega)).1

/-- Alternating peaks of unbounded height clustered at one limiting time. -/
def Cluster (F : ℕ → ℝ → ℝ) (k : ℕ) (s : ℝ) :=
  ∀ u v, u < s → s < v → ∀ C : ℝ, 0 ≤ C →
    ∀ᶠ n in along, ∃ σ T, Peaks (F n) u v σ k T C

end Asymptotic

end CyclicDelay
