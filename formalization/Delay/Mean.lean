module

public import Delay.FullFailure
public import Delay.MeanPositive

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto

theorem mean_negative (b : Bounds) (η : Arguments c) (J : Set (Link c))
    (hpos : ∃ j, 0 < lag η j 0) (h : ¬ MeanCondition η J) :
    ArbitrarilyFar b J η := by
  unfold MeanCondition at h
  obtain ⟨j,hj⟩ := not_forall.mp h
  obtain ⟨hJ,hj⟩ := not_imp.mp hj
  let a : Design c := ⟨b,η,J,j,hJ,total_pos hpos⟩
  change ¬(a.d ∈ Icc 0 (1/(c.m:ℝ)) ∨
      ((c.m = 2 ∨ (c.m = 3 ∧ c.δ = -1)) ∧ a.d = 1) ∨
      (c.m = 4 ∧ c.δ = -1 ∧ a.d = 1/2)) at hj
  have h₀ : 0 ≤ a.d := div_nonneg (lag_range η j.val 0).1 a.Dpos.le
  have h₁ : a.d ≤ 1 := (div_le_one a.Dpos).mpr <| Finset.single_le_sum
    (f := fun i => lag η i 0) (fun i _ => (lag_range _ _ _).1) (Finset.mem_univ j.val)
  have hm := c.hm
  have hn : ((c.m-2:ℕ):ℝ)+2 = c.m := by exact_mod_cast Nat.sub_add_cancel hm
  have hd : 1/(((c.m-2:ℕ):ℝ)+2) < a.d := by
    rw [hn]
    exact lt_of_not_ge (fun he => hj (.inl ⟨h₀,he⟩))
  apply Design.failure (a := a)
  change Abundant (c.m-2) a.d (c.δ*a.B)
  rcases h₁.eq_or_lt with he|ht
  · have hl : c.m ≠ 2 := fun h => hj (.inr (.inl ⟨.inl h,he⟩))
    rw [he]
    exact full_delay a.Bpos c.hδ (by omega) fun h =>
      hj (.inr (.inl ⟨.inr ⟨by omega,h.2⟩,he⟩))
  exact partial_delay hd ht a.Bpos c.hδ fun h => hj (.inr (.inr ⟨by omega,h.2⟩))

end Auto

/-- Theorem E. One threshold for all admissible constant coefficients and time
steps, with the full sequence of obstructions at every excluded delay pattern. -/
theorem mean (c : Cycle) (b : Bounds) (η : Arguments c) (J : Set (Link c))
    (hd : ∀ j, Static (lag η j)) (hpos : ∃ j, 0 < lag η j 0) :
    (MeanCondition η J → ∃ ε : ℝ, 0 < ε ∧ ∀ q, ConstantCase b J q →
      (∀ j ∈ J, q.back j 0 ≤ ε) → MeanSuccess η q) ∧
    (¬ MeanCondition η J → ∃ (q : ℕ → Coeff c) (a : ℕ → ℝ),
      Tendsto a atTop atBot ∧
      (∀ j ∈ J, (∀ n, 0 < (q n).back j 0) ∧ Tendsto (fun n => (q n).back j 0) atTop (𝓝 0)) ∧
      ∀ n, ConstantCase b J (q n) ∧ MeanFailure η (q n) (a n)) := by
  exact ⟨Auto.mean_positive b η J hd hpos,
    fun h => (Auto.mean_negative b η J hpos h).sequence hd⟩

end CyclicDelay
