module

public import Delay.ActiveGrowth

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


/-! One common free ultrafilter on the counterexample sequences.
Only ordinary topological compactness is used to pass to limits. -/
namespace Asymptotic

def tail : Ultrafilter ℕ := Ultrafilter.of atTop
abbrev along : Filter ℕ := tail

theorem along_le : along ≤ atTop := Ultrafilter.of_le _

theorem along_iff {P : ℕ → Prop} :
    (∃ᶠ n in along, P n) ↔ ∀ᶠ n in along, P n :=
  Ultrafilter.frequently_iff_eventually

theorem along_not {P : ℕ → Prop} :
    (¬ ∀ᶠ n in along, P n) ↔ ∀ᶠ n in along, ¬P n := by
  rw [← along_iff,not_frequently]

theorem along_or {P Q : ℕ → Prop} :
    (∀ᶠ n in along, P n ∨ Q n) ↔ (∀ᶠ n in along, P n) ∨ ∀ᶠ n in along, Q n :=
  Ultrafilter.eventually_or

theorem along_exists {ι : Type} [Finite ι] {P : ι → ℕ → Prop} :
    (∀ᶠ n in along, ∃ i, P i n) ↔ ∃ i, ∀ᶠ n in along, P i n := by
  simp only [← along_iff,frequently_exists]

theorem along_choice {ι : Type} [Nonempty ι] {P : ℕ → ι → Prop}
    (h : ∀ᶠ n in along, ∃ i, P n i) : ∃ i : ℕ → ι, ∀ᶠ n in along, P n (i n) := by
  choose! i hi using (fun n (h : ∃ i, P n i) => h)
  exact ⟨i,h.mono hi⟩

theorem along_all {ι : Type} [Nonempty ι] {P : ℕ → ι → Prop}
    (h : ∀ i : ℕ → ι, ∀ᶠ n in along, P n (i n)) :
    ∀ᶠ n in along, ∀ i, P n i := by
  by_contra hh
  have he : ∀ᶠ n in along, ∃ i, ¬ P n i :=
    (along_not.mp hh).mono fun _ hn => not_forall.mp hn
  obtain ⟨i,hi⟩ := along_choice he
  exact (along_not.mpr hi) (h i)

theorem along_large (x : ℝ) : ∀ᶠ n : ℕ in along, x < (n:ℝ) :=
  (tendsto_natCast_atTop_atTop.mono_left along_le).eventually (eventually_gt_atTop x)

def small (n : ℕ) := 1/((n:ℝ)+1)

theorem small_pos (n : ℕ) : 0 < small n := by unfold small; positivity
theorem small_le (n : ℕ) : small n ≤ 1 := one_div_le_one_div_of_le one_pos
  (by simp : (1:ℝ) ≤ n+1) |>.trans_eq (one_div_one)

theorem small_zero : Tendsto small along (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left along_le

variable {E F G : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]

theorem compact_limit {S : Set E} (hs : IsCompact S)
    {u : ℕ → E} (hu : ∀ᶠ n in along, u n ∈ S) :
    ∃ x ∈ S, Tendsto u along (𝓝 x) := by
  obtain ⟨x,hx,ht⟩ := hs.ultrafilter_le_nhds' (tail.map u) hu
  exact ⟨x,hx,ht⟩

theorem finite_limit [CompactSpace E] (u : ℕ → E) : ∃ x, Tendsto u along (𝓝 x) := by
  obtain ⟨x,_,h⟩ := compact_limit (u := u) isCompact_univ (Eventually.of_forall fun _ => mem_univ _)
  exact ⟨x,h⟩

theorem bounded_limit {X : Type} [NormedAddCommGroup X] [ProperSpace X]
    {C : ℝ} {u : ℕ → X} (h : ∀ᶠ n in along, ‖u n‖ ≤ C) :
    ∃ x, Tendsto u along (𝓝 x) := by
  obtain ⟨x,_,hx⟩ := compact_limit (u := u) (isCompact_closedBall (0:X) C)
    (by simpa [Metric.mem_closedBall] using h)
  exact ⟨x,hx⟩

/-- Convergence at all moving arguments. -/
def Vary (f : ℕ → E → F) (g : E → F) :=
  ∀ ⦃x : E⦄ ⦃u : ℕ → E⦄, Tendsto u along (𝓝 x) → Tendsto (fun n => f n (u n)) along (𝓝 (g x))

theorem Vary.at_point {f : ℕ → E → F} {g : E → F} (h : Vary f g) (t : E) :
    Tendsto (fun n => f n t) along (𝓝 (g t)) := h tendsto_const_nhds

theorem Vary.comp {f : ℕ → E → F} {g : E → F} {r : ℕ → F → G} {s : F → G}
    (hr : Vary r s) (hf : Vary f g) : Vary (fun n => r n ∘ f n) (s ∘ g) :=
  fun _ _ hu => hr (hf hu)

theorem compact_all {S : Set E} [Nonempty E] [T2Space E] (hs : IsCompact S)
    {P : ℕ → E → Prop}
    (h : ∀ x ∈ S, ∀ u : ℕ → E, Tendsto u along (𝓝 x) → (∀ᶠ n in along, u n ∈ S) →
      ∀ᶠ n in along, P n (u n)) :
    ∀ᶠ n in along, ∀ x ∈ S, P n x := by
  apply along_all
  intro u
  by_cases hu : ∀ᶠ n in along, u n ∈ S
  · obtain ⟨x,hx,ht⟩ := compact_limit hs hu
    exact (h x hx u ht hu).mono fun _ hh _ => hh
  · exact (along_not.mp hu).mono fun _ hh he => (hh he).elim

end Asymptotic

end CyclicDelay
