module

public import Delay.TubeInterior

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Sp

/-- Greedy decreasing enumeration, including separate slots of equal weight. -/
theorem decreasing_enum {X : Type} [Infinite X] (w : X → ℝ)
    (h : ∀ x, {y | w x ≤ w y}.Finite) :
    ∃ e : ℕ ≃ X, Antitone (fun i => w (e i)) := by
  have step (S : Finset X) : ∃ z, z ∉ S ∧ ∀ y ∉ S, w y ≤ w z := by
    obtain ⟨x,_,hx⟩ := (infinite_univ (α := X)).exists_notMem_finite S.finite_toSet
    obtain ⟨z,⟨hz,hz'⟩,hm⟩ := ((h x).sep (fun a => a ∉ S)).exists_maximalFor w _
      ⟨x,show w x ≤ w x from le_rfl,hx⟩
    exact ⟨z,hz',fun y hy => le_of_not_gt fun ht =>
      ht.not_ge (hm ⟨le_trans (show w x ≤ w z from hz) ht.le,hy⟩ ht.le)⟩
  choose pick hp hm using step
  let u : ℕ → Finset X := Nat.rec ∅ (fun _ S => insert (pick S) S)
  let f (n : ℕ) := pick (u n)
  have he (n : ℕ) : u (n+1) = insert (f n) (u n) := rfl
  have hu : Monotone u := monotone_nat_of_le_succ fun n => by
    rw [he]
    exact Finset.subset_insert _ _
  have hi : Function.Injective f := by
    suffices hj : ∀ n m, n < m → f n ≠ f m by
      intro n m h
      rcases lt_trichotomy n m with hl|hl|hl
      · exact False.elim (hj _ _ hl h)
      · exact hl
      exact False.elim (hj _ _ hl h.symm)
    intro n m hn he'
    apply hp (u m)
    change f m ∈ u m
    rw [← he']
    apply hu (Nat.succ_le_of_lt hn)
    rw [he]
    exact Finset.mem_insert_self _ _
  have hs : Function.Surjective f := by
    intro x
    by_contra hx
    have hn : ∀ n, x ∉ u n := by
      intro n
      induction n with
      | zero => exact Finset.notMem_empty _
      | succ n ih =>
        rw [he,Finset.mem_insert]
        exact fun h => h.elim (fun h => hx ⟨_,h.symm⟩) ih
    apply (infinite_range_of_injective hi)
    exact (h x).subset (by rintro _ ⟨n,rfl⟩; exact hm _ x (hn n))
  refine ⟨Equiv.ofBijective f ⟨hi,hs⟩,fun i j hij => ?_⟩
  exact hm (u i) (f j) (fun hr => hp (u j) (hu hij hr))

variable {M : ComplexOperator c} {r : ℝ}

def mods (M : ComplexOperator c) := norm '' {z | Multiplier M z}

theorem finite_above (h : PowerCompact M) (hr : 0 < r) :
    {z | Multiplier M z ∧ r ≤ ‖z‖}.Finite := by
  obtain ⟨_,hc⟩ := cut_exists h hr
  exact hc.finite_values.subset fun z hz => ⟨hz.1.2,hz.2⟩

theorem mods_pos (hr : r ∈ mods M) : 0 < r := by
  obtain ⟨z,hz,rfl⟩ := hr
  exact norm_pos_iff.mpr hz.1

theorem infinite_mods (h : PowerCompact M) (hi : {z | Multiplier M z}.Infinite) :
    (mods M).Infinite := by
  intro hf
  apply hi
  apply Set.Finite.of_finite_fibers norm hf
  intro r hr
  apply (finite_above h (mods_pos hr)).subset
  exact fun z hz => ⟨hz.1,(show ‖z‖ = r from hz.2).ge⟩

structure Radii (M : ComplexOperator c) (R : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < R i
  lt : StrictAnti R
  onto : ∀ μ, Multiplier M μ → ∃ i, R i = ‖μ‖

theorem radii (h : PowerCompact M) (hi : {z | Multiplier M z}.Infinite) :
    ∃ R, Radii M R := by
  have := (infinite_mods h hi).to_subtype
  have hf (x : mods M) : {y : mods M | x.val ≤ y.val}.Finite := by
    apply (((finite_above h (mods_pos x.property)).image norm).preimage
      (Subtype.val_injective.injOn (f := @Subtype.val ℝ (· ∈ mods M)))).subset
    intro y hy
    obtain ⟨z,hz,he⟩ := y.property
    exact ⟨z,⟨hz,he.symm ▸ (show x.val ≤ y.val from hy)⟩,he⟩
  obtain ⟨e,hm⟩ := decreasing_enum (@Subtype.val ℝ (· ∈ mods M)) hf
  refine ⟨fun i => (e i).val,fun i => mods_pos (e i).property,fun i j hij =>
    (hm hij.le).lt_of_ne (fun he => hij.ne' (e.injective (Subtype.ext he))),?_⟩
  intro μ hμ
  obtain ⟨i,hi⟩ := e.surjective ⟨‖μ‖,mem_image_of_mem norm hμ⟩
  exact ⟨i,congrArg Subtype.val hi⟩

end Sp

end CyclicDelay
