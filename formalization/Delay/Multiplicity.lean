module

public import Delay.AllHistories

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Sp
open Module End
variable {M : ComplexOperator c} {r s : ℝ} {μ z : ℂ} {l : ℕ → ℂ} {p i : ℕ}


abbrev root (M : ComplexOperator c) (μ : ℂ) := rootSpace .generalized M μ
abbrev multiplicity (M : ComplexOperator c) (μ : ℂ) := finrank ℂ (root M μ)
abbrev band (M : ComplexOperator c) (r : ℝ) := spectralPart M (fun x => r ≤ x)
abbrev above (M : ComplexOperator c) (r : ℝ) := spectralPart M (fun x => r < x)
abbrev ringSpace (M : ComplexOperator c) (r : ℝ) := spectralPart M (fun x => r = x)

theorem root_finite (h : PowerCompact M) (hz : μ ≠ 0) : FiniteDimensional ℂ (root M μ) := by
  obtain ⟨_,hc⟩ := cut_exists h (norm_pos_iff.mpr hz)
  exact hc.finite_root le_rfl

theorem mult_pos (h : PowerCompact M) (hz : Multiplier M μ) : 0 < multiplicity M μ := by
  have := root_finite h hz.1
  obtain ⟨x,hx⟩ := hz.2.exists_hasEigenvector
  have : Nontrivial (root M μ) := ⟨⟨⟨x,eigenspace_le_maxGenEigenspace hx.1⟩,0,
    fun he => hx.2 (congrArg Subtype.val he)⟩⟩
  have : Module.Free ℂ (root M μ) := Module.Free.of_divisionRing ℂ (root M μ)
  exact finrank_pos (R := ℂ) (M := root M μ)

theorem band_finite (h : PowerCompact M) (hr : 0 < r) : FiniteDimensional ℂ (band M r) := by
  obtain ⟨_,hc⟩ := cut_exists h hr
  rw [band,← hc.ker_eq]
  exact hc.finite

theorem part_le {a b : ℝ → Prop} (hh : ∀ x, a x → b x) :
    spectralPart M a ≤ spectralPart M b :=
  iSup_le fun i => le_iSup (fun z : {z : ℂ // Multiplier M z ∧ b ‖z‖} => root M z.val)
    ⟨i.val,i.property.1,hh _ i.property.2⟩

theorem above_finite (h : PowerCompact M) (hr : 0 < r) : FiniteDimensional ℂ (above M r) := by
  have := band_finite h hr
  exact Submodule.finiteDimensional_of_le (S₂ := band M r) (part_le fun _ hx => le_of_lt hx)

theorem ring_finite (h : PowerCompact M) (hr : 0 < r) : FiniteDimensional ℂ (ringSpace M r) := by
  have := band_finite h hr
  exact Submodule.finiteDimensional_of_le (S₂ := band M r) (part_le fun _ hx => le_of_eq hx)

theorem part_dimension (h : PowerCompact M) (a : ℝ → Prop)
    [Fintype {z : ℂ // Multiplier M z ∧ a ‖z‖}] :
    finrank ℂ (spectralPart M a) =
      ∑ z : {z : ℂ // Multiplier M z ∧ a ‖z‖}, multiplicity M z.val := by
  let S := {z : ℂ | Multiplier M z ∧ a ‖z‖}
  let V (i : S) := root M i.val
  let H := spectralPart M a
  have : ∀ i : S, FiniteDimensional ℂ (V i) := fun i => root_finite h i.property.1.1
  have : ∀ i : S, Module.Free ℂ (V i) := fun i => Module.Free.of_divisionRing ℂ (V i)
  let L : (∀ i, V i) →ₗ[ℂ] H :=
    { toFun := fun x => ⟨∑ i, (x i).val,Submodule.sum_mem _ fun i _ =>
        Submodule.mem_iSup_of_mem i (x i).property⟩
      map_add' := fun _ _ => Subtype.ext (Finset.sum_add_distrib)
      map_smul' := fun a x => Subtype.ext (Finset.smul_sum (s := Finset.univ)
        (f := fun i => (x i).val) (r := a)).symm }
  have hi : Function.Injective L := by
    intro x y hx
    have he : ∑ i, ((x i).val - (y i).val) = 0 := by
      rw [Finset.sum_sub_distrib,sub_eq_zero]
      exact congrArg Subtype.val hx
    funext i
    exact Subtype.ext (sub_eq_zero.mp (sum_indep (M := M) (S := S)
      (x := fun i => (x i).val - (y i).val)
      (fun i => (V i).sub_mem (x i).property (y i).property) he i))
  have hs : Function.Surjective L := by
    intro y
    obtain ⟨x,hx,he⟩ := decomp (k := .generalized) (M := M) (S := S) (z := y.val) y.property
    exact ⟨fun i => ⟨_,hx i⟩,Subtype.ext he⟩
  exact (LinearEquiv.ofBijective L ⟨hi,hs⟩).finrank_eq.symm.trans (finrank_pi_fintype ℂ)

end Sp

end CyclicDelay
