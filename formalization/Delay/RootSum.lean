module

public import Delay.PersistentIndex
public import Mathlib.LinearAlgebra.DFinsupp

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Sp
open Module End
variable {M : ComplexOperator c} {A : History c →L[ℝ] History c} {μ : ℂ} {ρ r : ℝ}
  {z : ComplexHistory c} {φ : History c} {k : VectorKind}

open scoped ComplexConjugate

def values (M : ComplexOperator c) (r : ℝ) :=
  {μ : ℂ | HasEigenvalue M.toLinearMap μ ∧ r ≤ ‖μ‖}

def circle (M : ComplexOperator c) (ρ : ℝ) :=
  {μ : ℂ | HasEigenvalue M.toLinearMap μ ∧ ‖μ‖ = ρ}

theorem finite_circle (hc : PowerCompact M) (hr : 0 < ρ) : (circle M ρ).Finite := by
  obtain ⟨_,h⟩ := cut_exists hc hr
  exact h.finite_values.subset fun _ hz => ⟨hz.1,hz.2.ge⟩

theorem sum_indep {S : Set ℂ} [Fintype S] {x : S → ComplexHistory c}
    (hx : ∀ μ, x μ ∈ rootSpace .generalized M μ.val)
    (he : ∑ μ, x μ = 0) (i : S) : x i = 0 := by
  have hi : iSupIndep (fun μ : S => rootSpace .generalized M μ.val) :=
    (independent_maxGenEigenspace M.toLinearMap).comp Subtype.val_injective
  apply (Submodule.disjoint_def.mp (hi i)) _ (hx i)
  have h : x i = -∑ j ∈ Finset.univ.erase i, x j :=
    eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase _ x (Finset.mem_univ i)).trans he)
  rw [h]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj =>
    Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hj).1 (hx j)))

theorem decomp {S : Set ℂ} [Fintype S]
    (hh : z ∈ ⨆ μ : S, rootSpace k M μ.val) :
    ∃ x : S → ComplexHistory c, (∀ μ, x μ ∈ rootSpace k M μ.val) ∧ ∑ μ, x μ = z := by
  let V (μ : S) := rootSpace k M μ.val
  have he : z ∈ ⨆ μ ∈ (Finset.univ : Finset S), V μ := by simpa [V] using hh
  obtain ⟨x,hx⟩ := (Submodule.mem_iSup_finset_iff_exists_sum V _).mp he
  exact ⟨fun μ => (x μ).val,fun μ => (x μ).property,hx⟩

theorem high_sum [Fintype (values M r)] (h : Slice A M r) (hh : proj M r φ = φ) :
    ∃ x : values M r → ComplexHistory c, (∀ μ, x μ ∈ rootSpace .generalized M μ.val) ∧
      ∑ μ, x μ = embed c φ := by
  apply decomp
  apply h.cut.induct (h.high_iff.mp hh) (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
  intro μ hr hμ z hz
  exact Submodule.mem_iSup_of_mem (⟨μ,hμ,hr⟩ : values M r) hz

theorem reflect_smul (μ : ℂ) (z : ComplexHistory c) :
    reflectC (μ • z) = conj μ • reflectC z := by
  apply complexHistory_ext <;> simp [realPart_smul,imagPart_smul,sub_eq_add_neg,add_comm]

theorem root_reflect (h : Complexifies A M) (hz : z ∈ rootSpace k M μ) :
    reflectC z ∈ rootSpace k M (conj μ) := by
  cases k with
  | ordinary =>
    have he : M z = μ • z := mem_eigenspace_iff.mp hz
    apply mem_eigenspace_iff.mpr
    change M (reflectC z) = _
    rw [← h.reflect,he,reflect_smul]
  | generalized =>
    apply root_induct hz (p := fun z => reflectC z ∈ rootSpace .generalized M (conj μ))
    · have he : reflectC (0 : ComplexHistory c) = 0 := by apply complexHistory_ext <;> simp
      rw [he]
      exact Submodule.zero_mem _
    intro y hy
    rw [reflect_sub,h.reflect,reflect_smul] at hy
    obtain ⟨n,hn⟩ := (mem_maxGenEigenspace _ _ _).mp hy
    exact (mem_maxGenEigenspace _ _ _).mpr ⟨n+1,by rw [pow_succ,mul_apply_eq_comp]; exact hn⟩

theorem embed_sum [Fintype (circle M ρ)] (h : Complexifies A M)
    (hh : φ ∈ modulusSpace k M ρ) :
    ∃ x : circle M ρ → ComplexHistory c, (∀ μ, x μ ∈ rootSpace k M μ.val) ∧
      ∑ μ, x μ = embed c φ := by
  apply decomp
  let W : Submodule ℂ (ComplexHistory c) := ⨆ μ : circle M ρ, rootSpace k M μ.val
  have hw (μ : ℂ) (he : ‖μ‖ = ρ) (z : ComplexHistory c) (hz : z ∈ rootSpace k M μ) :
      z ∈ W := by
    by_cases hn : z = 0
    · rw [hn]; exact Submodule.zero_mem _
    let i : circle M ρ := ⟨μ,root_eigen (root_le _ _ _ hz) hn,he⟩
    exact Submodule.mem_iSup_of_mem i hz
  have hr (μ : ℂ) (he : ‖μ‖ = ρ) (z : ComplexHistory c) (hz : z ∈ rootSpace k M μ) :
      embed c (realPart z) ∈ W := by
    have hp := W.add_mem (hw _ he _ hz) (hw _ ((Complex.norm_conj _).trans he) _ (root_reflect h hz))
    have ht : z+reflectC z = (2:ℂ) • embed c (realPart z) := by
      apply complexHistory_ext <;> simp [realPart_smul,imagPart_smul,two_smul ℝ]
    rw [ht] at hp
    exact (W.smul_mem_iff (two_ne_zero (α := ℂ))).mp hp
  apply Submodule.span_induction (p := fun x _ => embed c x ∈ W) _ _ _ _ hh
  · rintro _ ⟨μ,he,_,z,hz,rfl|rfl⟩
    · exact hr μ he _ hz
    · have hi := hr μ he _ ((rootSpace k M μ).smul_mem (-Complex.I) hz)
      rw [realPart_smul] at hi
      simpa using hi
  · rw [map_zero]; exact W.zero_mem
  · intro x y _ _ hx hy
    rw [map_add]; exact W.add_mem hx hy
  · intro a x _ hx
    rw [map_smul]; exact W.smul_of_tower_mem a hx

theorem depth (h : FiniteDimensional ℂ (maxGenEigenspace M.toLinearMap μ))
    (hz : z ∈ maxGenEigenspace M.toLinearMap μ) :
    ((M.toLinearMap - μ • 1)^finrank ℂ (maxGenEigenspace M.toLinearMap μ)) z = 0 := by
  let V := maxGenEigenspace M.toLinearMap μ
  have hv : ∀ x ∈ V, M.toLinearMap x ∈ V :=
    fun _ hx => genEigenspace_mem_invtSubmodule M.toLinearMap μ ⊤ hx
  let L := M.toLinearMap.restrict hv
  have he : (⟨z,hz⟩ : V) ∈ maxGenEigenspace L μ := by
    rw [maxGenEigenspace,genEigenspace_restrict]
    exact hz
  rw [maxGenEigenspace_eq_genEigenspace_finrank,genEigenspace_restrict] at he
  exact mem_genEigenspace_nat.mp (show z ∈ genEigenspace M.toLinearMap μ (finrank ℂ V) from he)

end Sp


end CyclicDelay
