module

public import Delay.Riesz
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Sp

open Module End
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {A B K P Q : E →L[ℂ] E} {x y : E} {μ z : ℂ} {a b r : ℝ}


/-- Induction along a nilpotent chain. -/
theorem root_induct (hx : x ∈ maxGenEigenspace A.toLinearMap z)
    {p : E → Prop} (h0 : p 0) (step : ∀ y : E, p (A y - z • y) → p y) : p x := by
  obtain ⟨k,hk⟩ := (mem_maxGenEigenspace _ _ _).mp hx
  induction k generalizing x with
  | zero => simp at hk; rwa [hk]
  | succ k ih =>
    apply step
    rw [pow_succ,mul_apply_eq_comp] at hk
    apply ih _ hk
    exact (mem_maxGenEigenspace _ _ _).mpr ⟨k,hk⟩

theorem root_eigen (hx : x ∈ maxGenEigenspace A.toLinearMap z) (hne : x ≠ 0) :
    HasEigenvalue A.toLinearMap z := by
  by_contra he
  apply hne
  apply root_induct hx (p := fun y => y = 0) rfl
  intro y hy
  by_contra hne'
  exact he (eigen (sub_eq_zero.mp hy) hne')

theorem ann_root (h : IsIdempotentElem Q) (hc : Commute Q A)
    (he : ∀ y : E, A y = z • y → Q y = 0)
    (hx : x ∈ maxGenEigenspace A.toLinearMap z) : Q x = 0 := by
  apply root_induct hx (p := fun y => Q y = 0) (map_zero Q)
  intro y hy
  rw [map_sub,map_smul,comm hc] at hy
  exact (idem h _).symm.trans (he _ (sub_eq_zero.mp hy))

variable {p : E → Prop}

theorem Cut.high (h : Cut A r Q) (hz : r ≤ ‖z‖)
    (hx : x ∈ maxGenEigenspace A.toLinearMap z) : Q x = 0 :=
  ann_root h.idem h.commute (fun y hy => by rw [h.test z y hy,ite_eq_left hz]) hx

theorem Cut.low (h : Cut A r Q) (hz : ‖z‖ < r)
    (hx : x ∈ maxGenEigenspace A.toLinearMap z) : Q x = x := by
  have he : (1-Q) x = 0 := ann_root h.idem.one_sub
    ((Commute.one_left _).sub_left h.commute) (fun y hy => by
      change y-Q y = 0
      rw [h.test z y hy,ite_eq_right hz.not_ge,sub_self]) hx
  exact (sub_eq_zero.mp he).symm

theorem Cut.stable (h : Cut A r Q) (x : E) (hx : x ∈ Q.ker) : A x ∈ Q.ker := by
  change Q x = 0 at hx
  change Q (A x) = 0
  rw [comm h.commute,hx,map_zero]

theorem Cut.induct (h : Cut A r Q) (hx : Q x = 0)
    (base : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (root : ∀ z : ℂ, r ≤ ‖z‖ → HasEigenvalue A.toLinearMap z →
      ∀ x ∈ maxGenEigenspace A.toLinearMap z, p x) : p x := by
  have := h.finite
  let L : End ℂ Q.ker := A.toLinearMap.restrict h.stable
  have he : (⟨x,hx⟩ : Q.ker) ∈ ⨆ z, L.maxGenEigenspace z := by
    rw [iSup_maxGenEigenspace_eq_top L]
    exact Submodule.mem_top
  apply Submodule.iSup_induction _ (motive := fun y : Q.ker => p y.val)
    he _ base (fun x y => add x y)
  intro z y hy
  have hy' : y.val ∈ maxGenEigenspace A.toLinearMap z := by
    change y ∈ genEigenspace (A.toLinearMap.restrict h.stable) z ⊤ at hy
    rw [genEigenspace_restrict] at hy
    exact hy
  by_cases he' : y.val = 0
  · rwa [he']
  have hz : r ≤ ‖z‖ := le_of_not_gt fun hlt => he' ((h.low hlt hy').symm.trans y.property)
  exact root z hz (root_eigen hy' he') y hy'

theorem Cut.finite_values (h : Cut A r Q) :
    {z : ℂ | HasEigenvalue A.toLinearMap z ∧ r ≤ ‖z‖}.Finite := by
  have := h.finite
  let L : End ℂ Q.ker := A.toLinearMap.restrict h.stable
  apply L.finite_hasEigenvalue.subset
  rintro z ⟨hz,he⟩
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  have hq : Q x = 0 := h.high he (eigenspace_le_maxGenEigenspace hx.1)
  apply hasEigenvalue_of_hasEigenvector (x := (⟨x,hq⟩ : Q.ker))
  exact ⟨mem_eigenspace_iff.mpr (Subtype.ext hx.apply_eq_smul),
    fun ht => hx.2 (congrArg Subtype.val ht)⟩

theorem Cut.finite_root (h : Cut A r Q) (hz : r ≤ ‖z‖) :
    FiniteDimensional ℂ (maxGenEigenspace A.toLinearMap z) := by
  have := h.finite
  exact Submodule.finiteDimensional_of_le (S₂ := Q.ker) fun _ hx => h.high hz hx

theorem Cut.ker_eq {M N : ComplexOperator c} (h : Cut M r N) :
    N.ker = spectralPart M (fun t => r ≤ t) := by
  apply le_antisymm
  · intro x hx
    apply h.induct (x := x) hx (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    intro z hz he y hy
    exact Submodule.mem_iSup_of_mem ⟨z,⟨(norm_pos_iff.mp (h.pos.trans_le hz)),he⟩,hz⟩ hy
  · exact iSup_le fun z _ hx => h.high z.property.2 hx

end Sp


end CyclicDelay
