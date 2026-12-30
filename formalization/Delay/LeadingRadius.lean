module

public import Delay.Lifted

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

variable {X Y : Space c} {A : History c →L[ℝ] History c} {x : History c} {v : ComplexHistory c}


theorem lifted_injective (h : Complexifies A M) (ha : ∀ x ∈ X, x ≠ 0 → A x ≠ 0)
    (hv : v ∈ lifted X) (hn : v ≠ 0) : M v ≠ 0 := by
  intro he
  have ht := h v
  rw [he,realPart_zero,imagPart_zero] at ht
  rcases real_nonzero hn with hy|hy
  · exact ha _ hv.1 hy ht.1.symm
  exact ha _ hv.2 hy ht.2.symm

theorem generalized_eigen {V : Type} [AddCommGroup V] [Module ℂ V]
    {B : Module.End ℂ V} {v : V} (hv : v ∈ B.maxGenEigenspace μ) (hn : v ≠ 0) :
    B.HasEigenvalue μ := by
  obtain ⟨n,he⟩ := (mem_maxGenEigenspace _ _ _).mp hv
  cases n with
  | zero => simp at he; exact (hn he).elim
  | succ n =>
    apply (hasGenEigenvalue_iff_hasEigenvalue (Nat.succ_pos n)).mp
    intro hz
    have hm := mem_genEigenspace_nat.mpr he
    rw [hz] at hm
    exact hn hm

theorem min_invariant {E : Type} [AddCommGroup E] [Module ℂ E]
    (A : Module.End ℂ E) (V : Submodule ℂ E) (W : ℝ → Submodule ℂ E)
    (hw : ∀ a : ℂ, ∀ z ∈ A.maxGenEigenspace a, z ≠ 0 → ∀ r : ℝ, 0 < r → r ≤ ‖a‖ → z ∈ W r)
    [FiniteDimensional ℂ V] (hpos : 0 < finrank ℂ V)
    (hh : ∀ z ∈ V, A z ∈ V) (hn : ∀ z ∈ V, z ≠ 0 → A z ≠ 0) :
    ∃ μ : ℂ, μ ≠ 0 ∧ (∃ z ∈ V, z ≠ 0 ∧ A z = μ • z) ∧ V ≤ W ‖μ‖ := by
  let B : Module.End ℂ V := A.restrict hh
  have hu := (finrank_pos_iff (R := ℂ) (M := V)).mp hpos
  obtain ⟨z,hz⟩ := exists_eigenvalue (K := ℂ) (V := V) B
  have hf : {u | B.HasEigenvalue u}.Finite := finite_hasEigenvalue (R := ℂ) (M := V) B
  obtain ⟨μ,hμ,hm⟩ := hf.isCompact.exists_isMinOn ⟨z,hz⟩ continuous_norm.continuousOn
  obtain ⟨v,hv⟩ := (show HasEigenvalue B μ from hμ).exists_hasEigenvector
  have he : A v.val = μ • v.val := congrArg Subtype.val hv.apply_eq_smul
  have hne : v.val ≠ 0 := fun h' => hv.2 (Subtype.ext h')
  refine ⟨μ,fun h' => hn _ v.property hne (by rw [he,h',zero_smul]),
    ⟨v.val,v.property,hne,he⟩,?_⟩
  intro x hx'
  have hmem : (⟨x,hx'⟩ : V) ∈ ⨆ z, B.maxGenEigenspace z := by
    rw [iSup_maxGenEigenspace_eq_top]; exact Submodule.mem_top
  apply Submodule.iSup_induction _ (motive := fun y : V => y.val ∈ W ‖μ‖)
    hmem _ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
  intro a y hy
  by_cases hy0 : y.val = 0
  · rw [hy0]; exact Submodule.zero_mem _
  have heig : HasEigenvalue B a := generalized_eigen (V := V) (B := B) (v := y) hy
    (fun he' => hy0 (congrArg Subtype.val he'))
  change y ∈ genEigenspace (A.restrict hh) a ⊤ at hy
  rw [genEigenspace_restrict] at hy
  have hnz : μ ≠ 0 := fun h' => hn _ v.property hne (by rw [he,h',zero_smul])
  exact hw a y.val hy hy0 _ (norm_pos_iff.mpr hnz) (hm heig)

theorem min_eigen (h : Complexifies A M) (hx : Dim X (p+1))
    (ha : MapsTo A X X) (hn : ∀ x ∈ X, x ≠ 0 → A x ≠ 0) :
    ∃ μ : ℂ, μ ≠ 0 ∧ (∃ z ∈ lifted X, z ≠ 0 ∧ M z = μ • z) ∧ lifted X ≤ band M ‖μ‖ := by
  have := lifted_finite hx.1
  refine min_invariant M.toLinearMap (lifted X) (band M) ?_ ?_ (lifted_stable h ha)
    (fun _ hz => lifted_injective h hn hz)
  · intro a z hz hn' r hr hl
    exact in_part (M := M) (a := fun x => r ≤ x) (μ := a)
      ⟨norm_pos_iff.mp (hr.trans_le hl),root_eigen hz hn'⟩ hl hz
  rw [lifted_rank hx.1,hx.2]
  omega

theorem component_bound (h : Complexifies A M) (hz : v ∈ lifted X) (hn : v ≠ 0)
    (he : M v = μ • v) :
    ∃ x ∈ X, x ≠ 0 ∧ ∀ n : ℕ, ‖(A^n) x‖ ≤ ‖μ‖^n*‖v‖ := by
  have hh (n : ℕ) : ‖(M^n) v‖ = ‖μ‖^n*‖v‖ := by rw [pow_apply he,norm_smul,norm_pow]
  rcases real_nonzero hn with hy|hy
  · exact ⟨_,hz.1,hy,fun n => by rw [← (h.pow n v).1,← hh n]; exact norm_realPart _⟩
  exact ⟨_,hz.2,hy,fun n => by rw [← (h.pow n v).2,← hh n]; exact norm_imagPart _⟩

end Sp

end CyclicDelay
