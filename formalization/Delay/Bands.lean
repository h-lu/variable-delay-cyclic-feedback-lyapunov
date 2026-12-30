module

public import Delay.RealCut

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Module End

variable {M N : ComplexOperator c} {r a b ρ : ℝ} {A B L : History c →L[ℝ] History c}
  {φ : History c} {z x : ComplexHistory c} {μ : ℂ} {k : VectorKind}

theorem root_le (k : VectorKind) (M : ComplexOperator c) (μ : ℂ) :
    rootSpace k M μ ≤ maxGenEigenspace M.toLinearMap μ := by
  cases k
  · exact eigenspace_le_maxGenEigenspace
  · exact le_rfl

theorem root_map {D : ComplexOperator c} (h : ∀ z, D (M z) = N (D z))
    (hz : z ∈ rootSpace k M μ) : D z ∈ rootSpace k N μ := by
  cases k with
  | ordinary =>
    have he : M z = μ • z := mem_eigenspace_iff.mp hz
    apply mem_eigenspace_iff.mpr
    change N (D z) = _
    rw [← h,he,map_smul]
  | generalized =>
    apply Sp.root_induct hz (p := fun z => D z ∈ rootSpace .generalized N μ)
    · rw [map_zero]
      exact Submodule.zero_mem _
    intro y hy
    rw [map_sub,h,map_smul] at hy
    obtain ⟨n,hn⟩ := (mem_maxGenEigenspace _ _ _).mp hy
    apply (mem_maxGenEigenspace _ _ _).mpr
    use n+1
    rw [pow_succ,mul_apply_eq_comp]
    exact hn

theorem modulus_real (h : ‖μ‖ = ρ) (hz : z ∈ rootSpace k M μ) :
    realPart z ∈ modulusSpace k M ρ := by
  by_cases he : z = 0
  · rw [he,realPart_zero]
    exact Submodule.zero_mem _
  exact Submodule.subset_span ⟨μ,h,Sp.root_eigen (root_le _ _ _ hz) he,z,hz,Or.inl rfl⟩

theorem modulus_imag (h : ‖μ‖ = ρ) (hz : z ∈ rootSpace k M μ) :
    imagPart z ∈ modulusSpace k M ρ := by
  by_cases he : z = 0
  · rw [he,imagPart_zero]
    exact Submodule.zero_mem _
  exact Submodule.subset_span ⟨μ,h,Sp.root_eigen (root_le _ _ _ hz) he,z,hz,Or.inr rfl⟩

theorem Complexifies.intertwine {D : ComplexOperator c} (h : Complexifies L D)
    (hM : Complexifies A M) (hN : Complexifies B N) (he : ∀ x, L (A x) = B (L x))
    (z : ComplexHistory c) : D (M z) = N (D z) := by
  apply complexHistory_ext
  · rw [(h _).1,(hM _).1,(hN _).1,(h _).1,he]
  · rw [(h _).2,(hM _).2,(hN _).2,(h _).2,he]

theorem Complexifies.modulus {D : ComplexOperator c} (h : Complexifies L D)
    (hM : Complexifies A M) (hN : Complexifies B N) (he : ∀ x, L (A x) = B (L x))
    (hφ : φ ∈ modulusSpace k M ρ) : L φ ∈ modulusSpace k N ρ := by
  have hi := h.intertwine hM hN he
  apply Submodule.span_induction (p := fun x _ => L x ∈ modulusSpace k N ρ)
    _ _ _ _ hφ
  · rintro _ ⟨μ,hm,_,z,hz,rfl|rfl⟩
    · rw [← (h z).1]
      exact modulus_real hm (root_map hi hz)
    · rw [← (h z).2]
      exact modulus_imag hm (root_map hi hz)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  · intro t u _ hu
    rw [map_smul]
    exact Submodule.smul_mem _ t hu

namespace Sp

theorem Slice.modulus_high (h : Slice A M r) (hr : r ≤ ρ) (hx : φ ∈ modulusSpace k M ρ) :
    proj M r φ = φ := by
  apply Submodule.span_induction (p := fun x _ => proj M r x = x) _ (map_zero _) _ _ hx
  · rintro _ ⟨μ,rfl,_,z,hz,rfl|rfl⟩
    · rw [h.proj_real,h.cut.high hr (root_le _ _ _ hz),realPart_zero,sub_zero]
    · rw [h.proj_imag,h.cut.high hr (root_le _ _ _ hz),imagPart_zero,sub_zero]
  · intro x y _ _ hx hy
    rw [map_add,hx,hy]
  · intro t x _ hx
    rw [map_smul,hx]

theorem Slice.modulus_low (h : Slice A M r) (hr : ρ < r) (hx : φ ∈ modulusSpace k M ρ) :
    proj M r φ = 0 := by
  apply Submodule.span_induction (p := fun x _ => proj M r x = 0) _ (map_zero _) _ _ hx
  · rintro _ ⟨μ,rfl,_,z,hz,rfl|rfl⟩
    · rw [h.proj_real,h.cut.low hr (root_le _ _ _ hz),sub_self]
    · rw [h.proj_imag,h.cut.low hr (root_le _ _ _ hz),sub_self]
  · intro x y _ _ hx hy
    rw [map_add,hx,hy,add_zero]
  · intro t x _ hx
    rw [map_smul,hx,smul_zero]

theorem Slice.induct (h : Slice A M r) (hx : proj M r φ = φ) {p : History c → Prop}
    (base : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (step : ∀ ρ, r ≤ ρ → (∃ μ : ℂ, HasEigenvalue M.toLinearMap μ ∧ ‖μ‖ = ρ) →
      ∀ φ ∈ modulusSpace .generalized M ρ, p φ) : p φ := by
  rw [← realPart_embed φ]
  exact h.cut.induct (p := fun z => p (realPart z)) (h.high_iff.mp hx) base
    (fun x y => add (realPart x) (realPart y))
    (fun μ hm he _ hz => step ‖μ‖ hm ⟨μ,he,rfl⟩ _ (modulus_real rfl hz))

theorem Slice.nested (h : Slice A M r) (k : Slice A M a) (ha : a ≤ r)
    (hx : proj M r φ = φ) : proj M a φ = φ :=
  h.induct hx (p := fun y => proj M a y = y) (map_zero _)
    (fun x y hi hj => by rw [map_add,hi,hj])
    (fun _ he _ _ hy => k.modulus_high (ha.trans he) hy)

theorem Slice.band (h : Slice A M r) (k : Slice A M a)
    (hg : ∀ μ : ℂ, HasEigenvalue M.toLinearMap μ → r ≤ ‖μ‖ → ‖μ‖ < a → ‖μ‖ = r)
    (hx : proj M r φ = φ) : φ - proj M a φ ∈ modulusSpace .generalized M r := by
  apply h.induct hx (p := fun x => x-proj M a x ∈ modulusSpace .generalized M r)
  · simp
  · intro x y hx hy
    rw [map_add,add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  rintro _ hr ⟨μ,hm,rfl⟩ x hx
  rcases le_or_gt a ‖μ‖ with he|he
  · rw [k.modulus_high he hx,sub_self]
    exact Submodule.zero_mem _
  rw [k.modulus_low he hx,sub_zero,← hg _ hm hr he]
  exact hx

end Sp


end CyclicDelay
