module

public import Delay.SpectralBound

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


theorem Cut.eigen_size (h : Cut A r Q) (hx : Q x = 0) (hne : x ≠ 0)
    (he : A x = z • x) : r ≤ ‖z‖ := by
  by_contra he'
  rw [h.test z x he,ite_eq_right he'] at hx
  exact hne hx

theorem Cut.inverse (h : Cut A r Q) : ∃ L : Q.ker ≃L[ℂ] Q.ker,
    ∀ x : Q.ker, (L x).val = A x := by
  let f : End ℂ Q.ker := A.toLinearMap.restrict h.stable
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    by_contra he
    have hs := h.eigen_size (x := x.val) x.property he (z := 0)
      (by rw [zero_smul]; exact congrArg Subtype.val hx)
    rw [norm_zero] at hs
    exact h.pos.not_ge hs
  have := h.finite
  exact ⟨(LinearEquiv.ofInjectiveEndo f hi).toContinuousLinearEquiv,fun _ => rfl⟩

theorem Cut.backward (h : Cut A r Q) (hx : Q x = 0) (n : ℕ) :
    ∃ y, Q y = 0 ∧ (A^n) y = x := by
  induction n with
  | zero => exact ⟨x,hx,by simp⟩
  | succ n ih =>
    obtain ⟨y,hy,he⟩ := ih
    obtain ⟨L,hL⟩ := h.inverse
    refine ⟨_,(L.symm ⟨y,hy⟩).property,?_⟩
    rw [pow_succ,mul_apply_eq_comp,← hL,L.apply_symm_apply]
    exact he

theorem Cut.fast (h : Cut A r Q) (hb : b ∈ Ioo 0 r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (x : E), Q x = 0 → b^n*‖x‖ ≤ C*‖(A^n) x‖ := by
  obtain ⟨L,hL⟩ := h.inverse
  let B := L.symm.toContinuousLinearMap
  have := h.finite
  have := FiniteDimensional.completeSpace ℂ Q.ker
  have hs (μ : ℂ) (hμ : μ ∈ spectrum ℂ B) : ‖μ‖ < b⁻¹ := by
    rw [ContinuousLinearMap.spectrum_eq,← hasEigenvalue_iff_mem_spectrum] at hμ
    obtain ⟨x,hx⟩ := hμ.exists_hasEigenvector
    have he : L.symm x = μ • x := hx.apply_eq_smul
    have hne : μ ≠ 0 := by
      intro e
      rw [e,zero_smul] at he
      exact hx.2 (L.symm.injective (he.trans (map_zero _).symm))
    have hxμ : A x = μ⁻¹ • x.val := by
      rw [← hL]
      have hx' : L x = μ⁻¹ • x := by
        apply L.symm.injective
        rw [L.symm_apply_apply,map_smul,he,inv_smul_smul₀ hne]
      rw [hx']
      rfl
    have hh := h.eigen_size x.property (fun e => hx.2 (Subtype.ext e)) hxμ
    rw [norm_inv] at hh
    simpa only [inv_inv] using (inv_lt_inv₀ (by positivity : 0 < ‖μ‖⁻¹) hb.1).mpr
      (hb.2.trans_le hh)
  obtain ⟨C,hC,hh⟩ := power_upper hs (inv_pos.mpr hb.1)
  refine ⟨C,hC,fun n x hx => ?_⟩
  let v : Q.ker := ⟨x,hx⟩
  let u (n : ℕ) : Q.ker := L^[n] v
  have hus (n : ℕ) : u (n+1) = L (u n) := Function.iterate_succ_apply' _ _ _
  have hu (n : ℕ) : (u n).val = (A^n) x := by
    induction n with
    | zero => simp [u,v]
    | succ n ih =>
      rw [hus]
      rw [hL,ih,pow_succ',mul_apply_eq_comp]
  have he (n : ℕ) : (B^n) (u n) = v := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [hus]
      rw [pow_succ,mul_apply_eq_comp]
      change (B^n) (L.symm (L (u n))) = v
      rw [L.symm_apply_apply,ih]
  have ha := ((B^n).le_opNorm (u n)).trans
    (mul_le_mul_of_nonneg_right (hh n) (norm_nonneg _))
  rw [he,inv_pow,mul_comm C,mul_assoc,le_inv_mul_iff₀ (pow_pos hb.1 n)] at ha
  rw [← hu]
  exact ha

end Sp


end CyclicDelay
