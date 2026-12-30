module

public import Delay.LeadingForm

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open Polynomial Asymptotics Bornology
variable {g f : ℂ → ℂ} {a b : ℂ} {p q : Polynomial ℂ} {d : ℝ}

open Asymptotic Module

theorem translated_eval {ι : Type} [Fintype ι] (B : Basis ι ℂ (translates f)) (h : ExpForm f a)
    {u : ℕ → (ι → ℂ)} {v : ι → ℂ} (hu : Tendsto u along (𝓝 v))
    {w : ℕ → ℂ} {z : ℂ} (hw : Tendsto w along (𝓝 z)) :
    Tendsto (fun n => (B.equivFun.symm (u n)).val (w n)) along
      (𝓝 ((B.equivFun.symm v).val z)) := by
  simp only [Basis.equivFun_symm_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply tendsto_finsetSum
  intro i _
  exact ((tendsto_pi_nhds.mp hu) i).mul
    ((h.translated (B i).property).continuous.continuousAt.tendsto.comp hw)

theorem ExpForm.normalize (h : ExpForm f a) (ha : a ≠ 0) (z : ℕ → ℂ) :
    ∃ (d : ℕ → ℂ) (b : ℂ) (g : ℂ → ℂ), Tendsto d along (𝓝 b) ∧
      Differentiable ℂ g ∧ g ≠ 0 ∧
      ∀ (w : ℕ → ℂ) (u : ℂ), Tendsto w along (𝓝 u) →
        Tendsto (fun n => d n * f (z n + w n)) along (𝓝 (g u)) := by
  obtain ⟨k,c,hc,hk⟩ := h.principal ha
  let M := translates f
  have hf : Module.Finite ℂ M := Module.Finite.iff_fg.mpr h.finite
  let B := finBasis ℂ M
  let S (n : ℕ) : M := ⟨_,shifted f (z n)⟩
  let v (n : ℕ) := B.equivFun (S n)
  have hv (n : ℕ) : v n ≠ 0 := by
    intro he
    have hs : S n = 0 := B.equivFun.injective (he.trans (map_zero _).symm)
    exact hc ((leadingFunctional_val hk (z n)).symm.trans ((congrArg (leadingFunctional hk)
      hs).trans (map_zero _)))
  let d (n : ℕ) := (‖v n‖:ℂ)⁻¹
  let U (n : ℕ) := d n • v n
  have hn (n) : ‖U n‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) (hv n)
  obtain ⟨u,hu⟩ := bounded_limit (u := U) (C := 1) (Eventually.of_forall fun n => (hn n).le)
  have hn' : ‖u‖ = 1 := tendsto_nhds_unique_of_eventuallyEq hu.norm tendsto_const_nhds
    (Eventually.of_forall hn)
  let g := B.equivFun.symm u
  have hg : g.val ≠ 0 := by
    intro he
    have he' : g = 0 := Subtype.ext he
    have he'' : u = 0 := B.equivFun.symm.injective (he'.trans (map_zero _).symm)
    simp [he''] at hn'
  have hval (n : ℕ) : B.equivFun.symm (U n) = d n • S n := by
    rw [show U n = d n • B.equivFun (S n) from rfl,map_smul,LinearEquiv.symm_apply_apply]
  let L := (leadingFunctional hk).comp B.equivFun.symm.toLinearMap
  have hl := (L.continuous_of_finiteDimensional.continuousAt.tendsto.comp hu).div_const c
  refine ⟨d,L u / c,g.val,hl.congr ?_,h.translated g.property,hg,fun w u hw => ?_⟩
  · intro n
    change leadingFunctional hk (B.equivFun.symm (U n)) / c = _
    rw [hval,map_smul,show leadingFunctional hk (S n) = c from leadingFunctional_val _ _,
      smul_eq_mul,mul_div_cancel_right₀ _ hc]
  apply (translated_eval B h hu hw).congr
  intro n
  rw [hval];rfl

end Auto

end CyclicDelay
