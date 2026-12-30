module

public import Delay.Along
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open Asymptotic

variable {X Y P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem derivative_left {u : ℝ → X × Y} {v : X × Y} (h : HasDerivAt u v 0) :
    HasDerivAt (fun t => (u t).1) v.1 0 :=
  (ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.comp_hasDerivAt _ h

theorem derivative_right {u : ℝ → X × Y} {v : X × Y} (h : HasDerivAt u v 0) :
    HasDerivAt (fun t => (u t).2) v.2 0 :=
  (ContinuousLinearMap.snd ℝ X Y).hasFDerivAt.comp_hasDerivAt _ h

theorem derivative_re {u : ℝ → ℂ} {v : ℂ} (h : HasDerivAt u v 0) :
    HasDerivAt (fun t => (u t).re) v.re 0 :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h

theorem derivative_im {u : ℝ → ℂ} {v : ℂ} (h : HasDerivAt u v 0) :
    HasDerivAt (fun t => (u t).im) v.im 0 :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ h

/-- Check injectivity of the partial derivative by testing differentiable paths. -/
def Regular (f : X × P → Y) (x : X) (p : P) : Prop :=
  ∀ (u : ℝ → X) (v : X), u 0 = x → HasDerivAt u v 0 →
    HasDerivAt (fun t => f (u t,p)) 0 0 → v = 0

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ P]

theorem Regular.continue {f : X × P → Y} {x : X} {p : P}
    (h : Regular f x p) (hd : Module.finrank ℝ X = Module.finrank ℝ Y)
    (hf : ContDiffAt ℝ 1 f (x,p)) (hz : f (x,p) = 0)
    {q : ℕ → P} (hq : Tendsto q along (𝓝 p)) :
    ∃ u : ℕ → X, Tendsto u along (𝓝 x) ∧ ∀ᶠ n in along, f (u n,q n) = 0 := by
  let F : X × P → Y × P := fun a => (f a,a.2)
  have hF : ContDiffAt ℝ 1 F (x,p) := hf.prodMk contDiffAt_snd
  let L := fderiv ℝ F (x,p)
  have hL : HasFDerivAt F L (x,p) := (hF.differentiableAt one_ne_zero).hasFDerivAt
  have hi : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨v,b⟩ hv
    change L (v,b) = 0 at hv
    let g := fun t : ℝ => (x,p) + t • (v,b)
    have hg : HasDerivAt g (v,b) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (v,b)).const_add (x,p)
    have hg₀ : g 0 = (x,p) := by simp [g]
    have hfg : HasDerivAt (fun t => F (g t)) 0 0 := by
      rw [← hv]
      exact (show HasFDerivAt F L (g 0) by rw [hg₀];exact hL).comp_hasDerivAt _ hg
    have hb : b = 0 := (derivative_right hg).unique (derivative_right hfg)
    subst b
    have hh := h (fun t => (g t).1) v (congrArg Prod.fst hg₀) (derivative_left hg)
    have hh' : v = 0 := hh (by simpa [F,g] using derivative_left hfg)
    rw [hh'];rfl
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_prod,Module.finrank_prod,hd])).mp hi
  let e := (LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  have hL' : HasStrictFDerivAt F (e : X × P →L[ℝ] Y × P) (x,p) :=
    hF.hasStrictFDerivAt hL one_ne_zero
  have : CompleteSpace (X × P) := FiniteDimensional.completeSpace ℝ _
  let U := hL'.localInverse F e (x,p)
  have ht : Tendsto (fun n => ((0:Y),q n)) along (𝓝 (F (x,p))) := by
    simp only [F,hz]
    exact tendsto_const_nhds.prodMk_nhds hq
  refine ⟨fun n => (U (0,q n)).1,(hL'.localInverse_tendsto.comp ht).fst_nhds,?_⟩
  filter_upwards [ht.eventually hL'.eventually_right_inverse] with n hn
  change (f (U (0,q n)), (U (0,q n)).2) = (0,q n) at hn
  exact (show f ((U (0,q n)).1,q n) = 0 by
    conv_lhs => arg 1; arg 2; rw [← (Prod.mk.inj hn).2]
    exact (Prod.mk.inj hn).1)

end Auto

end CyclicDelay
