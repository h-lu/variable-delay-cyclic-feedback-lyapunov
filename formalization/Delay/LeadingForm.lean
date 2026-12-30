module

public import Delay.ExpForm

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

def Leading (n : ℕ) (g : ℂ → ℂ) (a : ℂ) :=
  Tendsto (fun t : ℝ => g (-(t:ℂ)) / (-(t:ℂ))^n) atTop (𝓝 a)

theorem Leading.unique {n : ℕ} (h : Leading n f a) (k : Leading n f b) : a = b :=
  tendsto_nhds_unique h k

theorem leading_zero (n : ℕ) : Leading n 0 0 := by simp [Leading]

theorem Leading.add {n : ℕ} (h : Leading n f a) (k : Leading n g b) :
    Leading n (f+g) (a+b) := by
  simpa only [Leading,Pi.add_apply,add_div] using Tendsto.add h k

theorem Leading.smul {n : ℕ} (h : Leading n f a) (b : ℂ) :
    Leading n (b • f) (b*a) := by
  simpa only [Leading,Pi.smul_apply,smul_eq_mul,mul_div_assoc] using Tendsto.const_mul b h

theorem ExpForm.principal (h : ExpForm f a) (ha : a ≠ 0) :
    ∃ n : ℕ, ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, Leading n (fun w => f (z+w)) c := by
  obtain ⟨p,hp,he⟩ := h.asymp
  have hn : p ≠ 0 := fun h => ha (hp.symm.trans (h ▸ eval_zero))
  refine ⟨p.natDegree,p.leadingCoeff,leadingCoeff_ne_zero.mpr hn,fun z => ?_⟩
  have ht := (he.zero z).mul
    ((tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp norm_real_top)).neg.pow
      p.natDegree)
  rw [zero_mul] at ht
  have hh := ht.add (translated_polynomial p z)
  rw [zero_add] at hh
  apply hh.congr
  intro t
  simp only [Function.comp_apply,sub_eq_add_neg,div_eq_mul_inv,← inv_pow,inv_neg]
  ring

theorem ExpForm.translated (h : ExpForm f a) (hg : g ∈ translates f) : Differentiable ℂ g := by
  apply Submodule.span_induction (p := fun x _ => Differentiable ℂ x) _ _ _ _ hg
  · rintro _ ⟨z,rfl⟩
    exact h.entire.comp (differentiable_const _ |>.add differentiable_id)
  · exact differentiable_const _
  · exact fun _ _ _ _ hp hq => hp.add hq
  exact fun c _ _ hp => hp.const_smul c

theorem leading_domain {n : ℕ} (h : ∀ z, Leading n (fun w => f (z+w)) a)
    (hg : g ∈ translates f) : ∃ b, Leading n g b := by
  apply Submodule.span_induction (p := fun x _ => ∃ b, Leading n x b) _ _ _ _ hg
  · rintro _ ⟨z,rfl⟩; exact ⟨_,h z⟩
  · exact ⟨_,leading_zero n⟩
  · rintro _ _ _ _ ⟨u,hu⟩ ⟨v,hv⟩;exact ⟨_,hu.add hv⟩
  rintro c _ _ ⟨_,hu⟩;exact ⟨_,hu.smul c⟩

def leadingFunctional {n : ℕ} (h : ∀ z, Leading n (fun w => f (z+w)) a) :
    translates f →ₗ[ℂ] ℂ where
  toFun x := (leading_domain h x.property).choose
  map_add' x y := (leading_domain h (x+y).property).choose_spec.unique
    ((leading_domain h x.property).choose_spec.add (leading_domain h y.property).choose_spec)
  map_smul' c x := (leading_domain h (c • x).property).choose_spec.unique
    ((leading_domain h x.property).choose_spec.smul c)

theorem leadingFunctional_val {n : ℕ} (h : ∀ z, Leading n (fun w => f (z+w)) a) (z : ℂ) :
    leadingFunctional h ⟨_,shifted f z⟩ = a :=
  (leading_domain h (shifted f z)).choose_spec.unique (h z)

end Auto

end CyclicDelay
