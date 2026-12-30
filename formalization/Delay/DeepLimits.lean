module

public import Delay.HighUniform

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open scoped ComplexConjugate
open Module End
variable {q : Coeff c} {η : Arguments c} {b : Bounds} {J : Set (Link c)}
  {ε rate T : ℝ} {U : Operators c} {z w : ℂ}

variable {u v : Row c → ℂ} {i : Row c} {s t : ℝ}

open Asymptotic
variable {Q : ℕ → Coeff c} {Z W : ℕ → ℂ}

theorem escape_or_limit (Z : ℕ → ℂ) :
    Tendsto (fun n => ‖Z n‖) along atTop ∨ ∃ z : ℂ, Tendsto Z along (𝓝 z) := by
  by_cases h : ∃ C : ℝ, ∀ᶠ n in along, ‖Z n‖ ≤ C
  · obtain ⟨_,hc⟩ := h
    exact Or.inr (bounded_limit hc)
  push Not at h
  exact Or.inl (tendsto_atTop.mpr fun a => (h a).mono fun _ hn => hn.le)

theorem to_real (h : Tendsto Z along (𝓝 z)) :
    Tendsto (fun n => (Z n).re) along (𝓝 z.re) :=
  Complex.continuous_re.continuousAt.tendsto.comp h

theorem to_imag (h : Tendsto Z along (𝓝 z)) :
    Tendsto (fun n => (Z n).im) along (𝓝 z.im) :=
  Complex.continuous_im.continuousAt.tendsto.comp h

theorem to_conj (h : Tendsto Z along (𝓝 z)) :
    Tendsto (fun n => conj (Z n)) along (𝓝 (conj z)) :=
  Complex.continuous_conj.continuousAt.tendsto.comp h

theorem to_exp (h : Tendsto Z along (𝓝 z)) :
    Tendsto (fun n => Complex.exp (Z n)) along (𝓝 (Complex.exp z)) :=
  Complex.continuous_exp.continuousAt.tendsto.comp h

theorem ratio_zero (h : Tendsto (fun n => ‖Z n‖) along atTop)
    (h' : Tendsto W along (𝓝 w)) : Tendsto (fun n => W n / Z n) along (𝓝 0) := by
  have he := h'.mul (tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp h))
  simpa only [Function.comp_def,mul_zero,div_eq_mul_inv] using he

namespace VanishingGains
variable (h : VanishingGains b J Q)
include h

theorem gain (i : Row c) : Tendsto (fun n => linkGain (Q n) i) along (𝓝 0) := by
  obtain ⟨_,_,hg⟩ := h.positive (previous i)
  simpa only [mul_zero,linkGain] using hg.mul (h.backward i)

theorem size : ∃ B : ℝ, 0 < B ∧ Tendsto (fun n => sizeB (Q n)) along (𝓝 B) := by
  choose a ha hg using h.positive
  exact ⟨_,Finset.prod_pos (s := Finset.univ) (fun i _ => ha i),
    tendsto_finsetProd _ (fun i _ => hg i)⟩

theorem full : ∃ A : ℝ, A ≠ 0 ∧ Tendsto (fun n => fullGain (Q n)) along (𝓝 A) := by
  obtain ⟨B,hB,hg⟩ := h.size
  have hd : c.δ ≠ 0 := by rcases c.hδ with h|h <;> simp [h]
  exact ⟨_,mul_ne_zero hd hB.ne',hg.const_mul _⟩

theorem unlisted (hi : ∀ hn : i.val ≠ 0, (⟨i,hn⟩ : Link c) ∉ J) (n : ℕ) :
    linkGain (Q n) i = 0 := by
  by_cases he : i.val = 0
  · rw [show i = first c from Fin.ext he,gain_zero]
  simp only [linkGain,reverse,backCoeff,dite_eq_right he,(h.bounds n).off (hi he),mul_zero]

end VanishingGains

namespace Deep
variable (h : Deep η Q Z)
include h

theorem large : Tendsto (fun n => ‖Z n‖) along atTop := by
  apply tendsto_atTop.mpr
  intro C
  filter_upwards [h.far.eventually (eventually_le_atBot (-C))] with n hn
  exact (by linarith : C ≤ -(Z n).re).trans
    ((neg_le_abs _).trans (Complex.abs_re_le_norm _))

theorem nz : ∀ᶠ n in along, Z n ≠ 0 :=
  (h.large.eventually (eventually_gt_atTop 0)).mono fun _ hn => norm_pos_iff.mp hn

theorem exp_small {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n => Complex.exp (Z n*d)) along (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [exp_norm]
  exact Real.tendsto_exp_atBot.comp (h.far.atBot_mul_const hd)

theorem scalar (hv : VanishingGains b J Q) :
    ∀ᶠ n in along, finish (mainDiag (Q n) (Z n)) (minorDiag (Q n) η (Z n)) =
      closing (Q n) η (Z n) :=
  h.root.mono fun n hn => sub_eq_zero.mp ((scalar_root (hv.bounds n)).mp hn)

end Deep
end Auto

end CyclicDelay
