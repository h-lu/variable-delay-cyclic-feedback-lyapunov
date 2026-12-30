module

public import Delay.AdjustRatio

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open Asymptotic
open scoped ComplexConjugate
variable {l : ℕ} {K d C B τ p ε : ℝ} {z w : ℂ}

namespace Design
variable {a : Design c}

theorem realise_tuned {r : ℚ} (hK : K ∈ Ioo 0 (a.cap ε)) (hp : p ∈ Ioo 0 (a.cap ε))
    (ht : a.small_diag τ)
    (hw : 0 < w.im) (hn : w.re < 0) (hr : ((0:ℝ) < r ∨ (r = 0 ∧ a.d = 1)) ∧ (r:ℝ) < 1)
    (hz : a.det K τ p (tuned r w) = 0) (he : a.det K τ p w = 0) :
    Resonance (a.coefficients K τ p) a.η (tuned r w/a.D) (w/a.D) := by
  have hq := (a.realised hK hp ht).1
  have hw' := div_pos hw a.Dpos
  have h₁ : (tuned r w/a.D).im = (r:ℝ)*(w/a.D).im := by
    rw [Complex.div_ofReal_im,tuned_im,Complex.div_ofReal_im,mul_div_assoc]
  have h₂ : 0 < (w/a.D).im := by rw [Complex.div_ofReal_im];exact hw'
  have hr' : 0 ≤ (r:ℝ) := hr.1.elim LT.lt.le fun hh => by simp [hh.1]
  refine ⟨by rw [Complex.div_ofReal_re,tuned_re]; exact div_neg_of_neg_of_pos hn a.Dpos,
    by rw [Complex.div_ofReal_re,tuned_re,Complex.div_ofReal_re],
    by rw [h₁];exact mul_nonneg hr' h₂.le,?_,?_,⟨r,?_⟩,a.actual_root hq hz,a.actual_root hq he⟩
  · rw [h₁]; exact mul_lt_of_lt_one_left h₂ hr.2
  · intro h₀
    rw [h₁]
    exact mul_pos (hr.1.resolve_right (fun hh => h₀.ne' (a.first_instant hh.2))) h₂
  rw [h₁,mul_div_cancel_right₀ _ h₂.ne']

theorem deliver (h : GoodPair (c.m-2) a.d a.C K z w) (hK : K ∈ Ioo 0 (a.cap ε))
    (he : 0 < ε) {R : ℝ} (hz : z.re < min 0 (R*a.D)) :
    ∃ (q : Coeff c) (z' w' : ℂ),
      ConstantCase a.b a.J q ∧ (∀ j ∈ a.J, q.back j 0 ∈ Ioc 0 ε) ∧
      z'.re < R ∧ Resonance q a.η z' w' := by
  obtain ⟨u,r,hu,hr,hr₀,hh⟩ := adjusted h hK.1.ne'
  have hp : ∀ᶠ n in along, small n ∈ Ioo 0 (a.cap ε) :=
    (small_zero.eventually (gt_mem_nhds (a.cap_pos he))).mono fun n hn => ⟨small_pos n,hn⟩
  have hr₁ : ∀ᶠ n in along, (0:ℝ) < r n ∨ r n = 0 ∧ a.d = 1 := by
    rcases h.lower.eq_or_lt with hx|hx
    · exact Eventually.of_forall fun n => .inr ⟨hr₀ hx.symm n,(h.real hx.symm).1⟩
    exact (hr.eventually (lt_mem_nhds (div_pos hx h.top))).mono fun _ hn => .inl hn
  rw [h.equal] at hz
  have h₀ := (to_real hu.fst_nhds).eventually (gt_mem_nhds hz)
  have h₁ := (to_imag hu.fst_nhds).eventually (lt_mem_nhds h.top)
  have h₂ := hr.eventually (gt_mem_nhds ((div_lt_one h.top).mpr h.higher))
  have h₃ := hu.snd_nhds.fst_nhds.eventually (Ioo_mem_nhds hK.1 hK.2)
  have h₄ := a.eventually_diag hu.snd_nhds.snd_nhds
  obtain ⟨n,⟨hx,hy⟩,hn,hi,hr',hk,ht,hp',hr''⟩ :=
    (hh.and (h₀.and (h₁.and (h₂.and (h₃.and (h₄.and (hp.and hr₁))))))).exists
  obtain ⟨hq,hs⟩ := a.realised hk hp' ht
  obtain ⟨hn₁,hn₂⟩ := lt_min_iff.mp hn
  refine ⟨_,_,_,hq,hs,?_,realise_tuned hk hp' ht hi hn₁ ⟨hr'',hr'⟩ hx hy⟩
  rw [Complex.div_ofReal_re,tuned_re]
  exact (div_lt_iff₀ a.Dpos).mpr hn₂

theorem failure (h : Abundant (c.m-2) a.d a.C) : ArbitrarilyFar a.b a.J a.η := by
  intro ε he R
  obtain ⟨K,z,w,hK,hz,h⟩ := h _ (a.cap_pos he) (min 0 (R*a.D))
  exact deliver h hK he hz

end Design
end Auto

end CyclicDelay
