module

public import Delay.SeparateSystem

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

open scoped Real
open Complex (I)
variable {δ x y : ℝ}

variable {u v : ℂ} {κ g t R : ℝ} {Y H : ℕ → ℝ} {U V : ℕ → ℂ}

variable {θ φ : ℂ} {Z W : ℕ → ℂ} {G : ℕ → ℝ}

namespace Separated
variable {S P S' P' : ℂ} {a b Q : ℝ}

theorem real_rate (h : RateLimit l d G Y Z t a) :
    Tendsto (fun n => gainRate l d (G n) (Z n)) along (𝓝 (velocity d a:ℂ)) := by
  simpa only [velocity,slope,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_one] using h.rate

theorem diag_rate (hl : 0 < l) (h : RateLimit l d G Y Z t a) :
    Tendsto (fun n => (Y n:ℂ)*diagRate l d (G n) (Z n)) along
      (𝓝 (-(↑((l:ℝ)*velocity d a/t):ℂ)*I)) := by
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr h.pos.ne') Complex.I_ne_zero
  have hh := ((real_rate h).const_mul (l:ℂ)).div h.ratio hn
  rw [show (l:ℂ)*velocity d a/((t:ℂ)*I) = -(↑((l:ℝ)*velocity d a/t):ℂ)*I by
    push_cast
    rw [div_mul_eq_div_mul_one_div,one_div,Complex.inv_I,mul_neg,neg_mul]] at hh
  apply hh.congr'
  filter_upwards [h.large.eventually (eventually_gt_atTop 0)] with n hn
  have hn' := Complex.ofReal_ne_zero.mpr hn.ne'
  dsimp only [Pi.div_apply]
  rw [diagRate_posdim hl]
  field_simp

theorem twist_limit (hl : 0 < l)
    (h : RateLimit l d G Y Z 1 a) (k : RateLimit l d G Y W Q b) :
    Tendsto (fun n => pairTwist l d (G n) (Z n) (W n)) along
      (𝓝 ((velocity d b-velocity d a)*((l:ℝ)*velocity d b/Q-Q*(l:ℝ)*velocity d a))) := by
  have h₁ := real_rate h
  have h₂ := real_rate k
  have h₃ := diag_rate hl h
  have h₄ := diag_rate hl k
  have ht := ((to_real (h₂.sub h₁)).mul
    ((k.imag.mul (to_imag h₃)).sub (h.imag.mul (to_imag h₄)))).sub
    ((to_real (h₄.sub h₃)).mul
      ((k.imag.mul (to_imag h₁)).sub (h.imag.mul (to_imag h₂))))
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,
    Complex.neg_im,Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,
    mul_one,mul_zero,neg_zero,div_one,sub_zero,add_zero,one_mul] at ht
  rw [show Q*(-((l:ℝ)*velocity d a))- -((l:ℝ)*velocity d b/Q) =
      (l:ℝ)*velocity d b/Q-Q*(l:ℝ)*velocity d a by ring] at ht
  apply ht.congr'
  filter_upwards [h.large.eventually (eventually_gt_atTop 0)] with n hn
  simp only [pairTwist,twist,turnRate,Complex.sub_re,zero_mul,add_zero,sub_zero]
  field_simp

theorem pairs (hl : 0 < l) (hq : 1 < Q)
    (h : RateLimit l d G Y Z 1 a) (k : RateLimit l d G Y W Q b)
    (ha : velocity d a < 0) (hb : 0 < velocity d b)
    (he : ∀ᶠ n in along, sparseDet l d C (G n) 0 (Z n) = 0 ∧
      sparseDet l d C (G n) 0 (W n) = 0)
    (hr : ∀ᶠ n in along, (Z n).re = (W n).re) :
    ∀ᶠ n in along, GoodPair l d C (G n) (Z n) (W n) := by
  apply complex_pairs h k he hr
  · filter_upwards [h.imag.eventually_lt k.imag hq,
      h.large.eventually (eventually_gt_atTop 0)] with n hn hy
    exact (div_lt_div_iff_of_pos_right hy).mp hn
  have hq' := k.pos
  have hp : 0 < (l:ℝ) := by exact_mod_cast hl
  have h₁ := sub_pos.mpr (ha.trans hb)
  have h₂ := sub_pos.mpr ((mul_neg_of_pos_of_neg (mul_pos hq' hp) ha).trans
    (div_pos (mul_pos hp hb) hq'))
  exact (twist_limit hl h k).eventually_ne (mul_pos h₁ h₂).ne'

end Separated
end Auto

namespace Auto
open Asymptotic
open scoped ComplexConjugate
variable {l : ℕ} {K d C B τ p ε : ℝ} {z w : ℂ}

open scoped Real
open Complex (I)
variable {δ x y : ℝ}

variable {u v : ℂ} {κ g t R : ℝ} {Y H : ℕ → ℝ} {U V : ℕ → ℂ}

variable {θ φ : ℂ} {Z W : ℕ → ℂ} {G : ℕ → ℝ}

namespace Separated
variable {S P S' P' : ℂ} {a b Q : ℝ}

theorem abundant (hl : 0 < l) (hd : 2 < ((l:ℝ)+2)*d)
    (hB : 0 < B) (hk : 0 < κ) (hq : 1 < Q)
    (h : Balance l d κ 1 u S P a) (k : Balance l d κ Q u S' P' b)
    (ha : velocity d a < 0) (hb : 0 < velocity d b)
    {T : ℕ → ℝ} (hy : Tendsto Y along atTop)
    (ht : Tendsto (fun n => T n/Y n) along (𝓝 Q))
    (hs : ∀ n, δ*roll (Y n) = S) (hp : ∀ n, roll (d*Y n) = P)
    (hs' : ∀ n, δ*roll (T n) = S') (hp' : ∀ n, roll (d*T n) = P') :
    Abundant l d (δ*B) := by
  obtain ⟨f,hf,he⟩ := solve h k hk (ha.trans hb) hy ht B
  have hκ := hf.snd_nhds.snd_nhds
  have hu := hf.fst_nhds
  have hw : Tendsto (fun n => offset (f n)) along (𝓝 u) := by
    simpa only [offset,Complex.ofReal_zero,zero_mul,add_zero] using
      hu.add (hf.snd_nhds.fst_nhds.ofReal.mul_const I)
  have h₁ := h.limit hy hκ hu (unit_ratio hy) hp B
  have h₂ := k.limit hy hκ hw ht hp' B
  apply abundant_along (separated_decay hy hκ hd B) _ (placed_far hy hu l B Y)
    (pairs hl hq h₁ h₂ ha hb _ _)
  · filter_upwards [hκ.eventually (lt_mem_nhds hk),hy.eventually (eventually_gt_atTop 0)]
      with n hn hy
    unfold scaledGain
    positivity
  · filter_upwards [he,hy.eventually (eventually_gt_atTop 0)] with n hn hy
    exact unpack hB hy (hs n) (hp n) (hs' n) (hp' n) _ hn
  filter_upwards with n
  simp [placed,base_re,offset]

end Separated
end Auto

end CyclicDelay
