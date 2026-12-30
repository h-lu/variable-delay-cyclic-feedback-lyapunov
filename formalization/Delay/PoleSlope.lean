module

public import Delay.PoleLimits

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

namespace Pole
variable {ρ : ℂ} {X : ℕ → ℝ} {f : ℕ → PairVars}

def scaledSlope (l : ℕ) (K : ℝ) (z : ℂ) :=
  z * rootSlope l 1 K z / feedback 1 K z

theorem scaledSlope_eq (l : ℕ) (hK : 0 < K) (hz : z ≠ 0) :
    scaledSlope l K z = (z+(l+2:ℂ))/feedback 1 K z-l := by
  have hn : feedback 1 K z ≠ 0 :=
    div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hK.ne')
      (Complex.exp_ne_zero _)) (pow_ne_zero _ hz)
  rw [scaledSlope,rootSlope,Complex.ofReal_one,sub_self,zero_mul,sub_zero]
  field_simp
  ring

theorem scaledSlope_gain (hz : z ≠ 0) (K : ℝ) (l : ℕ) :
    gainRate l 1 K z = z/scaledSlope l K z := by
  rw [gainRate,scaledSlope,div_div_eq_mul_div,mul_div_mul_left _ _ hz]

theorem scaledSlope_diag (hz : z ≠ 0) (K : ℝ) (hl : 0 < l) :
    diagRate l 1 K z = l/scaledSlope l K z := by
  rw [diagRate_posdim hl,scaledSlope_gain hz]
  field_simp

structure SlowRate (l : ℕ) (G X : ℕ → ℝ) (Z : ℕ → ℂ) (ρ : ℂ) : Prop where
  dim : 0 < l
  left : ρ.re < 0
  large : Tendsto X along atTop
  shape : Tendsto (fun n => Z n/(X n:ℂ)) along (𝓝 ρ)
  scale : Tendsto (fun n => scaledSlope l (G n) (Z n)) along (𝓝 (-(l:ℂ)))

theorem Approach.slow_rate (h : Approach l ρ B X Y f) :
    SlowRate l (fun n => gain l B (X n) (f n)) X (fun n => low ρ (f n) (X n)) ρ := by
  refine ⟨h.dim,h.left,h.slowLarge,h.low_limit,?_⟩
  have hq := h.q_lim.ofReal
  rw [Complex.ofReal_one] at hq
  have hh := (((h.low_limit.add (div_scale h.slowLarge
    (tendsto_const_nhds (x := (l:ℂ)+2)))).mul h.slow_part).div hq one_ne_zero).sub_const (l:ℂ)
  rw [mul_zero,zero_div,zero_sub] at hh
  apply hh.congr'
  filter_upwards [h.gain_pos,h.slowLarge.eventually (eventually_gt_atTop 0),
    h.far.eventually (eventually_lt_atBot 0)] with n hk hx hz
  have hn : low ρ (f n) (X n) ≠ 0 := fun he => hz.ne (by rw [he];rfl)
  have hm := Complex.ofReal_ne_zero.mpr hx.ne'
  dsimp only [Pi.div_apply]
  rw [scaledSlope_eq _ hk hn,part_feedback hx h.pos,div_div_eq_mul_div]
  field_simp

namespace SlowRate
variable (h : SlowRate l G X Z ρ)
include h

theorem negative : ∀ᶠ n in along, (Z n).re < 0 := by
  have hh := to_real h.shape
  simp only [Complex.div_ofReal_re] at hh
  filter_upwards [hh.eventually (gt_mem_nhds h.left),
    h.large.eventually (eventually_gt_atTop 0)] with n hn hx
  simpa using (div_lt_iff₀ hx).mp hn

theorem nz : ∀ᶠ n in along, Z n ≠ 0 :=
  h.negative.mono fun _ hn he => hn.ne (by rw [he];rfl)

theorem nonzero : -(l:ℂ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr h.dim.ne')

theorem good (hz : ∀ᶠ n in along, sparseDet l 1 C (G n) 0 (Z n) = 0) :
    ∀ᶠ n in along, GoodRoot l 1 C (G n) (Z n) := by
  filter_upwards [h.nz,hz,h.scale.eventually_ne h.nonzero] with n hn he hs
  exact ⟨hn,he,fun hh => hs (by rw [scaledSlope,hh,mul_zero,zero_div])⟩

theorem gain_lim :
    Tendsto (fun n => gainRate l 1 (G n) (Z n)/X n) along (𝓝 (ρ / -(l:ℂ))) := by
  apply (h.shape.div h.scale h.nonzero).congr'
  filter_upwards [h.nz] with n hn
  rw [Pi.div_apply,scaledSlope_gain hn,div_right_comm]

theorem diag_lim :
    Tendsto (fun n => diagRate l 1 (G n) (Z n)) along (𝓝 (-1)) := by
  have he := (tendsto_const_nhds (x := (l:ℂ))).div h.scale h.nonzero
  rw [div_neg,div_self (Nat.cast_ne_zero.mpr h.dim.ne')] at he
  apply he.congr'
  filter_upwards [h.nz] with n hn
  exact (scaledSlope_diag hn _ h.dim).symm

end SlowRate
end Pole
end Auto

end CyclicDelay
