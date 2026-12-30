module

public import Delay.StripBounds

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

def Vertical (Z : ℕ → ℂ) := Tendsto (fun n => Z n / (‖Z n‖:ℂ)) along (𝓝 Complex.I)

theorem Vertical.height (h : Vertical Z) :
    Tendsto (fun n => (Z n).im / ‖Z n‖) along (𝓝 1) := by
  simpa only [Complex.div_ofReal_im,Complex.I_im] using to_imag h

theorem Vertical.reverse (h : Vertical Z) :
    Tendsto (fun n => (‖Z n‖:ℂ) / Z n) along (𝓝 (-Complex.I)) := by
  simpa only [inv_div,Complex.inv_I] using Tendsto.inv₀ h Complex.I_ne_zero

theorem Vertical.positive (h : Vertical Z) : ∀ᶠ n in along, 0 < (Z n).im := by
  filter_upwards [h.height.eventually_const_lt one_pos] with n hn
  exact lt_of_not_ge fun he => hn.not_ge (div_nonpos_of_nonpos_of_nonneg he (norm_nonneg _))

theorem Deep.direction (hz : Deep η Q Z)
    (hr : Tendsto (fun n => (Z n).re / ‖Z n‖) along (𝓝 0)) : Vertical Z := by
  let V (n : ℕ) := Z n / (‖Z n‖:ℂ)
  have hn : ∀ᶠ n in along, ‖V n‖ = 1 := by
    filter_upwards [hz.nz] with n hn
    rw [show V n = _ from rfl,norm_div,Complex.norm_real,norm_norm,div_self (norm_ne_zero_iff.mpr hn)]
  obtain ⟨u,hu⟩ := bounded_limit (u := V) (C := 1) (hn.mono fun _ hh => hh.le)
  have ha : ‖u‖ = 1 := tendsto_nhds_unique_of_eventuallyEq hu.norm tendsto_const_nhds hn
  have hb : u.re = 0 := tendsto_nhds_unique_of_eventuallyEq (to_real hu) hr
    (Eventually.of_forall fun _ => Complex.div_ofReal_re _ _)
  have hc : 0 ≤ u.im := ge_of_tendsto (to_imag hu)
    (hz.upper.mono fun n h => by
      change (0:ℝ) ≤ (Z n / (‖Z n‖:ℂ)).im
      rw [Complex.div_ofReal_im]; exact div_nonneg h (norm_nonneg _))
  have hs := Complex.sq_norm u
  rw [ha,Complex.normSq_apply,hb] at hs
  have he : u = Complex.I := Complex.ext hb (by rw [Complex.I_im];nlinarith)
  rw [he] at hu
  exact hu

theorem Deep.vertical (hz : Deep η Q Z) {d a : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hl : ∀ᶠ n in along, a ≤ ‖Z n‖*Real.exp ((Z n).re*d)) : Vertical Z := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 d hd).comp
    (tendsto_neg_atBot_atTop.comp hz.far)
  have hm : Tendsto (fun n => -(Z n).re * Real.exp ((Z n).re*d) / a) along (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_one,neg_mul_neg,mul_comm d,zero_div]
      using he.div_const a
  apply hz.direction
  refine squeeze_zero_norm' ?_ hm
  filter_upwards [hz.nz,hz.far.eventually (eventually_le_atBot 0),hl] with n hn hr hh
  rw [norm_div,Real.norm_of_nonpos hr,norm_norm]
  apply (div_le_div_iff₀ (norm_pos_iff.mpr hn) ha).mpr
  rw [mul_assoc,mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left hh (neg_nonneg.mpr hr)

theorem Narrow.vertical (h : Narrow η J) (hp : 0 < totalDelay η)
    (hv : VanishingGains b J Q) (hz : Deep η Q Z) : Vertical Z := by
  obtain ⟨w,hw⟩ := h.anchor_limit hp hv hz
  obtain ⟨A,hA,hg⟩ := hv.full
  have he := h.anchor_power hp hv hz hw hg
  have hn : w ≠ 0 := by
    intro he'
    rw [he',zero_pow (mpos c).ne'] at he
    exact Complex.ofReal_ne_zero.mpr hA he.symm
  apply hz.vertical (unit_pos hp) (half_pos (norm_pos_iff.mpr hn))
  filter_upwards [hw.norm.eventually_const_lt (half_lt_self (norm_pos_iff.mpr hn))] with n hl
  simpa only [anchor,stretch,norm_mul,exp_norm] using hl.le

end Auto

end CyclicDelay
