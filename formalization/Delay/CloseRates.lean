module

public import Delay.LeadingRates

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

structure CloseRate (l : ℕ) (d : ℝ) (G Y : ℕ → ℝ) (Z : ℕ → ℂ) (u : ℂ) : Prop where
  large : Tendsto Y along atTop
  ratio : Tendsto (fun n => Z n/(Y n:ℂ)) along (𝓝 I)
  minor : Tendsto (fun n => (Y n:ℂ)*feedback d (G n) (Z n)) along (𝓝 u)

def diagLead (l : ℕ) : ℝ := if l = 0 then 1 else 0
def diagDiff (l : ℕ) (d : ℝ) : ℝ := if l = 0 then 1-d else l

namespace CloseRate
variable (h : CloseRate l d G Y Z u)
include h

theorem basic : RateLimit l d G Y Z 1 0 := by
  refine ⟨h.large,by simpa using h.ratio,one_pos,?_,by simp⟩
  apply (div_scale h.large h.minor).congr'
  filter_upwards [h.large.eventually (eventually_gt_atTop 0)] with n hn
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hn.ne')

theorem slope : Tendsto (fun n => rootSlope l d (G n) (Z n)) along (𝓝 1) := by
  simpa using h.basic.slope

theorem gain : Tendsto (fun n => (Y n:ℂ)*gainRate l d (G n) (Z n)) along (𝓝 u) := by
  have hh := h.minor.div h.slope one_ne_zero
  rw [div_one] at hh
  exact hh.congr' <| Eventually.of_forall fun _ => mul_div_assoc _ _ _

theorem low_diag : Tendsto (fun n => (Y n:ℂ)*diagRate l d (G n) (Z n)) along
    (𝓝 (-(diagLead l:ℂ)*I)) := by
  have hh := ((h.basic.minor.const_mul (l:ℂ)).const_add ((tilt l:ℂ)-l)).div
    (h.ratio.mul h.slope) (by simp)
  have he : (tilt l:ℂ)-l = (diagLead l:ℂ) := by cases l <;> simp [tilt,diagLead]
  rw [he,mul_zero,add_zero,mul_one,div_eq_mul_inv _ I,Complex.inv_I,mul_neg,← neg_mul] at hh
  apply hh.congr'
  filter_upwards [h.large.eventually (eventually_gt_atTop 0)] with n hn
  dsimp [diagRate,Pi.div_apply]
  rw [he]
  have hn' := Complex.ofReal_ne_zero.mpr hn.ne'
  field_simp

theorem high_diag (hl : 0 < l) :
    Tendsto (fun n => (Y n:ℂ)^2*diagRate l d (G n) (Z n)) along (𝓝 (-(l:ℂ)*I*u)) := by
  have hh := (h.gain.const_mul (l:ℂ)).div h.ratio Complex.I_ne_zero
  rw [div_eq_mul_inv _ I,Complex.inv_I,show (l:ℂ)*u*(-I) = -(l:ℂ)*I*u by ring] at hh
  apply hh.congr'
  filter_upwards [h.large.eventually (eventually_gt_atTop 0)] with n hn
  dsimp only [Pi.div_apply]
  rw [diagRate_posdim hl]
  have hn' := Complex.ofReal_ne_zero.mpr hn.ne'
  field_simp

theorem gain_mul :
    Tendsto (fun n => Z n*feedback d (G n) (Z n)) along (𝓝 (I*u)) := by
  apply (h.ratio.mul h.minor).congr'
  filter_upwards [h.large.eventually (eventually_gt_atTop 0)] with n hn
  have hn' := Complex.ofReal_ne_zero.mpr hn.ne'
  field_simp

end CloseRate

theorem rootSlope_mul {z : ℂ} (hz : z ≠ 0) (d K : ℝ) :
    z*rootSlope 0 d K z = z+2-(1-(d:ℂ))*(z*feedback d K z) := by
  rw [rootSlope,Nat.cast_zero,zero_mul,sub_zero,zero_add]
  field_simp
  ring

end Auto

end CyclicDelay
