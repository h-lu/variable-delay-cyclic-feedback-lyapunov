module

public import Delay.RadiusGap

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

def scaledA (q : Coeff c) (z : ℂ) (i : Row c) := mainDiag q z i / z
def scaledB (q : Coeff c) (η : Arguments c) (z : ℂ) (i : Row c) := minorDiag q η z i / z^2

def Negligible (η : Arguments c) (Q : ℕ → Coeff c) (Z : ℕ → ℂ) :=
  ∀ i, Tendsto (fun n => scaledB (Q n) η (Z n) i) along (𝓝 0)

theorem scaledB_eq (q : Coeff c) (η : Arguments c) (z : ℂ) (i : Row c) :
    scaledB q η z i = locB q η z i / anchor η z ^ 2 := by
  rw [scaledB,locB_eq,anchor,mul_pow,sq (stretch _ _),mul_comm (z^2),stretch,
    mul_div_mul_left _ _ (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))]

theorem Narrow.negligible (h : Narrow η J) (hp : 0 < totalDelay η)
    (hv : VanishingGains b J Q) (hz : Deep η Q Z) : Negligible η Q Z := by
  obtain ⟨w,hw⟩ := h.anchor_limit hp hv hz
  obtain ⟨A,hA,hg⟩ := hv.full
  have he := h.anchor_power hp hv hz hw hg
  have hn : w ≠ 0 := by
    intro he'
    rw [he',zero_pow (mpos c).ne'] at he
    exact Complex.ofReal_ne_zero.mpr hA he.symm
  intro i
  simp only [scaledB_eq]
  have ht := (h.locB_zero hp hv hz i).div (hw.pow 2) (pow_ne_zero 2 hn)
  rw [zero_div] at ht
  exact ht

theorem moving_diag (hv : VanishingGains b J Q) (hz : Deep η Q Z)
    (hw : Tendsto W along (𝓝 w)) (i : Row c) :
    Tendsto (fun n => mainDiag (Q n) (Z n+W n) i / Z n) along (𝓝 1) := by
  obtain ⟨_,ha⟩ := hv.diagonal i
  have he := escape_diag hz.large (ha.ofReal.sub hw)
  simpa only [mainDiag,sub_sub_eq_add_sub] using he

theorem Negligible.moving (h : Negligible η Q Z) (hw : Tendsto W along (𝓝 w)) (i : Row c) :
    Tendsto (fun n => minorDiag (Q n) η (Z n+W n) i / Z n^2) along (𝓝 0) := by
  have he := (h i).mul (to_exp (hw.neg.mul_const (delay η i:ℂ)))
  rw [zero_mul] at he
  apply he.congr
  intro n
  simp only [scaledB,minorDiag,neg_add,add_mul,Complex.exp_add]
  ring

theorem Negligible.finish_near (h : Negligible η Q Z) (hv : VanishingGains b J Q)
    (hz : Deep η Q Z) (hw : Tendsto W along (𝓝 w)) :
    Tendsto (fun n => finish (mainDiag (Q n) (Z n+W n)) (minorDiag (Q n) η (Z n+W n)) / Z n^c.m)
      along (𝓝 1) := by
  have he := finish_limit (A := fun _ : Row c => 1) (B := 0)
    (moving_diag hv hz hw) (h.moving hw)
  rw [constant_finish,one_pow] at he
  exact he.congr fun n => uniform_scale _ _ _ (minor_zero _ _ _)

theorem Negligible.local_eq (h : Negligible η Q Z) (hv : VanishingGains b J Q)
    (hz : Deep η Q Z) : Vary (fun n => nearRoot (Q n) η (Z n)) (localLimit (totalDelay η)) := by
  intro w W hw
  have ho : Tendsto (fun n => closing (Q n) η (Z n) / Z n^c.m) along (𝓝 1) := by
    apply (h.finish_near hv hz (tendsto_const_nhds (x := (0:ℂ)))).congr'
    filter_upwards [hz.scalar hv] with n hh
    simp only [add_zero,hh]
  have he := (h.finish_near hv hz hw).sub
    (ho.mul (to_exp (hw.neg.mul_const (totalDelay η:ℂ))))
  rw [one_mul] at he
  apply he.congr
  intro n
  simp only [nearRoot,chi,closing,neg_add,add_mul,Complex.exp_add]
  ring

end Auto

end CyclicDelay
