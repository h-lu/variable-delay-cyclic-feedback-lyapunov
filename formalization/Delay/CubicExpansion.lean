module

public import Delay.ThreeRows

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
variable {j : Row c}

theorem VanishingGains.term (hv : VanishingGains b J Q) (j : Row c) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun n => constantTerm (Q n) j) along (𝓝 a) := by
  obtain ⟨a,ha,hg⟩ := hv.size
  obtain ⟨d,hd⟩ := hv.diagonal (outside j)
  exact ⟨_,ha,by simpa only [constantTerm,zero_mul,add_zero] using hg.add ((hv.gain j).mul hd)⟩

theorem nonneg_gain (hq : ConstantCase b J q) (i : Row c) : 0 ≤ linkGain q i := by
  apply mul_nonneg (hq.bpos _).le
  unfold reverse backCoeff
  split
  · exact le_rfl
  exact (hq.back _).1

theorem VanishingGains.deleted_zero (hv : VanishingGains b J Q) (j i : Row c) :
    Tendsto (fun n => deleted (Q n) j i) along (𝓝 0) := by
  by_cases hi : i = j
  · simp only [deleted,ite_eq_left hi];exact tendsto_const_nhds
  simpa only [deleted,ite_eq_right hi,Complex.ofReal_zero] using (hv.gain i).ofReal

theorem cubic_normalized (hv : VanishingGains b J Q) (hz : Deep η Q Z)
    (j : Row c) (hw : Tendsto W along (𝓝 w)) :
    Tendsto (fun n => cubicPoly (Q n) j (Z n + W n) / Z n^c.m) along (𝓝 1) := by
  have hb (i) := ratio_zero (power_escape hz.large (by decide : 0 < 2)) (hv.deleted_zero j i)
  have he := finish_limit (A := fun _ : Row c => 1) (B := 0) (moving_diag hv hz hw) hb
  rw [constant_finish,one_pow] at he
  exact he.congr fun n => uniform_scale _ _ _ (deleted_first _ _)

theorem cubic_at_center (hv : VanishingGains b J Q) (hz : Deep η Q Z) (j : Row c) :
    Tendsto (fun n => cubicPoly (Q n) j (Z n) / Z n^c.m) along (𝓝 1) := by
  simpa only [add_zero] using cubic_normalized hv hz j (tendsto_const_nhds (x := (0:ℂ)))

theorem diagonal_tangent (hv : VanishingGains b J Q) (hz : Deep η Q Z) (ht : Vertical Z)
    (i : Row c) : Tangential (fun n => ‖Z n‖) (fun n => scaledA (Q n) (Z n) i)
      (fun _ => 1) 1 := by
  obtain ⟨a,ha⟩ := hv.diagonal i
  refine ⟨escape_diag hz.large ha.ofReal,tendsto_const_nhds,a,?_⟩
  have he := (ha.ofReal.mul ht.reverse).neg
  rw [mul_neg,neg_neg] at he
  rw [mul_one]
  apply he.congr'
  filter_upwards [hz.nz] with n hn
  rw [scaledA,mainDiag,sub_div,div_self hn]
  ring

theorem cubic_minor_tangent (hv : VanishingGains b J Q) (hz : Deep η Q Z)
    (ht : Vertical Z) (j i : Row c) :
    Tangential (fun n => ‖Z n‖) (fun n => deleted (Q n) j i / Z n^2) (fun _ => 0) 0 := by
  have hl := hv.deleted_zero j i
  refine ⟨ratio_zero (power_escape hz.large (by decide : 0 < 2)) hl,tendsto_const_nhds,0,?_⟩
  have he := ht.reverse.mul (ratio_zero hz.large hl)
  rw [mul_zero] at he
  rw [mul_zero]
  apply he.congr
  intro n
  rw [sub_zero,div_mul_div_comm,sq,mul_div_assoc]

def modulusP (q : Coeff c) (j : Row c) (z : ℂ) := ‖cubicPoly q j z / z^c.m‖

theorem cubic_tangent (hv : VanishingGains b J Q) (hz : Deep η Q Z)
    (ht : Vertical Z) (j : Row c) :
    Tendsto (fun n => ‖Z n‖ * (modulusP (Q n) j (Z n) - 1)) along (𝓝 0) := by
  have hh := tangential_finish (A := fun n => scaledA (Q n) (Z n))
    (D := fun _ _ => 1) (B := fun n i => deleted (Q n) j i / Z n^2) (E := fun _ => 0)
    (diagonal_tangent hv hz ht) (cubic_minor_tangent hv hz ht j)
  rw [one_pow] at hh
  have he := hh.modulus one_ne_zero
  simp only [constant_finish,one_pow,norm_one] at he
  apply he.congr
  intro n
  rw [modulusP,cubicPoly,← uniform_scale _ _ _ (deleted_first _ _)];rfl

end Auto

end CyclicDelay
