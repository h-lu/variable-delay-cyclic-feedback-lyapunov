module

public import Delay.AffineTerm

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

namespace Cubic
variable (h : Cubic η j) (hv : VanishingGains b J Q) (hz : Deep η Q Z)
include h hv hz

theorem vertical (hp : 0 < totalDelay η) : Vertical Z := by
  obtain ⟨a,ha,hh⟩ := hz.affine_positive hv j
  have ht : Tendsto (fun n => modulusP (Q n) j (Z n)) along (𝓝 1) := by
    simpa only [modulusP,norm_one] using (cubic_at_center hv hz j).norm
  apply hz.vertical (unit_pos hp) (lt_min one_pos (half_pos ha))
  filter_upwards [hz.nz,hz.root,hh,ht.eventually_lt_const (by norm_num : (1:ℝ)<2)]
    with n hn he hl hu
  have he' := h.modulus (hv.bounds n) he hn
  rw [mul_assoc,← anchor_modulus] at he'
  have hk : a/2 ≤ ‖anchor η (Z n)‖^c.m := by
    linarith [mul_le_mul_of_nonneg_right hu.le (pow_nonneg (norm_nonneg (anchor η (Z n))) c.m)]
  have hd : min 1 (a/2) ≤ ‖anchor η (Z n)‖ := by
    rcases le_total 1 ‖anchor η (Z n)‖ with hh|hh
    · exact (min_le_left _ _).trans hh
    exact (min_le_right _ _).trans (hk.trans (pow_le_of_le_one (norm_nonneg _) hh (mpos c).ne'))
  simpa only [anchor,stretch,norm_mul,exp_norm] using hd

theorem local_eq : Vary (fun n => nearRoot (Q n) η (Z n)) (localLimit (totalDelay η)) := by
  intro w W hw
  have ht := (cubic_normalized hv hz j hw).sub (((hz.affine_ratio hv j hw).mul
    (cubic_at_center hv hz j)).mul (to_exp (hw.neg.mul_const (totalDelay η:ℂ))))
  rw [one_mul,one_mul] at ht
  apply ht.congr'
  obtain ⟨a,ha,hh⟩ := hz.affine_positive hv j
  filter_upwards [hh,hz.root,hz.nz] with n hl hn hn'
  have he : affine (Q n) j (Z n) ≠ 0 := norm_pos_iff.mp (ha.trans_le hl)
  simp only [nearRoot,h.chi_val,h.root (hv.bounds n) hn,neg_add,add_mul,Complex.exp_add]
  field_simp

omit h hv hz in
theorem order_aux {s t p q : ℝ} (hs : 0 < s) (hl : s ≤ t) (hq : 0 ≤ q)
    (hh : q*t^3*s ≤ p*s^3*t) : t*q ≤ s*p := by
  have ht := hs.trans_le hl
  have hh' : q*t^2 ≤ p*s^2 := by
    apply le_of_mul_le_mul_right _ (mul_pos hs ht)
    linarith
  apply le_of_mul_le_mul_right _ hs
  nlinarith [mul_le_mul_of_nonneg_left hl (mul_nonneg hq ht.le)]

theorem ordered (hw : Deep η Q W) (he : ∀ᶠ n in along, (W n).re = (Z n).re)
    (hl : ∀ᶠ n in along, ‖Z n‖ ≤ ‖W n‖) :
    ∀ᶠ n in along, ‖W n‖ * modulusP (Q n) j (W n) ≤ ‖Z n‖ * modulusP (Q n) j (Z n) := by
  obtain ⟨_,ha,hg⟩ := hv.term j
  filter_upwards [he,hl,hz.nz,hw.nz,hz.root,hw.root,hg.eventually_const_lt ha,
    hz.far.eventually (eventually_le_atBot 0)] with n he hl hn hn' hk hk' ha hr
  have hh := affine_compare (hv.bounds n) ha.le hr he hl
  rw [h.modulus (hv.bounds n) hk hn,h.modulus (hv.bounds n) hk' hn',he,h.dim] at hh
  apply order_aux (norm_pos_iff.mpr hn) hl (show 0 ≤ modulusP (Q n) j (W n) from norm_nonneg _)
  apply le_of_mul_le_mul_right _ (Real.exp_pos ((Z n).re*totalDelay η))
  linarith

theorem gap_estimate (hp : 0 < totalDelay η) (hw : Deep η Q W)
    (he : ∀ᶠ n in along, (W n).re = (Z n).re)
    (hl : ∀ᶠ n in along, ‖Z n‖ ≤ ‖W n‖) :
    Tendsto (fun n => ‖W n‖-‖Z n‖) along (𝓝 0) := by
  have ha := cubic_tangent hv hz (h.vertical hv hz hp) j
  have hb := cubic_tangent hv hw (h.vertical hv hw hp) j
  have ht := ha.sub hb
  rw [sub_self] at ht
  refine squeeze_zero' (hl.mono fun _ hn => sub_nonneg.mpr hn) ?_ ht
  filter_upwards [h.ordered hv hz hw he hl] with n hn
  linarith

theorem close (hp : 0 < totalDelay η) (hw : Deep η Q W)
    (he : ∀ᶠ n in along, (W n).re = (Z n).re) :
    Tendsto (fun n => W n-Z n) along (𝓝 0) := by
  apply (h.vertical hv hw hp).close (h.vertical hv hz hp) he
  rcases along_or.mp (Eventually.of_forall fun n => le_total ‖Z n‖ ‖W n‖) with hl|hl
  · exact h.gap_estimate hv hz hp hw he hl
  simpa only [neg_sub,neg_zero] using
    (h.gap_estimate hv hw hp hz (he.mono fun _ h => h.symm) hl).neg

end Cubic
end Auto

end CyclicDelay
