module

public import Delay.CubicRatios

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

def crossGain (q : Coeff c) (j : Row c) :=
  if j = second c then linkGain q j * linkGain q (lastRow c) else 0

def fraction (q : Coeff c) (j : Row c) (z : ℂ) :=
  (-(sizeB q:ℂ) * mainDiag q z j + crossGain q j) / affine q j z

theorem fraction_pos (hv : VanishingGains b J Q) (hz : Deep η Q Z) (hu : Vertical Z)
    (j : Row c) : ∀ᶠ n in along, 0 < (fraction (Q n) j (Z n)).im := by
  obtain ⟨B,hB,hb⟩ := hv.size
  obtain ⟨A,hA,ha⟩ := hv.term j
  obtain ⟨d,hd⟩ := hv.diagonal j
  have hk : Tendsto (fun n => crossGain (Q n) j) along (𝓝 0) := by
    by_cases he : j = second c
    · simpa only [crossGain,ite_eq_left he,zero_mul] using (hv.gain j).mul (hv.gain (lastRow c))
    simp only [crossGain,ite_eq_right he];exact tendsto_const_nhds
  have hh := (hb.neg.mul ha.neg).sub (((hb.mul hd).add hk).mul (hv.gain j))
  rw [mul_zero,sub_zero,neg_mul_neg] at hh
  obtain ⟨e,he,hl⟩ := hz.affine_positive hv j
  filter_upwards [hu.positive,hh.eventually_const_lt (mul_pos hB hA),hl] with n hn h h'
  have hg : affine (Q n) j (Z n) ≠ 0 := norm_pos_iff.mp (he.trans_le h')
  have hu := fractional_pos h hn (by
    simp only [Complex.ofReal_neg,← sub_eq_add_neg];exact hg)
  simp only [Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_mul,← sub_eq_add_neg] at hu
  rw [fraction,mainDiag,affine,show -(sizeB (Q n):ℂ)*(Z n-(Q n).a j 0) + crossGain (Q n) j =
    -(sizeB (Q n):ℂ)*Z n + (↑(sizeB (Q n))*↑((Q n).a j 0)+↑(crossGain (Q n) j)) by ring]
  exact hu

theorem linear_term (j : Row c) (q : Coeff c) (z : ℂ) :
    affine q j z = (linkGain q j:ℂ)*mainDiag q z (outside j) - sizeB q := by
  rw [affine,constantTerm,mainDiag,Complex.ofReal_add,Complex.ofReal_mul];ring

theorem Cubic.second_fraction (h : Cubic η (second c)) (hq : ConstantCase b J q)
    (hz : Characteristic q η z) (hn : affine q (second c) z ≠ 0) (he : 0 < z.im) :
    ratioRow q η z (second c) (mainDiag q z (first c)) = fraction q (second c) z := by
  have hg := h.root hq hz
  have hs := (three_index h.dim).2.1
  rw [cubicPoly,three_finish h.dim _ _ (deleted_first _ _),deleted,ite_eq_left rfl,
    deleted,ite_eq_right hs.symm,zero_mul,sub_zero] at hg
  have ha := linear_term (second c) q z
  rw [outside,ite_eq_left rfl] at ha
  have hd : mainDiag q z (first c) ≠ 0 := im_ne (by simpa [mainDiag])
  rw [fraction,ratioRow,minorDiag,h.lag,crossGain,ite_eq_left rfl,Complex.ofReal_mul,
    eq_div_iff hn]
  field_simp
  rw [neg_mul] at hg
  linear_combination (linkGain q (second c):ℂ) * hg +
    mainDiag q z (first c) * mainDiag q z (second c) * ha

theorem Cubic.last_fraction (h : Cubic η (lastRow c)) (hq : ConstantCase b J q)
    (hz : Characteristic q η z) (hn : affine q (lastRow c) z ≠ 0)
    (he : ratioRow q η z (second c) (mainDiag q z (first c)) ≠ 0)
    (hz' : 0 < z.im) :
    ratioRow q η z (lastRow c) (ratioRow q η z (second c) (mainDiag q z (first c))) =
      fraction q (lastRow c) z := by
  let r := ratioRow q η z (second c) (mainDiag q z (first c))
  have hg := h.root hq hz
  have hs := (three_index h.dim).2.1
  have hd : mainDiag q z (first c) ≠ 0 := im_ne (by simpa [mainDiag])
  have hb : r * mainDiag q z (first c) =
      mainDiag q z (first c)*mainDiag q z (second c) - (linkGain q (second c):ℂ) := by
    unfold r
    rw [ratioRow,minor_other h.lag hs,sub_mul,div_mul_cancel₀ _ hd,mul_comm]
  rw [cubicPoly,three_finish h.dim _ _ (deleted_first _ _),deleted,ite_eq_right hs,
    deleted,ite_eq_left rfl,zero_mul,sub_zero,← sub_mul,← hb] at hg
  have ha := linear_term (lastRow c) q z
  rw [outside,ite_eq_right hs.symm] at ha
  change ratioRow q η z (lastRow c) r = _
  rw [fraction,ratioRow,minorDiag,h.lag,crossGain,ite_eq_right hs.symm,Complex.ofReal_zero,
    add_zero,eq_div_iff hn]
  have hr : r ≠ 0 := he
  field_simp
  rw [neg_mul] at hg
  linear_combination (linkGain q (lastRow c):ℂ) * hg + r * mainDiag q z (lastRow c) * ha

end Auto

end CyclicDelay
