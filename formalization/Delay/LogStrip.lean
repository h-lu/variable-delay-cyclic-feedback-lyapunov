module

public import Delay.DeepLimits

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

def unitDelay (η : Arguments c) := totalDelay η / (c.m:ℝ)
def stretch (η : Arguments c) (z : ℂ) := Complex.exp (z * unitDelay η)
def anchor (η : Arguments c) (z : ℂ) := z * stretch η z
def locA (q : Coeff c) (η : Arguments c) (z : ℂ) (i : Row c) :=
  anchor η z - (q.a i 0:ℂ) * stretch η z
def locB (q : Coeff c) (η : Arguments c) (z : ℂ) (i : Row c) :=
  (linkGain q i:ℂ)*Complex.exp (z*((2*unitDelay η - delay η i : ℝ):ℂ))

def Admitted (J : Set (Link c)) (i : Row c) := ∃ h : i.val ≠ 0, (⟨i,h⟩ : Link c) ∈ J

def Narrow (η : Arguments c) (J : Set (Link c)) :=
  ∀ i, Admitted J i → delay η i ≤ unitDelay η ∨ delay η i = 2*unitDelay η

theorem mpos (c : Cycle) : 0 < c.m := by have := c.hm;omega

theorem unit_pos (hp : 0 < totalDelay η) : 0 < unitDelay η :=
  div_pos hp (by exact_mod_cast mpos c)

theorem stretch_power (η : Arguments c) (z : ℂ) :
    stretch η z ^ c.m = Complex.exp (z*totalDelay η) := by
  rw [stretch,← Complex.exp_nat_mul,unitDelay,Complex.ofReal_div,Complex.ofReal_natCast]
  congr 1
  have hm : (c.m:ℂ) ≠ 0 := by exact_mod_cast (mpos c).ne'
  field_simp

theorem locB_eq (q : Coeff c) (η : Arguments c) (z : ℂ) (i : Row c) :
    locB q η z i = stretch η z * stretch η z * minorDiag q η z i := by
  rw [locB,minorDiag,stretch,← Complex.exp_add,mul_left_comm,← Complex.exp_add,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring_nf

theorem strip_identity (q : Coeff c) (η : Arguments c) (z : ℂ) :
    finish (locA q η z) (locB q η z) =
      stretch η z ^ c.m * finish (mainDiag q z) (minorDiag q η z) := by
  have ha (i : Row c) : locA q η z i = stretch η z * mainDiag q z i := by
    rw [locA,anchor,mainDiag];ring
  rw [scaled_finish (D := fun _ => stretch η z) ha (locB_eq _ _ _) (minor_zero _ _ _)]
  simp [Row]

theorem Deep.strip_eq (h : Deep η Q Z) (hv : VanishingGains b J Q) :
    ∀ᶠ n in along, finish (locA (Q n) η (Z n)) (locB (Q n) η (Z n)) =
      (fullGain (Q n):ℂ) := by
  filter_upwards [h.scalar hv] with n hn
  rw [strip_identity,hn,closing,stretch_power,mul_left_comm,← Complex.exp_add,
    neg_mul,add_neg_cancel,Complex.exp_zero,mul_one]

theorem Narrow.locB_zero (h : Narrow η J) (hp : 0 < totalDelay η)
    (hv : VanishingGains b J Q) (hz : Deep η Q Z) (i : Row c) :
    Tendsto (fun n => locB (Q n) η (Z n) i) along (𝓝 0) := by
  by_cases ha : Admitted J i
  · have he : delay η i ≤ 2*unitDelay η :=
      (h _ ha).elim (fun h' => by linarith [unit_pos hp]) Eq.le
    have hg : Tendsto (fun n => (linkGain (Q n) i:ℂ)) along (𝓝 0) := by
      simpa using (hv.gain i).ofReal
    rcases he.eq_or_lt with he|he
    · simpa only [locB,he,sub_self,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
        using hg
    simpa only [locB,zero_mul] using hg.mul (hz.exp_small (sub_pos.mpr he))
  have hh (n) := hv.unlisted (i := i) (fun hn hh => ha ⟨hn,hh⟩) n
  simp only [locB,hh,Complex.ofReal_zero,zero_mul]
  exact tendsto_const_nhds

theorem Deep.shift_vanish (hz : Deep η Q Z) (hp : 0 < totalDelay η)
    (hv : VanishingGains b J Q) (i : Row c) :
    Tendsto (fun n => ((Q n).a i 0:ℂ)*stretch η (Z n)) along (𝓝 0) := by
  obtain ⟨_,h⟩ := hv.diagonal i
  simpa only [stretch,mul_zero] using h.ofReal.mul (hz.exp_small (unit_pos hp))

end Auto

end CyclicDelay
