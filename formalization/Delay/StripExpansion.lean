module

public import Delay.Tangential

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

theorem tangential_finish {S : ℕ → ℝ} {A B D E : ℕ → Row c → ℂ}
    (ha : ∀ i, Tangential S (fun n => A n i) (fun n => D n i) z)
    (hb : ∀ i, Tangential S (fun n => B n i) (fun n => E n i) 0) :
    Tangential S (fun n => finish (A n) (B n)) (fun n => finish (D n) (E n)) (z^c.m) := by
  let g : Row c → ℂ := fun _ => z
  have hg (i : Row c) : Tangential S (fun n => conti (A n) (B n) i)
      (fun n => conti (D n) (E n) i) (conti g 0 i) := by
    induction i using rows with
    | h₀ =>
      simp only [conti_first]
      exact Tangential.self _ tendsto_const_nhds
    | h i hi hp he =>
      simp only [conti_next _ _ hi,stepC,Pi.zero_apply,zero_mul,sub_zero]
      have hs := (hb i).mul he
      rw [zero_mul] at hs
      exact ((ha i).mul hp).sub_zero hs
  rw [show z^c.m = z * conti g 0 (lastRow c) by
    rw [← constant_finish c,finish,stepC,Pi.zero_apply,zero_mul,sub_zero]]
  have hh := (hb (lastRow c)).mul (hg (previous (lastRow c)))
  rw [zero_mul] at hh
  exact ((ha (lastRow c)).mul (hg (lastRow c))).sub_zero hh

def retained (q : Coeff c) (η : Arguments c) (i : Row c) :=
  if delay η i = 2*unitDelay η then linkGain q i else 0

theorem VanishingGains.retained_limit (hv : VanishingGains b J Q) (η : Arguments c) (i : Row c) :
    Tendsto (fun n => retained (Q n) η i) along (𝓝 0) := by
  by_cases he : delay η i = 2*unitDelay η
  · simpa only [retained,ite_eq_left he] using hv.gain i
  simp only [retained,ite_eq_right he];exact tendsto_const_nhds

theorem scaled_stretch (hv : Vertical Z) (hz : Deep η Q Z)
    (he : Tendsto (fun n => anchor η (Z n)) along (𝓝 z)) :
    Tendsto (fun n => (‖Z n‖:ℂ)*stretch η (Z n)) along (𝓝 (-Complex.I*z)) := by
  apply (hv.reverse.mul he).congr'
  filter_upwards [hz.nz] with n hn
  rw [anchor,← mul_assoc,div_mul_cancel₀ _ hn]

namespace Narrow

variable (h : Narrow η J) (hp : 0 < totalDelay η) (hv : VanishingGains b J Q)
    (hz : Deep η Q Z) (he : Tendsto (fun n => anchor η (Z n)) along (𝓝 z))
include h hp hv hz he

theorem diagonal (i : Row c) : Tangential (fun n => ‖Z n‖)
    (fun n => locA (Q n) η (Z n) i) (fun n => anchor η (Z n)) z := by
  obtain ⟨a,ha⟩ := hv.diagonal i
  have hs := scaled_stretch (h.vertical hp hv hz) hz he
  refine ⟨by simpa only [locA,sub_zero] using he.sub (hz.shift_vanish hp hv i),he,a,?_⟩
  have hl := (ha.ofReal.mul hs).neg
  rw [show -((a:ℂ)*(-Complex.I*z)) = ↑a*Complex.I*z by ring] at hl
  exact hl.congr fun n => by rw [locA];ring

theorem minor (i : Row c) : Tangential (fun n => ‖Z n‖)
    (fun n => locB (Q n) η (Z n) i) (fun n => (retained (Q n) η i:ℂ)) 0 := by
  refine ⟨h.locB_zero hp hv hz i,by simpa using (hv.retained_limit η i).ofReal,0,?_⟩
  rw [mul_zero]
  by_cases hd : delay η i = 2*unitDelay η
  · simp only [locB,retained,hd,ite_true,sub_self,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
    exact tendsto_const_nhds
  by_cases hi : Admitted J i
  · have hle := (h i hi).resolve_right hd
    have hs := scaled_stretch (h.vertical hp hv hz) hz he
    have hg := (hv.gain i).ofReal.mul hs
    rw [Complex.ofReal_zero,zero_mul] at hg
    simp only [retained,ite_eq_right hd,Complex.ofReal_zero,sub_zero]
    apply squeeze_zero_norm' _ (show Tendsto _ along (𝓝 0) by
      have hh := hg.norm; rw [norm_zero] at hh;exact hh)
    filter_upwards [hz.far.eventually (eventually_le_atBot (0:ℝ))] with n hn
    simp only [locB,stretch,norm_mul,exp_norm]
    rw [mul_left_comm]
    gcongr _ * (_ * Real.exp ?_)
    nlinarith
  simp only [retained,ite_eq_right hd,locB,
    hv.unlisted (i := i) (fun hh he => hi ⟨hh,he⟩),Complex.ofReal_zero,zero_mul,sub_self,mul_zero]
  exact tendsto_const_nhds

end Narrow
end Auto

end CyclicDelay
