module

public import Delay.DeepRoot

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

theorem HighLaw.equal (h : HighLaw η Q Z) (hv : VanishingGains b J Q)
    (hp : 0 < totalDelay η) (hz : Deep η Q Z) (hw : Deep η Q W)
    (he : ∀ᶠ n in along, (W n).re = (Z n).re) :
    ∀ᶠ n in along, W n = Z n ∧ deriv (nearRoot (Q n) η (Z n)) 0 ≠ 0 := by
  have hs := separate_zero h.localEq hp (fun n => near_entire (hv.bounds n) η (Z n))
    (h.close W hw he)
    (by filter_upwards [hz.root] with n hn; simp [nearRoot,(scalar_root (hv.bounds n)).mp hn])
    (by filter_upwards [hw.root] with n hn; simp [nearRoot,(scalar_root (hv.bounds n)).mp hn])
  exact hs.mono fun n hn => ⟨sub_eq_zero.mp hn.1,hn.2⟩

theorem HighLaw.sole (h : HighLaw η Q Z) (hv : VanishingGains b J Q)
    (hp : 0 < totalDelay η) (hz : Deep η Q Z) :
    ∀ᶠ n in along, ∀ w, Characteristic (Q n) η w → w.re = (Z n).re → 0 ≤ w.im → w = Z n := by
  apply along_all
  intro W
  by_cases he : ∀ᶠ n in along, Characteristic (Q n) η (W n) ∧ (W n).re = (Z n).re ∧ 0 ≤ (W n).im
  · have hf := he.mono fun _ hn => hn.2.1
    have hw : Deep η Q W := ⟨hz.far.congr' (hf.mono fun _ h => h.symm),
      he.mono fun _ hn => hn.2.2,he.mono fun _ hn => hn.1⟩
    exact (h.equal hv hp hz hw hf).mono fun _ hn _ _ _ => hn.1
  exact (along_not.mp he).mono fun _ hn hw hf hg => (hn ⟨hw,hf,hg⟩).elim

theorem HighLaw.simple (h : HighLaw η Q Z) (hv : VanishingGains b J Q)
    (hp : 0 < totalDelay η) (hz : Deep η Q Z) :
    ∀ᶠ n in along, SimplePair (Q n) η (Z n) := by
  filter_upwards [h.nonreal,h.visible,h.sole hv hp hz,h.equal hv hp hz hz (Eventually.of_forall
    fun _ => rfl)] with n hn hs he hg
  refine ⟨hn.ne',fun w hw hf => ?_,fun u v hu ha ht =>
    hg.2 (ht.near_zero (hv.bounds n) hu ha), hs⟩
  rcases le_total 0 w.im with hl|hl
  · exact Or.inl (he w hw hf hl)
  have hh := he _ (reflect_root hw) hf (by simpa)
  exact Or.inr (by rw [← hh,starRingEnd_self_apply])

def HighAnalysis (b : Bounds) (J : Set (Link c)) (η : Arguments c) :=
  ∀ Q Z, VanishingGains b J Q → Deep η Q Z → HighLaw η Q Z

theorem high_uniform (h : HighAnalysis b J η) (hp : 0 < totalDelay η) :
    ∃ rate : ℝ, 0 < rate ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ q, ConstantCase b J q → Tiny J q ε → FarPairs q η rate := by
  by_contra! hh
  have hr (n : ℕ) : ∃ (q : Coeff c) (z : ℂ), ConstantCase b J q ∧ Tiny J q (small n) ∧
      z.re ≤ -(n+1:ℝ) ∧ 0 ≤ z.im ∧ Characteristic q η z ∧ ¬ SimplePair q η z := by
    obtain ⟨q,hq,ht,hz⟩ := hh (n+1:ℝ) (by positivity) (small n) (small_pos n)
    unfold FarPairs at hz
    push Not at hz
    obtain ⟨z,he,hg,hn⟩ := hz
    rcases le_total 0 z.im with hl|hl
    · exact ⟨q,z,hq,ht,he,hl,hg,hn⟩
    exact ⟨q,conj z,hq,ht,he,by simpa,reflect_root hg,
      fun h => hn (by simpa only [starRingEnd_self_apply] using h.reflect)⟩
  choose Q Z hb ht he hl hg hn using hr
  have hv : VanishingGains b J Q := ⟨hb,ht⟩
  have hz : Deep η Q Z := by
    refine ⟨tendsto_atBot.mpr fun B => ?_,Eventually.of_forall hl,Eventually.of_forall hg⟩
    filter_upwards [along_large (-B)] with n hn' using (he n).trans (by linarith)
  obtain ⟨n,hg⟩ := ((h Q Z hv hz).simple hv hp hz).exists
  exact hn n hg

end Auto

end CyclicDelay
