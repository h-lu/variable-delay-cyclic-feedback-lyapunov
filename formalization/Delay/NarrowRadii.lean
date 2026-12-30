module

public import Delay.RadiusExpansion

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

def Ordinary (η : Arguments c) (J : Set (Link c)) :=
  ∀ i, Admitted J i → delay η i ≤ unitDelay η

def RadiusClass (η : Arguments c) (J : Set (Link c)) :=
  Ordinary η J ∨ c.m = 2 ∨ (c.m = 4 ∧ c.δ = -1)

theorem Ordinary.no_minor (h : Ordinary η J) (hp : 0 < totalDelay η)
    (hq : ConstantCase b J q) : frozenMinor q η = 0 := by
  funext i
  by_cases hi : i.val = 0
  · rw [show i = first c from Fin.ext hi,frozen_first];rfl
  by_cases ha : (⟨i,hi⟩ : Link c) ∈ J
  · have hh := h i ⟨hi,ha⟩
    have he : delay η i ≠ 2*unitDelay η := by linarith [unit_pos hp]
    simp [frozenMinor,retained,he]
  simp [frozenMinor,retained,linkGain,reverse,backCoeff,hi,hq.off ha]

theorem Narrow.principal (h : Narrow η J) (hp : 0 < totalDelay η)
    (hv : VanishingGains b J Q) (hz : Deep η Q Z)
    (he : Tendsto (fun n => anchor η (Z n)) along (𝓝 z)) :
    Tangential (fun n => ‖Z n‖) (fun n => (fullGain (Q n):ℂ))
      (fun n => Auto.principal (Q n) η (anchor η (Z n))) (z^c.m) := by
  have hh := tangential_finish (A := fun n => locA (Q n) η (Z n))
    (B := fun n => locB (Q n) η (Z n)) (D := fun n _ => anchor η (Z n))
    (E := fun n => frozenMinor (Q n) η) (h.diagonal hp hv hz he) (h.minor hp hv hz he)
  exact hh.congr (hz.strip_eq hv) (Eventually.of_forall fun _ => rfl)

theorem Narrow.estimates (h : Narrow η J) (hp : 0 < totalDelay η)
    (hv : VanishingGains b J Q) (hc : RadiusClass η J) :
    ∃ R : ℕ → ℝ, ∀ Z, Deep η Q Z → RadiusEstimate η Z R := by
  obtain ⟨B,hB,hg⟩ := hv.full
  rcases hc with ho|hm|⟨hm,hd⟩
  · refine ⟨fun n => |fullGain (Q n)|,fun Z hz => ?_⟩
    obtain ⟨w,hw⟩ := h.anchor_limit hp hv hz
    have he := h.anchor_power hp hv hz hw hg
    have hh := h.principal hp hv hz hw
    rw [he] at hh
    apply radius_estimate hB
    exact hh.congr EventuallyEq.rfl (Eventually.of_forall fun n => by
      simp only [Auto.principal,ho.no_minor hp (hv.bounds n),constant_finish])
  · refine ⟨fun n => |fullGain (Q n) + retained (Q n) η (lastRow c)|,fun Z hz => ?_⟩
    obtain ⟨w,hw⟩ := h.anchor_limit hp hv hz
    have he := h.anchor_power hp hv hz hw hg
    have hh := h.principal hp hv hz hw
    rw [he] at hh
    simp only [two_principal hm] at hh
    apply radius_estimate hB
    simp only [Complex.ofReal_add]
    exact hh.shift (by simpa using (hv.retained_limit η (lastRow c)).ofReal)
  refine ⟨fun n => doubleMinor (Q n) η - fullGain (Q n),fun Z hz => ?_⟩
  obtain ⟨w,hw⟩ := h.anchor_limit hp hv hz
  have he := h.anchor_power hp hv hz hw hg
  have hh := h.principal hp hv hz hw
  rw [he] at hh
  obtain ⟨D,hD,hd'⟩ := hv.size
  have hn : B < 0 := by
    have ht : B = c.δ*D := tendsto_nhds_unique hg (hd'.const_mul c.δ)
    rw [ht,hd,neg_one_mul];exact neg_lt_zero.mpr hD
  exact four_estimate hm hn hv hw he hh

theorem Narrow.power_positive (h : Narrow η J) (hp : 0 < totalDelay η)
    (hv : VanishingGains b J Q) (hz : Deep η Q Z) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun n => ‖anchor η (Z n)‖^c.m) along (𝓝 a) := by
  obtain ⟨w,hw⟩ := h.anchor_limit hp hv hz
  obtain ⟨a,ha,hg⟩ := hv.full
  have he := h.anchor_power hp hv hz hw hg
  have hn : w ≠ 0 := by
    intro he'
    rw [he',zero_pow (mpos c).ne'] at he
    exact Complex.ofReal_ne_zero.mpr ha he.symm
  exact ⟨_,pow_pos (norm_pos_iff.mpr hn) _,hw.norm.pow _⟩

end Auto

end CyclicDelay
