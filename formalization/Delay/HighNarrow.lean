module

public import Delay.NarrowRadii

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

theorem Narrow.radius_close (h : Narrow η J) (hp : 0 < totalDelay η)
    (hv : VanishingGains b J Q) (hc : RadiusClass η J)
    (hz : Deep η Q Z) (hw : Deep η Q W)
    (he : ∀ᶠ n in along, (W n).re = (Z n).re)
    (hl : ∀ᶠ n in along, ‖Z n‖ ≤ ‖W n‖) :
    Tendsto (fun n => ‖W n‖-‖Z n‖) along (𝓝 0) := by
  obtain ⟨R,hR⟩ := h.estimates hp hv hc
  obtain ⟨a,ha,hf⟩ := h.power_positive hp hv hz
  apply radius_diff hf ha (hR Z hz) (hR W hw)
    (hz.nz.mono fun _ hn => norm_pos_iff.mpr hn) hl
  filter_upwards [he,hl,hz.nz] with n he hl hn
  simp only [anchor,stretch,norm_mul,exp_norm,he]
  exact radius_order (Real.exp_pos _).le (norm_pos_iff.mpr hn) hl (mpos _)

theorem Narrow.high (h : Narrow η J) (hp : 0 < totalDelay η)
    (hc : RadiusClass η J) (b : Bounds) : HighAnalysis b J η := by
  intro Q Z hv hz
  have hi := h.vertical hp hv hz
  have hg := h.negligible hp hv hz
  refine ⟨hi.positive,hg.seen hv hz hi,hg.local_eq hv hz,fun W hw he => ?_⟩
  apply (h.vertical hp hv hw).close hi he
  rcases along_or.mp (Eventually.of_forall fun n => le_total ‖Z n‖ ‖W n‖) with hl|hl
  · exact h.radius_close hp hv hc hz hw he hl
  simpa only [neg_sub,neg_zero] using
    (h.radius_close hp hv hc hw hz (he.mono fun _ h => h.symm) hl).neg

def FullThree (η : Arguments c) (J : Set (Link c)) :=
  c.m = 3 ∧ c.δ = -1 ∧ ∃ i, Admitted J i ∧ delay η i = totalDelay η

theorem mean_cases (h : MeanCondition η J) (hp : 0 < totalDelay η) :
    FullThree η J ∨ (Narrow η J ∧ RadiusClass η J) := by
  by_cases hg : FullThree η J
  · exact Or.inl hg
  have hh (i : Row c) (hi : Admitted J i) :
      delay η i ≤ unitDelay η ∨
        ((c.m = 2 ∨ (c.m = 4 ∧ c.δ = -1)) ∧ delay η i = 2*unitDelay η) := by
    obtain ⟨h₁,h₂⟩ := hi
    rcases h ⟨i,h₁⟩ h₂ with hs|⟨hm,he⟩|⟨hm,hd,he⟩
    · left
      have hu := (div_le_iff₀ hp).mp hs.2
      unfold unitDelay delay
      rwa [one_div,mul_comm,← div_eq_mul_inv] at hu
    · have hx : delay η i = totalDelay η := (div_eq_one_iff_eq hp.ne').mp he
      rcases hm with hm|⟨hm,hd⟩
      · right;refine ⟨Or.inl hm,?_⟩
        rw [hx,unitDelay,hm];norm_num;ring
      exact (hg ⟨hm,hd,i,⟨h₁,h₂⟩,hx⟩).elim
    right;refine ⟨Or.inr ⟨hm,hd⟩,?_⟩
    have hx : delay η i = 1/2 * totalDelay η := (div_eq_iff hp.ne').mp he
    rw [hx,unitDelay,hm];norm_num;ring
  right
  refine ⟨fun i hi => (hh i hi).imp_right And.right,?_⟩
  by_cases h' : Ordinary η J
  · exact Or.inl h'
  unfold Ordinary at h'
  push Not at h'
  obtain ⟨i,hi,he⟩ := h'
  exact Or.inr (((hh i hi).resolve_left he.not_ge).1)

end Auto

end CyclicDelay
