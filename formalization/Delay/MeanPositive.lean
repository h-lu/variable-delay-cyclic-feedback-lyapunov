module

public import Delay.FractionalStep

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

theorem Cubic.seen (h : Cubic η j) (hv : VanishingGains b J Q) (hz : Deep η Q Z)
    (hu : Vertical Z) : ∀ᶠ n in along, Seen (Q n) η (Z n) := by
  obtain ⟨a,ha,hh⟩ := hz.affine_positive hv j
  filter_upwards [hu.positive,hz.root,hh,fraction_pos hv hz hu j] with n he hr hl hg
  have hn := norm_pos_iff.mp (ha.trans_le hl)
  have hs := (three_index h.dim).2.1
  rcases h.index with hj|hj <;> subst j
  · rw [← h.second_fraction (hv.bounds n) hr hn he] at hg
    exact cubic_seen h.dim (hv.bounds n) he hg (real_step (hv.bounds n) he hg h.lag hs.symm)
  have h₀ : 0 < (mainDiag (Q n) (Z n) (first c)).im := by simpa [mainDiag]
  have h₁ := real_step (hv.bounds n) he h₀ h.lag hs
  rw [← h.last_fraction (hv.bounds n) hr hn (im_ne h₁) he] at hg
  exact cubic_seen h.dim (hv.bounds n) he h₁ hg

theorem Cubic.high (h : Cubic η j) (hp : 0 < totalDelay η) (b : Bounds) (J : Set (Link c)) :
    HighAnalysis b J η := by
  intro Q Z hv hz
  have hh := h.vertical hv hz hp
  exact ⟨hh.positive,h.seen hv hz hh,h.local_eq hv hz,fun _ hw he => h.close hv hz hp hw he⟩

theorem high_of_mean (b : Bounds) (hp : 0 < totalDelay η) (h : MeanCondition η J) :
    HighAnalysis b J η := by
  rcases mean_cases h hp with hf|⟨hn,hc⟩
  · obtain ⟨_,h⟩ := hf.cubic
    exact h.high hp b J
  exact hn.high hp hc b

theorem mean_positive (b : Bounds) (η : Arguments c) (J : Set (Link c))
    (hd : ∀ j, Static (lag η j)) (hpos : ∃ j, 0 < lag η j 0) :
    MeanCondition η J → ∃ ε : ℝ, 0 < ε ∧ ∀ q, ConstantCase b J q →
      (∀ j ∈ J, q.back j 0 ≤ ε) → MeanSuccess η q := by
  intro h
  have hp := total_pos hpos
  exact uniform_success b J hd hpos (high_uniform (high_of_mean b hp h) hp)
    (extinction_common b J hd hpos)

end Auto

end CyclicDelay
