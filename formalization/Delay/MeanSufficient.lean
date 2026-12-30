module

public import Delay.InfiniteModes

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


theorem success (hq : ConstantCase b J q) (hd : ∀ j, Static (lag η j))
    (hp : ∃ j, 0 < lag η j 0) (hu : Represents (Solves (rhs q η)) U)
    (hi : ∀ T, ∀ ht : 0 < T, Nonempty ((fixedFlow hq hd hu ht).InitialRanks rate))
    (hh : FarPairs q η rate) (hz : ZeroFrom q η) : MeanSuccess η q := by
  refine ⟨U,hu,fun T ht => ?_,?_⟩
  · let f := fixedFlow hq hd hu ht
    have hs : f.Stationary := fixed_stationary _ _ _ _
    obtain ⟨d⟩ := hi T ht
    have hh' : AllGaps f.baseM := d.gaps (hs.infinite_modes hz hq hp) (hs.pairs hq hh)
    rw [f.at_period] at hh'
    exact ⟨_,complexifies_extension _,hh'⟩
  let f := fixedFlow hq hd hu c.hr
  have hs : f.Stationary := fixed_stationary _ _ _ _
  obtain ⟨d⟩ := hi c.r c.hr
  exact f.all_histories hs (hs.infinite_modes hz hq hp) (hs.extinct hz le_rfl)
    (d.detects (hs.pairs hq hh))

theorem uniform_success (b : Bounds) (J : Set (Link c))
    (hd : ∀ j, Static (lag η j)) (hp : ∃ j, 0 < lag η j 0)
    (hh : ∃ rate : ℝ, 0 < rate ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ q, ConstantCase b J q → Tiny J q ε → FarPairs q η rate)
    (hz : ∃ ε : ℝ, 0 < ε ∧ ∀ q, ConstantCase b J q → Tiny J q ε → ZeroFrom q η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q, ConstantCase b J q →
      (∀ j ∈ J, q.back j 0 ≤ ε) → MeanSuccess η q := by
  obtain ⟨rate,hr,e,he,hh⟩ := hh
  obtain ⟨d,hd',hz⟩ := hz
  obtain ⟨a,ha,hk⟩ := initial_common b J hd hp hr
  refine ⟨min a (min d e),lt_min ha (lt_min hd' he),fun q hq ht => ?_⟩
  obtain ⟨U,hu,hi⟩ := hk q hq fun j hj => (le_min_iff.mp (ht j hj)).1
  have hs := fun j hj => le_min_iff.mp (le_min_iff.mp (ht j hj)).2
  exact success hq hd hp hu hi (hh q hq fun j hj => (hs j hj).2)
    (hz q hq fun j hj => (hs j hj).1)

end Auto

end CyclicDelay
