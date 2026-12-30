module

public import Delay.FixedCoefficients

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

variable {q : Coeff c} {η : Arguments c} {b : Bounds} {J : Set (Link c)}
  {ε rate T : ℝ} {U : Operators c} {z w : ℂ}


def fixedFlow (h : ConstantCase b J q) (hd : ∀ j, Static (lag η j))
    (hu : Represents (Solves (rhs q η)) U) (ht : 0 < T) : Floquet c :=
  ⟨q,η,T,ht,b,h.2.1,h.1.periodic hd T,U,hu⟩

theorem fixed_stationary (h : ConstantCase b J q) (hd : ∀ j, Static (lag η j))
    (hu : Represents (Solves (rhs q η)) U) (ht : 0 < T) : (fixedFlow h hd hu ht).Stationary :=
  h.1.periodic hd

theorem zero_feedback (c : Cycle) :
    LinearError (0 : Feedback c) (fun _ => 0) := by
  intro i
  refine ⟨fun _ => aemeasurable_const,ae_of_all _ (fun _ => ?_)⟩
  exact (norm_zero (E := History c →L[ℝ] ℝ)).le

theorem solves_zero_error (q : Coeff c) (η : Arguments c) :
    LinearSolutions q η 0 = Solves (rhs q η) := by
  unfold LinearSolutions
  congr 1
  funext t φ i
  exact add_zero _

/-- Arbitrarily deep finite control from theorem C. The tolerance is chosen
after the decay rate, before the equation and before any sampling period. -/
theorem initial_common (b : Bounds) (J : Set (Link c))
    (hd : ∀ j, Static (lag η j)) (hp : ∃ j, 0 < lag η j 0) (hr : 0 < rate) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q, ∀ h : ConstantCase b J q, Tiny J q ε →
      ∃ U, ∃ hu : Represents (Solves (rhs q η)) U, ∀ T, ∀ ht : 0 < T,
        Nonempty ((fixedFlow h hd hu ht).InitialRanks rate) := by
  obtain ⟨i,hi⟩ := hp
  let p := constantPars b _ _ hi hr
  obtain ⟨⟨k,w,hk⟩,hh⟩ := splitting c p
  obtain ⟨L,α,hL,ha,hs⟩ := hh k w hk
  refine ⟨k.ν₀/c.r,div_pos hk.1.1 c.hr,fun q h ht => ?_⟩
  let d := constantData η q k.ν₀
  have had : Admissible p k.ν₀ d := constant_admissible hd hi hr hk.1.1 h ht
  obtain ⟨V,hv⟩ := hk.2 d had
  have hstat : Static V := hv.1.2.2.2.1.1 ⟨hd,h.1.2,fun _ _ => rfl⟩
  have hper : Permitted p d q η :=
    ⟨h.2.1,fun _ => ae_of_all _ (fun _ => le_rfl),fun j =>
      ⟨(static_clocks hd).measurable _,fun _ => by simpa [d,constantData] using hk.1.1.le⟩⟩
  have hsp := hs _ had V hv q η hper 0 (zero_feedback _)
  rw [solves_zero_error] at hsp
  obtain ⟨U,E,F,hU,hf,hb⟩ := hsp
  exact ⟨U,hU,fun T hT => (fixedFlow h hd hU hT).initial_ranks (fixed_stationary _ _ _ _)
    (nonidentity ⟨i,hi⟩) (w := w) (d := d) hk.1 rfl hstat hL ha E F hf hb⟩

end CyclicDelay
