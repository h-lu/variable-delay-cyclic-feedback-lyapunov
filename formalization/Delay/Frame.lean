module

public import Delay.Witness

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation

/-- A lower bound witnessed on the active intervals, in physical times. -/
def Reaches (η : Arguments c) (x : Curve c) (t C : ℝ) :=
  ∃ i u, u ∈ Icc (η.read i t) t ∧ C ≤ |x u i|

/-- The active lower bound, evaluated directly on one history. -/
def Visible (η : Arguments c) (t : ℝ) (φ : History c) (C : ℝ) :=
  Reaches η (extendHistory t φ) t C

variable {η : Arguments c} {x : Curve c} {s C : ℝ}

theorem extendHistory_at (φ : History c) (s : ℝ) : segment (extendHistory s φ) s = φ := by
  apply ContinuousMap.ext
  intro θ
  change Picard.heldHistory s φ (s+θ.val) = φ θ
  rw [Picard.heldHistory,add_sub_cancel_left,projIcc_of_mem _ θ.property]

theorem visible_segment (η : Arguments c) (x : Curve c) (s C : ℝ) :
    Visible η s (segment x s) C ↔ Reaches η x s C := by
  have he (i : Row c) (u : ℝ) (hu : u ∈ Icc (η.read i s) s) :
      extendHistory s (segment x s) u = x u :=
    extendHistory_segment x s ⟨by linarith [hu.1,(η.band i s).1],hu.2⟩
  exact ⟨fun ⟨i,u,hu,hh⟩ => ⟨i,u,hu,by rwa [he i u hu] at hh⟩,
    fun ⟨i,u,hu,hh⟩ => ⟨i,u,hu,by rwa [he i u hu]⟩⟩

theorem Reaches.active (h : Reaches η x s C) (hp : 0 < C) : Active η x s := by
  obtain ⟨i,u,hu,hh⟩ := h
  exact active_iff.mpr ⟨i,u,hu,abs_pos.mp (hp.trans_le hh)⟩

theorem not_reaches (h : ¬Reaches η x s C) : ActiveBound η x s C :=
  fun i u hu => (not_le.mp fun he => h ⟨i,u,hu,he⟩).le

namespace Asymptotic

/-- One common cut in each of the varying equations, with moving terminal time. -/
structure Frame (f : ℕ → Arguments c) (x : ℕ → Curve c) (t : ℕ → ℝ)
    (η : Arguments c) (y : Curve c) (s : ℝ) : Prop where
  time : Tendsto t along (𝓝 s)
  read : ∀ i, Tendsto (fun n => (f n).read i (t n)) along (𝓝 (η.read i s))
  path : Paths x y

variable {f : ℕ → Arguments c} {x : ℕ → Curve c} {t u ρ : ℕ → ℝ}
  {y : Curve c} {i : Row c} {v : ℝ} {φ : ℕ → History c} {ψ : History c}

theorem frame_history (hc : ClockConvergence f η) (ht : Tendsto t along (𝓝 s))
    (hφ : Tendsto φ along (𝓝 ψ)) :
    Frame f (fun n => extendHistory (t n) (φ n)) t η (extendHistory s ψ) s := by
  refine ⟨ht,fun i => hc i ht,?_⟩
  intro v u hu
  exact hφ.eval (continuous_projIcc.continuousAt.tendsto.comp (hu.sub ht))

namespace Frame
variable (h : Frame f x t η y s)
include h

theorem norm : Tendsto (fun n => ‖segment (x n) (t n)‖) along (𝓝 ‖segment y s‖) :=
  (h.path.history h.time).norm

theorem limit_time (hu : ∀ᶠ n in along, u n ∈ Icc ((f n).read i (t n)) (t n)) :
    ∃ v ∈ Icc (η.read i s) s, Tendsto u along (𝓝 v) := by
  obtain ⟨v,_,hv⟩ := compact_limit (u := u)
    (isCompact_Icc (a := η.read i s-1) (b := s+1)) (by
      filter_upwards [hu,(h.read i).eventually_const_lt (sub_lt_self _ one_pos),
        h.time.eventually_lt_const (lt_add_one _)] with n hn hl hr
      exact ⟨hl.le.trans hn.1,hn.2.trans hr.le⟩)
  exact ⟨v,⟨le_of_tendsto_of_tendsto (h.read i) hv (hu.mono fun _ hn => hn.1),
    le_of_tendsto_of_tendsto hv h.time (hu.mono fun _ hn => hn.2)⟩,hv⟩

theorem lower (hρ : Tendsto ρ along (𝓝 C))
    (hh : ∀ᶠ n in along, Reaches (f n) (x n) (t n) (ρ n)) : Reaches η y s C := by
  obtain ⟨i,hi⟩ := along_exists.mp hh
  obtain ⟨u,hu⟩ := along_choice hi
  obtain ⟨v,hv,hv'⟩ := h.limit_time (i := i) (u := u) (hu.mono fun _ hn => hn.1)
  exact ⟨i,v,hv,le_of_tendsto_of_tendsto hρ (h.path.row i hv').abs (hu.mono fun _ hn => hn.2)⟩

theorem clamp (hv : v ∈ Icc (η.read i s) s) :
    Tendsto (fun n => min (t n) (max ((f n).read i (t n)) v)) along (𝓝 v) := by
  have hh := h.time.min ((h.read i).max (tendsto_const_nhds (x := v)))
  rwa [max_eq_right hv.1,min_eq_right hv.2] at hh

theorem upper {D : ℝ} (hρ : Tendsto ρ along (𝓝 C)) (hD : C < D)
    (hh : Reaches η y s D) : ∀ᶠ n in along, Reaches (f n) (x n) (t n) (ρ n) := by
  obtain ⟨i,v,hv,hv'⟩ := hh
  filter_upwards [hρ.eventually_lt (h.path.row i (h.clamp hv)).abs (hD.trans_le hv')] with n hn
  exact ⟨i,_,⟨le_min (sub_nonpos.mp ((f n).band i _).2) (le_max_left _ _),min_le_left _ _⟩,hn.le⟩

end Frame
end Asymptotic

end CyclicDelay
