module

public import Delay.MomentLimit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation Asymptotic Moment
variable {p : Parameters} {w : Design c p} {d : Trial c p} {k : ℕ}
  {η : Arguments c} {f : ℕ → Arguments c} {s t b a : ℝ} {x : Curve c} {φ : History c}

theorem rank_shift (η : Arguments c) (h : ℝ) (k : ℕ) : rankAt (η.shift h) k = rankAt η k := by
  have he : IdentityClocks (η.shift h) ↔ IdentityClocks η := by
    constructor
    · intro hg i v
      have ht := hg i (v-h)
      change η.read i (v-h+h)-h = v-h at ht
      rw [sub_add_cancel] at ht
      exact sub_left_inj.mp ht
    · intro hg i v
      change η.read i (v+h)-h = v
      rw [hg,add_sub_cancel_right]
  simp [rankAt,he]

theorem Asymptotic.ClockConvergence.rank (h : ClockConvergence f η) (k : ℕ) :
    ∀ᶠ j in along, rankAt η k ≤ rankAt (f j) k := by
  by_cases he : IdentityClocks η
  · refine Eventually.of_forall fun j => ?_
    rw [rankAt,ite_eq_left he,rankAt]
    split <;> omega
  have he' : ¬∀ i t, η.read i t = t := he
  push Not at he'
  obtain ⟨i,t,ht⟩ := he'
  filter_upwards [(h i).at_point t |>.eventually_ne ht] with n hn
  have hn' : ¬ IdentityClocks (f n) := fun hz => hn (hz i t)
  simp [rankAt,he,hn']

/-- A single coordinate witnesses the estimate, including when the nominal
type changes at a limit. -/
def Detected (η : Arguments c) (k : ℕ) (b t : ℝ) (φ : History c) :=
  ∃ j < rankAt η k, b * ‖φ‖ ≤ |power (rows η t φ) j|

theorem Detected.norm_bound (hh : Detected η k b t φ) :
    b*‖φ‖ ≤ ‖moments η k t φ‖ := by
  obtain ⟨j,hj,he⟩ := hh
  exact he.trans (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (moments η k t φ) ⟨j,hj⟩)

theorem Detected.mono (hh : Detected η k b t φ) (ha : a ≤ b) : Detected η k a t φ := by
  obtain ⟨j,hj,he⟩ := hh
  exact ⟨j,hj,(mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans he⟩

theorem Detected.original (ha : a ≠ 0) (hh : Detected (η.shift s) k b t (a • φ)) :
    Detected η k b (t+s) φ := by
  obtain ⟨j,hj,he⟩ := hh
  rw [rank_shift] at hj
  rw [power_shift,power_smul,abs_mul,norm_smul,Real.norm_eq_abs,mul_left_comm] at he
  exact ⟨j,hj,le_of_mul_le_mul_left he (abs_pos.mpr ha)⟩

namespace Design

variable (w)

def Detects (k : ℕ) (b : ℝ) :=
  ∀ (d : Trial c p) (δ : ℝ) (x : Curve c) (t : ℝ),
    d.ν ≤ b → 0 ≤ δ → δ ≤ b → NormalStart w δ k d x → t ∈ Icc 0 w.L →
      Detected d.η k b t (segment x t)

theorem detection (k : ℕ) : ∃ b > (0:ℝ), w.Detects k b := by
  by_contra! hn
  have bad (n : ℕ) : ∃ (d : Trial c p) (δ : ℝ) (x : Curve c) (t : ℝ), d.ν ≤ small n ∧
      0 ≤ δ ∧ δ ≤ small n ∧ NormalStart w δ k d x ∧ t ∈ Icc 0 w.L ∧
      ¬Detected d.η k (small n) t (segment x t) := by
    simpa only [Detects,not_forall,not_imp,exists_prop] using hn _ (small_pos n)
  choose d δ x t hν hd he hx ht hb using bad
  obtain ⟨η,y,h⟩ := from_start hx hd (tends_small hd he)
    (tends_small (fun n => (d n).budget) hν)
  obtain ⟨s,hs,hs'⟩ := compact_limit (u := t) isCompact_Icc (Eventually.of_forall ht)
  have hu := h.history hs' (Eventually.of_forall fun n => (ht n).1)
  have hp := h.limit.later h.starts h.active hs.1
  have hh := h.limit.equation (h.starts 0 s le_rfl hs.1)
  obtain ⟨j,hj,hp'⟩ := detects_history hp ((move_common hh).le.trans h.count0)
  have hl := (power_limit h.limit.clocks hs' hu j).abs
  have hz := small_zero.mul hu.norm
  rw [zero_mul] at hz
  obtain ⟨n,hr,hn⟩ := ((h.limit.clocks.rank k).and
    (hz.eventually_lt hl (abs_pos.mpr hp'))).exists
  exact hb n ⟨j,hj.trans_le hr,hn.le⟩

theorem detect_all : ∃ b > (0:ℝ), ∀ k ≤ w.P, w.Detects k b := by
  apply small_levels _ (fun k _ => w.detection k)
  intro k _ β a _ ha hh d δ x t hν hd he hx ht
  exact (hh d δ x t (hν.trans ha) hd (he.trans ha) hx ht).mono ha

end Design


end CyclicDelay
