module

public import Delay.GuardIndex

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Floquet

open Asymptotic Module End Sp
variable (f : Floquet c) {s t a ρ b r R : ℝ} {φ ψ : History c} {z : ℂ} {k : VectorKind}

variable {ν δ α : ℝ} {x y : Curve c} {ξ : Arguments c} {e : Signal c}
variable {ε : ℝ}
namespace Policy
variable {f} (w : f.Policy ε)

theorem record_entry (hn : ν ∈ Icc 0 w.δ) (hx : Entire (f.Run ν) x)
    (hh : ∀ u ≤ s, ‖segment x u‖ ≤ 2*‖segment x s‖)
    (he : ‖segment x s - f.P 1 s (segment x s)‖ ≤ 1/4*(2*‖segment x s‖)) :
    f.Guard ν 1 w.H s (segment x s) := by
  apply w.enter hn f.first_level
  · apply le_trans _ (mul_le_mul_of_nonneg_right (threshold_gt w.small.1).le (norm_nonneg _))
    linarith [norm_le_norm_sub_add (segment x s) (f.P 1 s (segment x s))]
  have hm : 2*f.J ≤ w.K := by
    rw [mul_comm,K]
    have hH := ((threshold_gt w.small.1).le.trans w.large)
    exact mul_le_mul_of_nonneg_left (hH.trans
      (le_mul_of_one_le_right w.Hpos.le w.one)) f.Jpos.le
  apply Relax _ w.tol.1.le
  have ha := Run.regular_past hx (w.unit hn) hh (le_refl s) (le_refl 0)
  intro θ ψ
  apply (ha.2 θ ψ).trans
  rw [add_zero,add_zero]
  calc
    _ = (2*f.J)*|θ.val-ψ.val| * ‖segment x s‖ := by ring
    _ ≤ _ := by gcongr

theorem past :
    ∃ b ∈ Ioc (0:ℝ) w.δ, ∀ ν ∈ Icc 0 b, PastFinite (f.Run ν) (w.index ν) := by
  obtain ⟨a,ha,h⟩ := f.past_approx (ε := 1/4) (by norm_num)
  refine ⟨min a w.δ,⟨lt_min ha.1 w.tol.1,min_le_right _ _⟩,fun ν hn x hx hb t => ?_⟩
  have hn' : ν ∈ Icc 0 w.δ := ⟨hn.1,hn.2.trans (min_le_right _ _)⟩
  by_cases hz : segment x t = 0
  · rw [hz]
    exact (w.le_number f.first_level (Guard.zero (w.unit hn') _ _ _)).trans_lt
      (ENat.natCast_lt_top _)
  obtain ⟨s,hs,hh⟩ := past_large hb hz
  have he := h ν ⟨hn.1,hn.2.trans (min_le_left _ _)⟩ _ _ _ hx hh
  exact (w.decrease hn' x s t (hx s t hs)).trans_lt
    ((w.le_number f.first_level (w.record_entry hn' hx hh he)).trans_lt
      (ENat.natCast_lt_top _))

theorem iterate_bound (hn : ν ∈ Icc 0 w.δ) (hr : r ∈ f.levels)
    (hx : f.Run ν x s t) (hg : f.Guard ν r w.H s (segment x s)) (n : ℕ)
    (ht : t-s ≤ n*c.r) :
    ‖segment x s‖ ≤ (w.H*w.L)^n * ‖segment x t‖ := by
  have hC : 1 ≤ w.H*w.L := one_le_mul_of_one_le_of_one_le
    (by linarith [threshold_gt w.small.1,w.large]) w.one
  have hp := zero_le_one.trans hC
  induction n generalizing s with
  | zero =>
    norm_num at ht
    rw [le_antisymm hx.le ht,pow_zero,one_mul]
  | succ n ih =>
    let u := min (s+c.r) t
    have hu : u ∈ Icc s t :=
      ⟨le_min (le_add_of_nonneg_right c.hr.le) hx.le,min_le_right _ _⟩
    have hh := hx.restrict le_rfl hu.1 hu.2
    have he := hg x u hh rfl s (left_mem_Icc.mpr hu.1)
      (by unfold u; linarith [min_le_left (s+c.r) t,c.hr])
    have hv : t-u ≤ n*c.r := by
      rw [Nat.cast_succ] at ht
      unfold u
      rcases min_choice (s+c.r) t with h|h
      · rw [h]; linarith
      rw [h,sub_self]
      exact mul_nonneg (by positivity) c.hr.le
    have hi := ih (hx.restrict hu.1 hu.2 le_rfl) (hg.flow (w.unit hn) hh) hv
    apply he.trans
    rw [pow_succ',mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((w.bound _ hr _ _).trans (mul_le_mul_of_nonneg_left hi (zero_le_one.trans w.one)))
      w.Hpos.le

def gain (B : ℝ) := ((w.H*w.L)^⌈B/c.r⌉₊)⁻¹

theorem gain_pos : PositiveGain w.gain := by
  have := w.Hpos
  have := one_pos.trans_le w.one
  intro B _
  unfold gain
  positivity

theorem lower (hn : ν ∈ Icc 0 w.δ) : LowerBound (f.Run ν) (w.index ν) w.gain := by
  intro B hB x s h hh hx hi
  obtain ⟨r,hr,hg,_⟩ := w.spec hi
  have hle := (div_le_iff₀ c.hr).mp (Nat.le_ceil (B/c.r))
  have := w.Hpos
  have := one_pos.trans_le w.one
  unfold gain
  rw [inv_mul_le_iff₀ (by positivity)]
  exact w.iterate_bound hn hr hx hg _ (by linarith [hh.2])

end Policy
end Floquet


end CyclicDelay
