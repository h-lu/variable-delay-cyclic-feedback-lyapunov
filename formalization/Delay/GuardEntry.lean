module

public import Delay.GuardPolicy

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
variable {H B D ε L : ℝ}
namespace Policy
variable {f} (w : f.Policy ε)

def K := f.J*(w.H*w.L)
def length := c.r+w.D

theorem Hpos : 0 < w.H :=
  ((by norm_num : (0:ℝ) < 2).trans (threshold_gt w.small.1)).trans_le w.large

theorem Dpos : 0 < w.D := by linarith [w.long,c.hr]
theorem length_pos : 0 < w.length := add_pos c.hr w.Dpos

theorem unit (hn : ν ∈ Icc 0 w.δ) : ν ∈ Icc 0 1 := ⟨hn.1,hn.2.trans w.tol.2⟩

theorem bridge_end (hn : ν ∈ Icc 0 w.δ) (hr : r ∈ f.levels)
    (hx : f.Run ν x s t) (ht : t = s+w.D)
    (hi : ‖segment x s‖ ≤ threshold ε*‖f.P r s (segment x s)‖)
    (hl : Relaxed (segment x s) w.K w.δ) :
    ‖segment x t‖ ≤ threshold ε*‖f.P r t (segment x t)‖ ∧ Relaxed (segment x t) w.K w.δ := by
  have he := w.ret r hr _ hn _ _ _ hx ht (hi.trans
    (mul_le_mul_of_nonneg_right w.large (norm_nonneg _))) hl
  refine ⟨(he.bound w.small.2).trans
    (mul_le_mul_of_nonneg_right (threshold_gt w.small.1).le (norm_nonneg _)),?_⟩
  exact Relax (f.regular_bound hx (w.unit hn) (by linarith [w.long,c.hr]) w.Hpos.le
    (w.bound _ hr _ _) (w.bridge r hr _ hn _ _ _ hx (by linarith [w.Dpos]) hi hl))
    w.tol.1.le

theorem chain (hn : ν ∈ Icc 0 w.δ) (hr : r ∈ f.levels)
    (hx : f.Run ν x s t) (hi : ‖segment x s‖ ≤ threshold ε*‖f.P r s (segment x s)‖)
    (hl : Relaxed (segment x s) w.K w.δ)
    (u : ℝ) (hu : u ∈ Icc s t) (htu : t-u < 2*c.r) :
    ‖segment x u‖ ≤ w.H*‖f.P r t (segment x t)‖ := by
  obtain ⟨n,hn'⟩ := exists_nat_gt ((t-s)/w.D)
  have hh := (div_lt_iff₀ w.Dpos).mp hn'
  clear hn'
  induction n generalizing s with
  | zero => simp at hh; linarith [hx.le]
  | succ n ih =>
    by_cases h : t-s ≤ 2*w.D
    · exact w.bridge _ hr _ hn _ _ _ hx h hi hl _ hu htu
    rw [Nat.cast_succ] at hh
    have hs : s ≤ s+w.D := le_add_of_nonneg_right w.Dpos.le
    have ht : s+w.D ≤ t := by linarith [w.Dpos]
    obtain ⟨hp,hk⟩ := w.bridge_end hn hr (hx.restrict le_rfl hs ht) rfl hi hl
    exact ih (hx.restrict hs ht le_rfl) hp hk ⟨by linarith [w.long],hu.2⟩ (by linarith)

theorem enter (hn : ν ∈ Icc 0 w.δ) (hr : r ∈ f.levels)
    (hi : ‖φ‖ ≤ threshold ε*‖f.P r s φ‖) (hl : Relaxed φ w.K w.δ) :
    f.Guard ν r w.H s φ := by
  intro x t hx hφ
  subst φ
  exact w.chain hn hr hx hi hl

theorem inside (hn : ν ∈ Icc 0 w.δ) (hr : r ∈ f.levels)
    (hi : ‖φ‖ < threshold ε*‖f.P r s φ‖) (hl : Relaxed φ w.K 0) :
    ∀ᶠ z in 𝓝 (s,φ), f.Guard ν r w.H z.1 z.2 := by
  have hφ : φ ≠ 0 := by rintro rfl; simp at hi
  apply neighborhood
  intro Z hZ
  have he := f.jointP (level_pos hr) hZ.fst_nhds hZ.snd_nhds
  filter_upwards [hZ.snd_nhds.norm.eventually_lt (he.norm.const_mul _) hi,
    hl.persist hZ.snd_nhds hφ le_rfl w.tol.1] with n ha hb
  exact w.enter hn hr ha.le hb

theorem smooth (hn : ν ∈ Icc 0 w.δ) (hr : r ∈ f.levels)
    (hx : f.Run ν x s t) (ht : s+c.r ≤ t)
    (hg : f.Guard ν r w.H s (segment x s)) :
    Relaxed (segment x t) w.K 0 :=
  f.regular_bound hx (w.unit hn) ht w.Hpos.le (w.bound _ hr _ _) (hg _ _ hx rfl)

theorem land (hn : ν ∈ Icc 0 w.δ) (hr : r ∈ f.levels)
    (hx : f.Run ν x (t-w.length) t)
    (hg : f.Guard ν r w.H (t-w.length) (segment x (t-w.length))) :
    f.Near r ε t (segment x t) ∧ Relaxed (segment x t) w.K 0 := by
  have hs : t-w.length ≤ t-w.D := by unfold length; linarith [c.hr]
  have ht : t-w.D ≤ t := sub_le_self _ w.Dpos.le
  have h₁ := hx.restrict le_rfl hs ht
  refine ⟨w.ret r hr _ hn _ _ _ (hx.restrict hs ht le_rfl) (sub_add_cancel t w.D).symm
    ((hg.flow (w.unit hn) h₁).now hn.1) (Relax ?_ w.tol.1.le),
    w.smooth hn hr hx (by unfold length; linarith [w.Dpos]) hg⟩
  exact w.smooth hn hr h₁ (by unfold length; linarith) hg

end Policy
end Floquet


end CyclicDelay
