module

public import Delay.Tolerances

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation Asymptotic

variable {p : Parameters} {w : Design c p} {r : Tolerances w}
  {d : Trial c p} {s t a B : ℝ} {x : Curve c} {k n : ℕ}

theorem Forward.later {F : Law c} (hx : Forward (Solves F) x s) (ht : s ≤ t) :
    Forward (Solves F) x t := fun _ h => (hx _ (ht.trans h)).restrict ht h le_rfl

structure Base (r : Tolerances w) (d : Trial c p) (x : Curve c) (k : ℕ) (s : ℝ) : Prop where
  size : d.ν ≤ r.ν
  level : k ≤ w.P
  go : Forward d.run x s
  wide : w.Wide d.η r.ρ k s (segment x s)
  live : segment x s ≠ 0

namespace Base

theorem next_time (h : Base r d x k s) :
    ∃ u ∈ Icc (s+w.B) (s+w.L), Base r d x k u ∧
      w.Tight d.η (cost d) k u (segment x u) := by
  obtain ⟨u,hu,he,ht⟩ := (r.reset h.size h.level h.go h.wide h.live).2
  exact ⟨u,hu,⟨h.size,h.level,h.go.later (by linarith [hu.1,w.Bpos]),
    w.tight_wide (r.cost_le h.size) ht,he⟩,ht⟩

theorem recent_aux (h : Base r d x k s) (ht : s ≤ t) (hn : t-s ≤ n*w.B) :
    ∃ u ∈ Icc s t, t-u ≤ w.L ∧ Base r d x k u ∧
      (s+w.L ≤ t → w.Tight d.η (cost d) k u (segment x u)) := by
  induction n generalizing s with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hn
    exact ⟨s,⟨le_rfl,ht⟩,hn.trans w.Lpos.le,h,fun _ => by exfalso; linarith [w.Lpos]⟩
  | succ n ih =>
    rcases lt_or_ge t (s+w.L) with he|he
    · exact ⟨s,⟨le_rfl,ht⟩,by linarith,h,fun hh => (he.not_ge hh).elim⟩
    obtain ⟨v,hv,hv',hv''⟩ := h.next_time
    have hvt := hv.2.trans he
    have hsv : s ≤ v := by linarith [hv.1,w.Bpos]
    rcases le_or_gt (t-v) w.L with h₁|h₁
    · exact ⟨v,⟨hsv,hvt⟩,h₁,hv',fun _ => hv''⟩
    rw [Nat.cast_succ] at hn
    obtain ⟨u,hu,hh,hh',hh''⟩ := ih hv' hvt (by linarith [hv.1])
    exact ⟨u,⟨hsv.trans hu.1,hu.2⟩,hh,hh',fun _ => hh'' (by linarith)⟩

theorem recent (h : Base r d x k s) (ht : s ≤ t) :
    ∃ u ∈ Icc s t, t-u ≤ w.L ∧ Base r d x k u ∧
      (s+w.L ≤ t → w.Tight d.η (cost d) k u (segment x u)) :=
  h.recent_aux ht ((div_le_iff₀ w.Bpos).mp (Nat.le_ceil ((t-s)/w.B)))

theorem terminal (h : Base r d x k s) (ht : s+(w.L+w.waitEnd) ≤ t) :
    Landing w d.η r.ρ d.ν r.ε k t (segment x t) := by
  obtain ⟨u,hu,hL,hb,he⟩ := h.recent (t := t-w.waitEnd) (by linarith [w.Lpos])
  exact r.terminal hb.size hb.level hb.go (he (by linarith)) hb.live
    ⟨by linarith [hu.2],by unfold Design.D; linarith⟩

theorem estimate (h : Base r d x k s) (ht : s ≤ t) (hn : t-s ≤ n*w.B) :
    (min r.θ 1)^(n+1)*‖segment x s‖ ≤ ‖segment x t‖ := by
  have hp : 0 < min r.θ 1 := lt_min r.bridge one_pos
  have early {s : ℝ} (h : Base r d x k s) (ht : s ≤ t) (ht' : t ≤ s+w.L) (m : ℕ) :
      (min r.θ 1)^(m+1)*‖segment x s‖ ≤ ‖segment x t‖ := by
    have he := (r.reset h.size h.level h.go h.wide h.live).1 t ⟨ht,ht'⟩
    apply le_trans _ he
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left hp.le (pow_le_one₀ hp.le (min_le_right _ _) : min r.θ 1 ^ m ≤ 1)).trans
      (min_le_left _ _)) (norm_nonneg _)
  induction n generalizing s with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hn
    exact early h ht (by linarith [w.Lpos]) _
  | succ n ih =>
    rcases le_or_gt t (s+w.L) with hl|hl
    · exact early h ht hl _
    obtain ⟨v,hv,hv',_⟩ := h.next_time
    rw [Nat.cast_succ] at hn
    have hh := ih hv' (hv.2.trans hl.le) (by linarith [hv.1])
    rw [pow_succ _ (n+1),mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (min_le_left _ _) (norm_nonneg _)).trans
      ((r.reset h.size h.level h.go h.wide h.live).1 v
        ⟨by linarith [hv.1,w.Bpos],hv.2⟩)) (pow_nonneg hp.le _)) hh

end Base

namespace Tolerances

def gain (r : Tolerances w) (B : ℝ) :=
  min r.θ 1 ^ (⌈(w.L+B+1)/w.B⌉₊+1) / grow (4*p.bounds.M) w.L

theorem gain_pos (r : Tolerances w) (B : ℝ) : 0 < r.gain B :=
  div_pos (pow_pos (lt_min r.bridge one_pos) _) (grow_pos _ _)

theorem lower (h : Base r d x k a) (ha : a ≤ s) (ht : s ≤ t) (hl : t-s ≤ B+1) :
    r.gain B * ‖segment x s‖ ≤ ‖segment x t‖ := by
  obtain ⟨u,hu,he,hb,_⟩ := h.recent ha
  have hg := d.law_bounds.grow (hb.go s hu.2) he
  have hm := hb.estimate (hu.2.trans ht)
    ((show t-u ≤ w.L+B+1 by linarith).trans
      ((div_le_iff₀ w.Bpos).mp (Nat.le_ceil _)))
  have hh := mul_le_mul_of_nonneg_left hg (r.gain_pos B).le
  rw [gain,← mul_assoc,div_mul_cancel₀ _ (grow_pos _ _).ne'] at hh
  exact hh.trans hm

end Tolerances

end CyclicDelay
