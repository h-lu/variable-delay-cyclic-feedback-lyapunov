module

public import Delay.GuardShift

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


theorem histories_past {x : Curve c} (h : BackwardBounded x) (t : ℝ) :
    ∃ C : ℝ, ∀ s ≤ t, ‖segment x s‖ ≤ C := by
  obtain ⟨K,hK⟩ := h
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := 0) (b := t)).bddAbove_image
    x.continuous.norm.continuousOn
  have hp := (norm_nonneg _).trans (hK _ le_rfl)
  refine ⟨max K L,fun s hs => segment_le_of_bound (le_max_of_le_left hp) ?_⟩
  intro u hu
  rcases le_total u 0 with he|he
  · exact le_max_of_le_left (hK _ he)
  exact le_max_of_le_right (hL (mem_image_of_mem _ ⟨he,hu.2.trans hs⟩))

theorem past_large {x : Curve c} (h : BackwardBounded x) {t : ℝ} (ht : segment x t ≠ 0) :
    ∃ s ≤ t, ∀ u ≤ s, ‖segment x u‖ ≤ 2 * ‖segment x s‖ := by
  let S := (fun u => ‖segment x u‖) '' Iic t
  obtain ⟨C,hC⟩ := histories_past h t
  have hb : BddAbove S := ⟨C,by rintro _ ⟨u,hu,rfl⟩; exact hC _ hu⟩
  have hm : ‖segment x t‖ ∈ S := mem_image_of_mem _ le_rfl
  have hp := (norm_pos_iff.mpr ht).trans_le (le_csSup hb hm)
  obtain ⟨_,⟨s,hs,rfl⟩,hs'⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨_,hm⟩) (half_lt_self hp)
  refine ⟨s,hs,fun u hu => ?_⟩
  have hle : ‖segment x u‖ ≤ sSup S :=
    le_csSup hb (mem_image_of_mem _ (hu.trans (show s ≤ t from hs)))
  linarith
namespace Floquet

open Asymptotic Module End Sp
variable (f : Floquet c) {s t a ρ b r R : ℝ} {φ ψ : History c} {z : ℂ} {k : VectorKind}

variable {ν δ α : ℝ} {x y : Curve c} {ξ : Arguments c} {e : Signal c}
variable {H B K D ε L : ℝ}

theorem residual_bound {D : ℝ} (hD : ∀ s x, ‖f.P r s x‖ ≤ D*‖x‖) (s : ℝ) (x : History c) :
    ‖x-f.P r s x‖ ≤ (1+D)*‖x‖ := by
  rw [add_mul,one_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (hD _ _))

theorem Run.regular_past {f : Floquet c} (hx : Entire (f.Run ν) x) (hn : ν ∈ Icc 0 1)
    (hb : ∀ u ≤ s, ‖segment x u‖ ≤ R) (ha : a ≤ s) (hd : 0 ≤ δ) :
    regularAt x a f.J δ R := by
  have hR := (norm_nonneg _).trans (hb a ha)
  refine ⟨hb a ha,fun θ ψ => ?_⟩
  have hh := f.regular_end (hx (a-c.r) a (sub_le_self _ c.hr.le)) hn
    (sub_add_cancel _ _).le (fun u hu => hb u (hu.2.trans ha)) (mul_nonneg hd hR) θ ψ
  exact hh.trans_eq (by ring)

theorem past_approx (hε : 0 < ε) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ ν ∈ Icc 0 δ, ∀ x s R, Entire (f.Run ν) x →
      (∀ u ≤ s, ‖segment x u‖ ≤ R) →
      ‖segment x s - f.P 1 s (segment x s)‖ ≤ ε*R := by
  obtain ⟨a,ha,C,hC₀,hc⟩ := f.upper one_pos
  obtain ⟨D,hD,hd⟩ := f.proj_bound one_pos
  have hp := one_pos.trans_le hD
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one ha.1.le ha.2).const_mul C).mul_const (1+D)
  rw [mul_zero,zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const (half_pos hε)).exists
  let d := ε/2/(1+D)
  have hpos : 0 < d := by unfold d; positivity
  obtain ⟨δ,hδ,h⟩ := f.accuracy f.Jpos.le (n*f.T) hpos
  refine ⟨δ,hδ,fun ν hν x s R hx hb => ?_⟩
  let u := s-n*f.T
  have hu : u ≤ s := sub_le_self _ (mul_nonneg (by positivity) f.Tpos.le)
  have hR := (norm_nonneg _).trans (hb s le_rfl)
  let y := f.U s u (segment x u)
  have he : ‖segment x s-y‖ ≤ d*R :=
    h _ hν _ _ _ _ (hx u s hu) (by unfold u; linarith)
      (Run.regular_past hx ⟨hν.1,hν.2.trans hδ.2⟩ hb hu hδ.1.le)
  have hh : ‖y - f.P 1 s y‖ ≤ ε/2*R := by
    have hs := hc n u _ (f.rest one_pos u (segment x u))
    rw [map_sub,f.iterate,f.iterate,show u+n*f.T=s by unfold u; ring,
      ← f.transport one_pos hu] at hs
    apply hs.trans
    have hl := (f.residual_bound hd u (segment x u)).trans
      (mul_le_mul_of_nonneg_left (hb u hu) (by positivity))
    have hC : 0 ≤ C := by
      exact zero_le_one.trans hC₀
    have := ha.1
    apply (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ C*a^n)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn.le hR
  have hz : ‖segment x s - y - f.P 1 s (segment x s-y)‖ ≤ ε/2*R := by
    apply (f.residual_bound hd _ _).trans
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+D)).trans
    unfold d
    exact le_of_eq (by field_simp)
  rw [map_sub,← sub_sub_sub_comm] at hz
  exact (norm_le_norm_sub_add _ (y - f.P 1 s y)).trans
    ((add_le_add hz hh).trans_eq (by ring))

theorem past_high (hx : Entire (Solves (rhs f.q f.η)) x) (hb : BackwardBounded x) (s : ℝ) :
    f.P 1 s (segment x s) = segment x s := by
  obtain ⟨C,hC⟩ := histories_past hb s
  symm
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have ht := small_zero.mul_const C
  rw [zero_mul] at ht
  apply ge_of_tendsto ht
  filter_upwards with n
  obtain ⟨δ,hδ,h⟩ := f.past_approx (small_pos n)
  exact h 0 ⟨le_rfl,hδ.1.le⟩ _ s C (fun _ _ he => f.exact_run le_rfl (hx _ _ he)) hC

end Floquet


end CyclicDelay
