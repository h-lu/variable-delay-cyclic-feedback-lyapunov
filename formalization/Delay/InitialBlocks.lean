module

public import Delay.AnchorSplit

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
variable {δ ε B D : ℝ} {n j : ℕ} {x : Curve c}


variable {rate : ℝ}

theorem initial_ranks (hs : f.Stationary) (hη : ¬ IdentityClocks f.η)
    {p : Parameters} {k : Constants} {w : RankBounds} {d : Data c}
    {V : Index c} {L α : ℝ} (hu : Uniform c p k)
    (he : d.η = f.η) (hv : Static V) (hL : 0 < L) (ha : 0 < α)
    (E F : Planes c)
    (hf : ∀ s t, s ≤ t → ∀ y ∈ F k.P s, Fast p.rate w.fast s t y (f.U t s y))
    (hb : ∀ n, Level c k.P n → ∀ s,
      Complement (E n s) (F n s) L ∧ Dim (E n s) (rankAt d.η n) ∧
      (∀ j, Level c k.P j → j ≤ n → E j s ≤ E n s ∧ F n s ≤ F j s) ∧
      Intrinsic (Solves (rhs f.q f.η)) f.U V n s (E n s) (F n s) ∧
      (∀ t ≥ s, Transport f.U E F n s t L α) ∧
      Blocks f.U E F V d.η f.η k.γ n s) : Nonempty (f.InitialRanks p.rate) := by
  refine ⟨⟨k.P,hu.2.2.1,E,F,fun n hn => ?_,fun n hn φ hφ he' => ?_,w.fast,fun y hy n => ?_⟩⟩
  · have hd := (hb n hn 0).2.1
    rw [he,rankAt,ite_eq_right hη] at hd
    exact f.anchor hs hv ha hL hd (hb n hn 0).1.2.2.1 (fun s => (hb n hn s).2.2.2.1)
      (hb n hn 0).2.2.2.2.1
  · have ht := ((hb n hn 0).2.2.2.2.2.2.2.2.2.2 φ hφ he').2
    rintro ⟨i,hi⟩
    have hz := (ht i).2
    rw [hi,norm_zero] at hz
    exact (mul_pos hu.2.2.2.2.1 (norm_pos_iff.mpr he')).not_ge hz
  have h := hf 0 (0+n*f.T) (le_add_of_nonneg_right (f.stage_pos n)) y hy
  unfold Fast at h
  rw [exp_steps] at h
  rw [f.iterate,mul_comm _ w.fast]
  exact h

def PairsBeyond (rate : ℝ) :=
  ∀ z, Multiplier f.baseM z → ‖z‖ ≤ Real.exp (-(rate+1)*f.T) →
    finrank ℂ (ringSpace f.baseM ‖z‖) = 2 ∧
    ∀ φ ∈ modulusSpace .generalized f.baseM ‖z‖, φ ≠ 0 → ¬ Adjacent f.η 0 φ

namespace InitialRanks

variable {f} (d : f.InitialRanks rate)
include d

theorem gaps (hi : {z | Multiplier f.baseM z}.Infinite)
    (hh : f.PairsBeyond rate) : AllGaps f.baseM := by
  have hc := f.power 0
  apply all_gaps_of_ranks hc hi d.par
  · intro p hp
    obtain ⟨r,hr⟩ := d.linked p hp
    exact ⟨r,hr.pos,hr.rank⟩
  intro z hz hk
  obtain ⟨l,hl⟩ := listing hc hi
  obtain ⟨r,hr⟩ := d.linked _ ⟨d.par,le_rfl⟩
  obtain ⟨_,he⟩ := d.speed
  exact (hh z hz (hr.tail (f.extM 0) hc (Real.exp_pos _) he hz (hr.lower hc hl hz hk))).1

theorem within (hp : ∃ p, Level c d.P p ∧
    modulusSpace .generalized f.baseM r ≤ d.E p 0)
    (hφ : φ ∈ modulusSpace .generalized f.baseM r) (hn : φ ≠ 0) : ¬ Adjacent f.η 0 φ := by
  obtain ⟨h,he⟩ := Nat.find_spec hp
  apply d.see _ h _ _ hn
  refine ⟨he hφ,?_⟩
  split
  · exact Submodule.mem_top
  next hg =>
    have hh := h.prior (le_of_not_gt hg)
    obtain ⟨s,hs⟩ := d.linked _ hh
    have ht : r < s := by
      by_contra! h'
      exact Nat.find_min hp (m := Nat.find hp - 2) (by omega)
        ⟨hh,fun _ hx => hs.high (f.extM 0) (f.power 0) h' hx⟩
    exact hs.low (f.extM 0) (f.power 0) ht hφ

theorem detects (hh : f.PairsBeyond rate) : f.Detects := by
  intro r hr φ hφ hn
  obtain ⟨s,hs⟩ := d.linked _ ⟨d.par,le_rfl⟩
  rcases le_or_gt s r with h|h
  · exact d.within ⟨_,⟨d.par,le_rfl⟩,fun _ hx => hs.high (f.extM 0) (f.power 0) h hx⟩ hφ hn
  have he : ∃ μ, Multiplier f.baseM μ ∧ ‖μ‖ = r := by
    by_contra h'
    apply hn
    apply Submodule.span_induction (p := fun x _ => x = 0) _ rfl _ _ hφ
    · rintro _ ⟨μ,hm,he,_⟩; exact (h' ⟨μ,⟨norm_pos_iff.mp (hm.trans_gt hr),he⟩,hm⟩).elim
    · intro _ _ _ _ h₁ h₂; rw [h₁,h₂,zero_add]
    · intro _ _ _ h₁; rw [h₁,smul_zero]
  obtain ⟨μ,hμ,rfl⟩ := he
  obtain ⟨_,he⟩ := d.speed
  exact (hh μ hμ (hs.tail (f.extM 0) (f.power 0) (Real.exp_pos _) he hμ h)).2 _ hφ hn

end InitialRanks
end Floquet

end CyclicDelay
