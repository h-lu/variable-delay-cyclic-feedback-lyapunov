module

public import Delay.Ranked

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


/-- A linear problem with an arbitrary full set of rank choices. -/
structure System (c : Cycle) (p : Parameters) (k : Constants) (w : RankBounds) where
  uniform : Uniform c p k
  d : Data c
  V : Index c
  q : Coeff c
  ξ : Arguments c
  ℓ : Feedback c
  U : Operators c
  admissible : Admissible p k.ν₀ d
  ranked : Ranked p k w d V
  permitted : Permitted p d q ξ
  error : LinearError ℓ d.error
  rep : Represents (LinearSolutions q ξ ℓ) U

variable {p : Parameters} {k : Constants} {w : RankBounds} {s t a B : ℝ}
  {φ ψ : History c} {n : ℕ} {x : Curve c}

namespace System
variable (H : System c p k w)

abbrev law : Law c := fun t φ i => rhs H.q H.ξ t φ i + H.ℓ i t φ
abbrev run := LinearSolutions H.q H.ξ H.ℓ
abbrev Cone (n : ℕ) (s : ℝ) (φ : History c) := Inside H.V n s φ
abbrev Outside (n : ℕ) (s : ℝ) (φ : History c) := Avoids H.V n s φ
def StaysOut (n : ℕ) (s : ℝ) (φ : History c) :=
  ∀ t ≥ s, H.Outside n t (H.U t s φ)

include H

theorem Dpos : 0 < k.D := H.uniform.2.1
theorem topLevel : Level c k.P k.P := ⟨H.uniform.2.2.1,le_rfl⟩
theorem gain_pos (hb : 0 < B) : 0 < k.gain B := H.uniform.2.2.2.2.2 B hb
theorem common : Common p k H.d H.V := H.ranked.1
theorem bounds : LawBounds H.law (4*p.bounds.M) := H.permitted.linear_bounds H.admissible H.error
theorem closed : ClosedSublevels H.V := H.common.2.1
theorem planes : MomentPlanes k w H.d.η H.V := H.ranked.2.1

theorem decreases (hx : H.run x s t) : H.V t (segment x t) ≤ H.V s (segment x s) :=
  (H.common.2.2.2.2 _ _ H.permitted).2 _ (H.error.signal x) |>.1 x s t (H.error.inclusion hx)

theorem endpoints (hx : Plateau H.run H.V k.D x t) :
    LocallyConstantAt H.V t (segment x t) ∧ Separated H.d.η H.ξ k.γ t (segment x t) :=
  ((H.common.2.2.2.2 _ _ H.permitted).2 _ (H.error.signal x)).2.2.2 x t
    ⟨H.error.inclusion hx.1,hx.2⟩

theorem initial (s : ℝ) (φ : History c) : H.U s s φ = φ := H.rep.initial s φ

theorem comp (ha : a ≤ s) (ht : s ≤ t) (φ : History c) :
    H.U t s (H.U s a φ) = H.U t a φ := H.rep.compose ha ht φ

theorem grow (ht : s ≤ t) (hb : t-s ≤ B) (φ : History c) :
    ‖H.U t s φ‖ ≤ CyclicDelay.grow (4*p.bounds.M) B * ‖φ‖ := by
  obtain ⟨x,hx,hf,he⟩ := H.rep.trajectory s φ
  rw [he t ht,← hx]
  exact H.bounds.grow (hf t ht) hb

theorem forward (ht : s ≤ t) (hi : H.Cone n s φ) : H.Cone n t (H.U t s φ) := by
  obtain ⟨x,hx,hf,he⟩ := H.rep.trajectory s φ
  rw [he t ht]; rw [← hx] at hi
  exact (H.decreases (hf t ht)).trans hi

theorem lower (ht : s ≤ t) (hb : 0 < B) (hl : t-s ≤ B) (hi : H.Cone n s φ) :
    k.gain B * ‖φ‖ ≤ ‖H.U t s φ‖ := by
  obtain ⟨x,hx,hf,he⟩ := H.rep.trajectory s φ
  rw [he t ht,← hx]; rw [← hx] at hi
  have hh : H.run x s (s+(t-s)) := by rw [add_sub_cancel]; exact hf t ht
  have hg := ((H.common.2.2.2.2 _ _ H.permitted).2 _ (H.error.signal x)).2.2.1
    B hb x s (t-s) ⟨sub_nonneg.mpr ht,hl⟩ (H.error.inclusion hh)
    (lt_of_le_of_lt hi (ENat.natCast_lt_top n))
  rwa [add_sub_cancel] at hg

theorem live (ht : s ≤ t) (hi : H.Cone n s φ) (he : φ ≠ 0) : H.U t s φ ≠ 0 := by
  have hb : 0 < t-s+1 := by linarith
  exact norm_pos_iff.mp ((mul_pos (H.gain_pos hb) (norm_pos_iff.mpr he)).trans_le
    (H.lower ht hb (lt_add_one _).le hi))

theorem strong (hn : Level c k.P n) (ht : s+k.D ≤ t) (hi : H.Cone n s φ) (he : φ ≠ 0)
    (hh : ‖ψ - H.U t s φ‖ ≤ w.κ * ‖H.U t s φ‖) : H.Cone n t ψ := by
  obtain ⟨x,hx,hf,hU⟩ := H.rep.trajectory s φ
  have hst : s ≤ t := by linarith [H.Dpos]
  rw [hU t hst] at hh; rw [← hx] at he hi
  exact (H.ranked.2.2 _ _ H.permitted _ (H.error.signal x)).1 n hn x s t
    (H.error.inclusion (hf _ hst)) ht he hi ψ hh

theorem fast (ht : s ≤ t) (hh : H.StaysOut k.P s φ) :
    Fast p.rate w.fast s t φ (H.U t s φ) := by
  obtain ⟨x,hx,hf,hU⟩ := H.rep.trajectory s φ
  rw [hU t ht,← hx]
  exact (H.ranked.2.2 _ _ H.permitted _ (H.error.signal x)).2 x s
    (fun v hv => H.error.inclusion (hf v hv)) (fun v hv => by
      rw [← hU v hv]; exact hh _ hv) t ht

end System


end CyclicDelay
