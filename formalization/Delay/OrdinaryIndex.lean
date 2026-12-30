module

public import Delay.VisitsPlan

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
namespace VisitsPlan
variable {f} (p : VisitsPlan f) {n : ℕ}

theorem decrease : Nonincrease (Solves (rhs f.q f.η)) p.index := by
  intro x s t hx
  rw [← f.rep.2 _ _ _ hx]
  apply p.monotone
  rintro n ⟨hh,hv⟩
  exact ⟨f.high one_pos hx.1 hh,fun he => hv (f.visits_mono he hx.1 p.length)⟩

theorem past : PastFinite (Solves (rhs f.q f.η)) p.index :=
  fun _ hx hb s => p.finite_iff.mpr (f.past_high hx hb s)

theorem drop : Drop (Solves (rhs f.q f.η)) f.η p.index (2*p.D) := by
  rintro x t hx hne hf ⟨i,hi⟩
  have hh := p.decrease _ _ _ hx
  apply lt_of_le_of_ne hh
  intro he
  obtain ⟨n,hn,hm⟩ := p.spec (he.symm.trans_lt hf)
  have hb : f.Bad p.γ t (f.U t (t-2*p.D) (segment x (t-2*p.D))) := by
    rw [f.rep.2 _ _ _ hx]
    exact ⟨i,by rw [hi,norm_zero]; exact mul_pos p.pos (norm_pos_iff.mpr hne)⟩
  cases n with
  | zero =>
    exact hm.2 ⟨fun _ => 0,by simp,by simp⟩
  | succ n =>
    have hv : f.Visits p.γ p.D t (segment x t) n := by
      by_contra h
      have hl := p.le (n := n) ⟨p.finite_iff.mp hf,h⟩
      rw [he,hn,ENat.natCast_le_natCast] at hl
      omega
    rw [← f.rep.2 _ _ _ hx] at hv
    exact hm.2 (hv.prepend p.length (by linarith [p.length]) hb)

theorem base : PeriodicIndex f.q f.η f.T p.index :=
  ⟨p.sym f.per,p.hom,p.closed,p.decrease,p.past,2*p.D,by linarith [p.length],p.drop⟩

theorem gain : ∃ g, PositiveGain g ∧ LowerBound (Solves (rhs f.q f.η)) p.index g := by
  choose C hC hh using f.bounded_inverse one_pos
  refine ⟨fun B => (C B)⁻¹,fun B _ => inv_pos.mpr (hC B),?_⟩
  intro B _ x s t ht hx hf
  rw [inv_mul_le_iff₀ (hC B),← f.rep.2 _ _ _ hx]
  exact hh B _ _ hx.1 (by linarith [ht.2]) _ (p.finite_iff.mp hf)

end VisitsPlan

theorem ordinary (h : SpectralTest .ordinary f.η f.T f.M) :
    ∃ V g, ChosenIndex f.q f.η f.T V g := by
  obtain ⟨p⟩ := f.plan h
  obtain ⟨g,hg,hl⟩ := p.gain
  refine ⟨_,_,p.base,p.finite_values,hg,hl,fun hq hd s t => ?_⟩
  simpa only [add_sub_cancel] using p.sym (hq.periodic hd (s-t)) t

end Floquet


end CyclicDelay
