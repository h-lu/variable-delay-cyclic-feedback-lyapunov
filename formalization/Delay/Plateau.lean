module

public import Delay.Sublevels

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Asymptotic
variable {p : Parameters} {w : Design c p} {d : Data c} {s t B : ℝ} {φ : History c}
  {r : Tolerances w} {k : ℕ} {x : Curve c} {g : Control p d}

theorem ClosedSublevels.no_lower {V : Index c} (hv : ClosedSublevels V)
    (hk : V t φ = (k:ℕ∞)) : ∀ᶠ z in 𝓝 (t,φ), (k:ℕ∞) ≤ V z.1 z.2 := by
  cases k with
  | zero => simp
  | succ k =>
    have hh : (t,φ) ∉ {z : ℝ × History c | V z.1 z.2 ≤ (k:ℕ∞)} := by
      exact fun he => (Nat.not_succ_le_self k) (ENat.natCast_le_natCast.mp
        (hk.symm.trans_le he))
    filter_upwards [(hv k).isOpen_compl.eventually_mem hh] with z hz
    have he : (k:ℕ∞) < V z.1 z.2 := lt_of_not_ge hz
    exact (ENat.add_one_le_iff (ENat.natCast_ne_top _)).mpr he

namespace Tolerances

theorem decrease (hd : Admissible p r.ν d) (g : Control p d) :
    Nonincrease g.run (r.index d) := by
  intro x s t hx
  rcases lt_or_eq_of_le (le_top : r.index d s (segment x s) ≤ ⊤) with hh|hh
  · obtain ⟨k,he,hk,hl⟩ := spec hh
    rw [he]
    exact (hl.step hd hk.2 hx).1.inside hk
  rw [hh]; exact le_top

theorem bound (hd : Admissible p r.ν d) (g : Control p d) :
    LowerBound g.run (r.index d) r.gain := by
  intro B _ x s h hh hx hi
  exact ((reached (below_of_finite hi)).step hd le_rfl hx).2 B (by linarith [hh.2])

theorem strong (hd : Admissible p r.ν d) (hk : Level c w.P k)
    (hx : g.run x s t) (ht : s+w.D ≤ t) (he : segment x s ≠ 0)
    (hi : Inside (r.index d) k s (segment x s)) :
    ∀ ψ, ‖ψ-segment x t‖ ≤ r.ε*‖segment x t‖ → Inside (r.index d) k t ψ := by
  intro ψ hψ
  exact (of_wide hd (w.strict_wide r.wide
    (((reached hi).landing hd hk.2 hx ht he).ball ψ hψ))).inside hk

theorem locally (hd : Admissible p r.ν d) (hk : Level c w.P k)
    (he : r.index d t φ = (k:ℕ∞)) (hn : φ ≠ 0) (hh : w.Strict d.η r.ρ k t φ) :
    LocallyConstantAt (r.index d) t φ := by
  have hi : ∀ᶠ z in 𝓝 (t,φ), w.Wide d.η r.ρ k z.1 z.2 :=
    Test.interior hh hd.1 hn (half_pos w.Kpos) (half_lt_self w.Kpos)
      (half_pos r.wide).le (half_lt_self r.wide)
  filter_upwards [hi,(r.closed d).no_lower he] with z hz hz'
  rw [he]
  exact le_antisymm ((of_wide hd hz).inside hk) hz'

theorem endpoint (hd : Admissible p r.ν d) (g : Control p d) :
    Endpoints g.run (r.index d) d.η g.ξ w.D r.ε := by
  rintro x t ⟨hx,hn,he,hf⟩
  obtain ⟨k,hk,hp,hh⟩ := spec (he.trans_lt hf)
  have ht := he.symm.trans hk
  have hs : segment x (t-w.D) ≠ 0 := fun hz => hn ((g.bounds hd).zero_terminal hx hz)
  have hl := hh.landing hd hp.2 hx (sub_add_cancel _ _).le hs
  have hi := hl.ball (segment x t) (by
    rw [sub_self,norm_zero]; exact mul_nonneg r.radius.le (norm_nonneg _))
  refine ⟨locally hd hp ht hn hi,?_⟩
  rcases hl.ends with ⟨j,hj,hpar,hstrict⟩|hsep
  · have hlow := (of_wide hd (w.strict_wide r.wide hstrict)).inside
      ⟨hpar,hj.le.trans hp.2⟩
    exact (hj.not_ge (ENat.natCast_le_natCast.mp (ht.symm.trans_le hlow))).elim
  · exact hsep g.ξ g.perm.2.2

end Tolerances


end CyclicDelay
