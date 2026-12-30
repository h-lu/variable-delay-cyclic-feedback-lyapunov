module

public import Delay.LoopJoin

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

open Splice

theorem loop_exists (h : ¬ SpectralTest .generalized f.η f.T f.M) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ Loop (fun y a b => Approximate (rhs f.q f.η) y a b ε) f.η (n*f.T) := by
  unfold SpectralTest at h
  push Not at h
  obtain ⟨s,_,ρ,hr,i,φ,hφ,hi,hn⟩ := h
  obtain ⟨x,v,d,N,hx⟩ := f.returns hr hφ hn
  obtain ⟨δ,hδ,hs⟩ := f.join_scale hx.nz he
  have hu := hx.future
  have hl := hx.past
  unfold approach at hu hl
  have hd := (hl.sub hu).norm
  rw [sub_self,norm_zero] at hd
  have ht := ((tendsto_natCast_atTop_atTop.comp hx.late).atTop_mul_const f.Tpos)
  obtain ⟨j,hj,hg,hu',hd'⟩ := ((hx.late.eventually (eventually_gt_atTop 0)).and
    ((ht.eventually (eventually_gt_atTop (2*c.r))).and
    ((hu.eventually (Metric.ball_mem_nhds _ hδ)).and (hd.eventually (gt_mem_nhds hδ))))).exists
  rw [dist_eq_norm] at hu'
  exact ⟨2*N j,by omega,make_loop hx hn ⟨i,hi⟩ hj hg hs hu' hd'⟩

theorem obstruction (h : ¬ SpectralTest .generalized f.η f.T f.M) :
    PeriodicObstruction f.q f.η f.T := by
  intro ε he
  let ν := min (ε/2) f.b.M
  have hv : 0 < ν := lt_min (half_pos he) f.b.pos
  obtain ⟨n,hn,hloop⟩ := f.loop_exists h hv
  have hp : 0 < (n:ℝ)*f.T := mul_pos (Nat.cast_pos.mpr hn) f.Tpos
  obtain ⟨ℓ,hp',hl,hx⟩ := realize_loop f.laws hv hp hloop
  have hb := f.laws.add (hl.lawBounds f.b ⟨aemeasurable_const,
    ae_of_all _ fun _ => ⟨hv.le,min_le_right _ _⟩⟩)
  have hper : Function.Periodic (altered (rhs f.q f.η) ℓ) (n*f.T) := by
    intro t
    funext ψ i
    unfold altered
    rw [f.per.law.nat_mul n t,hp' i t]
  exact ⟨n,ℓ,ν,hn,⟨hv,(min_le_left _ _).trans_lt (half_lt_self he)⟩,hp',hl,hb.wellPosed,
    excludes hb ((rhs_linear f.q f.η).plus (feedback_linear ℓ)) hp hper
      (fun i φ => (f.periodic_obs i φ).nat_mul n) hx⟩

end Floquet

end CyclicDelay
