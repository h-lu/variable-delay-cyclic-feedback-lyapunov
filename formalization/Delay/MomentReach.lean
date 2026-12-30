module

public import Delay.MomentBound

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation Asymptotic
variable {p : Parameters} {w : Design c p} {r : Tolerances w} {d : Data c}
  {η : Arguments c} {t b : ℝ} {φ : History c} {k : ℕ}

namespace Tolerances

theorem Raw.moments (hd : Admissible p r.ν d) (hk : k ≤ w.P) (hh : r.Raw d k t φ)
    (hρ : r.ρ ≤ b) (hν : r.ν ≤ b) (hb : w.Detects k b) :
    b * ‖φ‖ ≤ ‖CyclicDelay.moments d.η k t φ‖ := by
  by_cases hm : φ = 0
  · simp [hm]
  obtain ⟨g,x,s,hs,hx,hw,rfl⟩ := hh
  have h₀ : Base r (g.trial hd) x k s :=
    ⟨hd.2.2.2.2.1,hk,hx,hw,fun he => hm ((g.bounds hd).zero_terminal (hx t hs) he)⟩
  obtain ⟨u,hu,he,hg,_⟩ := h₀.recent hs
  have hh' := hb ((g.trial hd).shift u) _ _ (t-u) (hg.size.trans hν) r.wide.le hρ
    (Trial.normal hg.go hg.wide hg.live) ⟨sub_nonneg.mpr hu.2,he⟩
  rw [segment_smul,segment_shift,sub_add_cancel] at hh'
  have hv := Detected.original (η := d.η) (s := u) (inv_ne_zero (norm_pos_iff.mpr hg.live).ne') hh'
  rw [sub_add_cancel] at hv
  exact hv.norm_bound

theorem moments (hd : Admissible p r.ν d) (hk : k ≤ w.P) (hh : Inside (r.index d) k t φ)
    (hρ : r.ρ ≤ b) (hν : r.ν ≤ b) (hb : w.Detects k b) :
    b * ‖φ‖ ≤ ‖CyclicDelay.moments d.η k t φ‖ := by
  obtain ⟨z,hz,he⟩ := of_closure (reached hh)
  apply le_of_tendsto_of_tendsto (he.snd_nhds.norm.const_mul b)
    (Moment.moments_limit hd.1 he.fst_nhds he.snd_nhds k).norm
  exact Eventually.of_forall fun n => Raw.moments hd hk (hz n) hρ hν hb

end Tolerances

theorem moment_rank (X : Space c) (hb : 0 < b)
    (h : ∀ φ ∈ X, b*‖φ‖ ≤ ‖moments η k t φ‖) :
    FiniteDimensional ℝ X ∧ Module.finrank ℝ X ≤ rankAt η k := by
  let A := (Moment.map η k t).comp X.subtype
  have hi : Function.Injective A := by
    intro u v he
    have hm := h (u-v : X) (u-v : X).property
    change b*‖(u-v:X).val‖ ≤ ‖A (u-v)‖ at hm
    rw [map_sub,he,sub_self,norm_zero] at hm
    by_contra hn
    have ht : (u-v:X).val ≠ 0 := fun hh => hn (sub_eq_zero.mp (Subtype.ext hh))
    exact (mul_pos hb (norm_pos_iff.mpr ht)).not_ge hm
  exact ⟨FiniteDimensional.of_injective A hi,by
    simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi⟩


end CyclicDelay
