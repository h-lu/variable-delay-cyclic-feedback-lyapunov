module

public import Delay.Robust

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


variable {p : Parameters} {w : Design c p} {d : Data c} {s t u : ℝ}
  {r : Tolerances w} {x : Curve c} {g : Control p d}

theorem window_bound (x : Curve c) (hu : u ∈ Icc (s-c.r) s) : ‖x u‖ ≤ ‖segment x s‖ := by
  let v : Window c := ⟨u-s,by linarith [hu.1],sub_nonpos.mpr hu.2⟩
  have hv : segment x s v = x u := by
    change x (s+(u-s)) = x u
    rw [add_sub_cancel]
  exact (congrArg norm hv).symm.trans_le ((segment x s).norm_coe_le_norm v)

namespace Tolerances

def factor (r : Tolerances w) : ℝ :=
  Real.exp ((p.rate+1)*(r.l+c.r)) * max 1 (grow (4*p.bounds.M) r.l)

theorem factor_pos (r : Tolerances w) : 0 < r.factor :=
  mul_pos (Real.exp_pos _) (lt_max_of_lt_left one_pos)

theorem no_record (hd : Admissible p r.ν d) (hx : Forward g.run x s)
    (ha : ∀ v ≥ s, Avoids (r.index d) w.P v (segment x v)) (hu : s+r.l ≤ u) :
    ¬Record (p.rate+1) x u r.l := by
  intro hh
  obtain ⟨t,ht,he⟩ := enter hd (g := g) (hx.later (show s ≤ u-r.l by linarith)) hh
  exact ha t (by linarith [r.length,ht.1,w.delay,w.Bpos]) he

theorem fast (hd : Admissible p r.ν d) (hx : Forward g.run x s)
    (ha : ∀ v ≥ s, Avoids (r.index d) w.P v (segment x v)) (ht : s ≤ t) :
    Fast p.rate r.factor s t (segment x s) (segment x t) := by
  let μ := p.rate+1
  let A := max 1 (grow (4*p.bounds.M) r.l)
  have hA : 0 < A := lt_max_of_lt_left one_pos
  have hμ : 0 < μ := by unfold μ; linarith [p.rate_pos]
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show s-c.r ≤ t by linarith [c.hr]))
    (continuous_weighted μ x).continuousOn
  have hh : 0 ≤ r.factor * Real.exp (-μ*(t-s)) * ‖segment x s‖ :=
    mul_nonneg (mul_pos r.factor_pos (Real.exp_pos _)).le (norm_nonneg _)
  apply segment_le_of_bound hh
  intro u hu
  by_cases he : x u = 0
  · rw [he,norm_zero]; exact hh
  have hp : weighted μ x u ≤ weighted μ x v := hm ⟨by linarith [hu.1],hu.2⟩
  have hl : v < s+r.l := by
    by_contra! hn
    exact no_record hd hx ha hn (record_of_max ((weighted_pos μ he).trans_le hp)
      fun a h => hm ⟨by linarith [h.1,c.hr],h.2.trans hv.2⟩)
  have hb : ‖x v‖ ≤ A*‖segment x s‖ := by
    rcases le_total v s with h|h
    · exact (window_bound _ ⟨hv.1,h⟩).trans
        (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    exact (norm_now_le _ _).trans (((g.bounds hd).grow (hx v h)
      (show v-s ≤ r.l by linarith)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (μ*u))
  refine hp.trans ((mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_)
  change Real.exp (μ*v)*(A*‖segment x s‖) ≤
    Real.exp (μ*u)*(Real.exp (μ*(r.l+c.r))*A*Real.exp (-μ*(t-s))*‖segment x s‖)
  rw [mul_right_comm _ A,← Real.exp_add,← mul_assoc,← mul_assoc,
    ← mul_assoc,← Real.exp_add]
  gcongr
  nlinarith [mul_le_mul_of_nonneg_left (show v ≤ u+(r.l+c.r)-(t-s) by
    linarith [hu.1]) hμ.le]

end Tolerances


end CyclicDelay
