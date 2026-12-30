module

public import Delay.Plateau

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Asymptotic
variable {p : Parameters} {w : Design c p} {d : Data c} {s t a u μ l : ℝ}
  {r : Tolerances w} {x : Curve c} {g : Control p d}

def weighted (μ : ℝ) (x : Curve c) (u : ℝ) := Real.exp (μ*u)*‖x u‖

theorem continuous_weighted (μ : ℝ) (x : Curve c) : Continuous (weighted μ x) :=
  ((continuous_const.mul continuous_id).rexp).mul x.continuous.norm

theorem weighted_pos (μ : ℝ) (hx : x u ≠ 0) : 0 < weighted μ x u :=
  mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hx)

theorem record_of_max (hh : 0 < weighted μ x s)
    (hm : ∀ u ∈ Icc (s-l) s, weighted μ x u ≤ weighted μ x s) : Record μ x s l := by
  refine ⟨pos_of_mul_pos_right hh (Real.exp_pos _).le,fun v hv => ?_⟩
  have ht := hm (s+v) ⟨by linarith [hv.1],add_le_of_nonpos_right hv.2⟩
  rw [weighted,weighted,mul_add,Real.exp_add,mul_assoc] at ht
  exact le_of_mul_le_mul_left ht (Real.exp_pos _)

/-- The extra exponent forces a weighted maximum even on a left half-line. -/
theorem past_record (hl : ∃ K : ℝ, ∀ s ≤ (0:ℝ), Real.exp (μ*s)*‖x s‖ ≤ K)
    (hx : segment x t ≠ 0) (l : ℝ) : ∃ s ≤ t, Record (μ+1) x s l := by
  obtain ⟨θ,hθ⟩ : ∃ θ : Window c, x (t+θ.val) ≠ 0 := by
    by_contra! he
    exact hx (ContinuousMap.ext he)
  let u := t+θ.val
  have hu : u ≤ t := add_le_of_nonpos_right θ.property.2
  have hp : 0 < weighted (μ+1) x u := weighted_pos _ hθ
  obtain ⟨K,hK⟩ := hl
  have he := Real.tendsto_exp_atBot.mul_const K
  rw [zero_mul] at he
  obtain ⟨a,ha⟩ := eventually_atBot.mp ((he.eventually_lt_const hp).and
    ((eventually_le_atBot 0).and (eventually_le_atBot u)))
  have hu' : u ∈ Icc a t := ⟨(ha a le_rfl).2.2,hu⟩
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨u,hu'⟩
    (continuous_weighted (μ+1) x).continuousOn
  refine ⟨s,hs.2,record_of_max (hp.trans_le (hm hu')) ?_⟩
  intro v hv
  rcases le_total a v with hv'|hv'
  · exact hm ⟨hv',hv.2.trans hs.2⟩
  apply le_trans _ (hm hu')
  unfold weighted
  rw [add_mul,one_mul,add_comm,Real.exp_add,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hK _ (ha v hv').2.1) (Real.exp_pos _).le).trans
    (ha v hv').1.le

namespace Tolerances

theorem enter (hd : Admissible p r.ν d) (hx : Forward g.run x (s-r.l))
    (hh : Record (p.rate+1) x s r.l) :
    ∃ t ∈ Icc (w.L₀+s+w.B) (w.L₀+s+w.L), segment x t ≠ 0 ∧
      Inside (r.index d) w.P t (segment x t) := by
  have hs : (g.trial hd).ν ≤ r.ν := hd.2.2.2.2.1
  obtain ⟨t,ht,he,hf⟩ := r.record_return hs hx hh
  exact ⟨t,ht,he,(of_wide hd (w.tight_wide (r.cost_le hs) hf)).inside ⟨w.par,le_rfl⟩⟩

theorem finite (hd : Admissible p r.ν d) (g : Control p d) :
    WeightedFinite g.run (r.index d) p.rate := by
  intro x hx hK t
  by_cases he : segment x t = 0
  · rw [he]
    exact lt_of_le_of_lt ((zero hd w.par t).inside ⟨w.par,le_rfl⟩) (ENat.natCast_lt_top _)
  let T := t-w.L₀-w.L
  have ha : T ≤ t := by unfold T; linarith [w.Lpos,w.delay]
  have hh : segment x T ≠ 0 := fun hz => he ((g.bounds hd).zero_terminal (hx T t ha) hz)
  obtain ⟨s,hs,hrec⟩ := past_record hK hh r.l
  obtain ⟨v,hv,_,hi⟩ := enter hd (g := g) (hx _) hrec
  have hvt : v ≤ t := by unfold T at hs; linarith [hv.2]
  exact (decrease hd g x v t (hx v t hvt)).trans_lt (lt_of_le_of_lt hi (ENat.natCast_lt_top _))

end Tolerances


end CyclicDelay
