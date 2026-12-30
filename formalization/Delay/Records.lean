module

public import Delay.StartCompact

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


/-- Weighted maximum at the right endpoint of a finite interval. -/
def Record (μ : ℝ) (x : Curve c) (s l : ℝ) :=
  0 < ‖x s‖ ∧ ∀ v ∈ Icc (-l) 0, Real.exp (μ*v)*‖x (s+v)‖ ≤ ‖x s‖

def PastRecord (μ : ℝ) (x : Curve c) :=
  0 < ‖x 0‖ ∧ ∀ v ≤ (0:ℝ), Real.exp (μ*v)*‖x v‖ ≤ ‖x 0‖

variable {p : Parameters} {x : Curve c} {s l μ R : ℝ}

theorem PastRecord.size (h : PastRecord μ x) (l : ℝ) : Record μ x 0 l :=
  ⟨h.1,fun v hv => by rw [zero_add]; exact h.2 v hv.2⟩

theorem Record.translate (h : Record μ x s l) : Record μ (shiftCurve x s) 0 l := by
  simpa only [Record,shiftCurve,ContinuousMap.coe_mk,zero_add,add_comm s] using h

theorem Record.scale (h : Record μ x s l) {α : ℝ} (hα : 0 < α) :
    Record μ (α • x) s l := by
  simp only [Record,ContinuousMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hα]
  refine ⟨mul_pos hα h.1,fun v hv => ?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.2 v hv) hα.le

theorem Record.window (h : Record μ x 0 l) (he : ‖x 0‖ = 1) (hμ : 0 ≤ μ)
    (hl : R+c.r ≤ l) {t : ℝ} (ht : t ∈ Icc (-R) 0) :
    ‖segment x t‖ ≤ Real.exp (μ*(R+c.r)) := by
  apply segment_le_of_bound (Real.exp_pos _).le
  intro v hv
  have hh := h.2 v ⟨by linarith [ht.1,hv.1],hv.2.trans ht.2⟩
  rw [zero_add,he] at hh
  apply le_of_mul_le_mul_left _ (Real.exp_pos (μ*v))
  rw [← Real.exp_add]
  apply hh.trans
  rw [Real.one_le_exp_iff,← mul_add]
  exact mul_nonneg hμ (by linarith [ht.1,hv.1])

namespace Asymptotic
variable {d : ℕ → Trial c p} {x : ℕ → Curve c} {l : ℕ → ℝ}

theorem trial_record_bounds (hμ : 0 ≤ μ) (hd : Tendsto l along atTop)
    (hf : ∀ n, Forward (d n).run (x n) (-(l n)))
    (h : ∀ n, Record μ (x n) 0 (l n)) (he : ∀ n, ‖x n 0‖ = 1)
    (R : ℝ) (hR : 0 < R) :
    ∃ B ≥ (0:ℝ), ∀ᶠ n in along, (d n).run (x n) (-R) R ∧
      ∀ s ∈ Icc (-R) R, ‖segment (x n) s‖ ≤ B := by
  let A := Real.exp (μ*(R+c.r))
  let G := grow (4*p.bounds.M) R
  refine ⟨max A (G*A),le_max_of_le_left (Real.exp_pos _).le,?_⟩
  filter_upwards [hd.eventually (eventually_ge_atTop (R+c.r))] with n hn
  have hh := hf n R (by linarith [c.hr])
  have hp {t : ℝ} (ht : t ∈ Icc (-R) 0) := (h n).window (he n) hμ hn ht
  refine ⟨hh.restrict (by linarith [c.hr]) (by linarith) le_rfl,?_⟩
  intro t ht
  rcases le_total t 0 with ht'|ht'
  · exact le_max_of_le_left (hp ⟨ht.1,ht'⟩)
  · have hg := (d n).law_bounds.grow (hh.restrict (by linarith [c.hr]) ht' ht.2)
      (show t-0 ≤ R by simpa using ht.2)
    exact le_max_of_le_right (hg.trans (mul_le_mul_of_nonneg_left
      (hp (right_mem_Icc.mpr (by linarith))) (grow_pos _ _).le))

theorem record_limit (hμ : 0 ≤ μ) (hd : Tendsto l along atTop)
    (hf : ∀ n, Forward (d n).run (x n) (-(l n)))
    (h : ∀ n, Record μ (x n) 0 (l n)) (he : ∀ n, ‖x n 0‖ = 1)
    (hn : Tendsto (fun n => (d n).ν) along (𝓝 0)) :
    ∃ η y, Limit d x η y ∧ PastRecord μ y ∧
      ExactEntire η (Envelope.chooseCoeff p.bounds η y) p.bounds y := by
  obtain ⟨η,y,hh⟩ := trial_limit (evolving_tight (trial_record_bounds hμ hd hf h he))
    tendsto_const_nhds hn
  have hy : ‖y 0‖ = 1 := tendsto_nhds_unique (hh.path.at_point 0).norm
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he n).symm))
  refine ⟨η,y,hh,⟨by rw [hy]; exact one_pos,?_⟩,hh.reg.clocks,
    Envelope.chosen_bounds _ hh.reg.clocks _,Envelope.chosen_gate _ _ _,?_⟩
  · intro v hv
    apply le_of_tendsto_of_tendsto (((hh.path.at_point v).norm).const_mul _) (hh.path.at_point 0).norm
    filter_upwards [hd.eventually (eventually_ge_atTop (-v))] with n hn'
    simpa only [zero_add] using (h n).2 v ⟨by linarith,hv⟩
  · intro a z haz
    apply ExactOn.sol (hh.equation _)
    filter_upwards [hd.eventually (eventually_ge_atTop (-a))] with n hn'
    exact (hf n z (by linarith)).restrict (by linarith) haz le_rfl

end Asymptotic

end CyclicDelay
