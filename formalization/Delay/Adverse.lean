module

public import Delay.RepresentSign

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Asymptotic
open Variation

variable {p : Parameters} {d : ℕ → Trial c p} {x : ℕ → Curve c} {η : Arguments c}
  {y : Curve c} {s t σ : ℝ} {i : Row c} {u v : ℕ → ℝ}

abbrev cost (d : Trial c p) := Real.sqrt d.ν

theorem cost_bound (d : Trial c p) : 0 ≤ cost d := Real.sqrt_nonneg _

theorem cost_limit (h : Tendsto (fun n => (d n).ν) along (𝓝 0)) :
    Tendsto (fun n => cost (d n)) along (𝓝 0) := by
  simpa only [cost,Real.sqrt_zero] using h.sqrt

namespace Limit

variable (h : Limit d x η y)
include h

theorem at_cut (t : ℝ) : Frame (fun n => (d n).η) x (fun _ => t) η y t :=
  ⟨tendsto_const_nhds,fun i => (h.clocks i).at_point t,h.path⟩

theorem favorable_near (hz : y s i = 0) (hσ : |σ| = 1) (hd : σ*drive η y i s < 0) :
    ∃ l r, s ∈ Ioo l r ∧ ∀ᶠ n in along, ∀ᵐ v, v ∈ Icc l r →
      σ*(d n).mainTerm True (x n) i v ≤ 0 := by
  have hc : Envelope.cap p.bounds σ (y s i) (if True then 0 else Envelope.left y i s)
      (drive η y i s) < 0 := by
    rw [hz]
    exact Envelope.cap_negative hσ (by simp) hd
  obtain ⟨l,r,hs,he⟩ := (h.speed True σ i).near (t := s) (P := fun a => a < 0) (by
    have hv := continuous_coord y i
    have hr := h.reg.clocks.continuous_drive y i
    simp only [ite_true]
    unfold Envelope.cap Envelope.center Envelope.width
    fun_prop) (gt_mem_nhds (by simpa using hc))
  refine ⟨l,r,hs,?_⟩
  filter_upwards [he] with n hn
  filter_upwards [Envelope.trial_cap (d n) True (x n) i hσ] with w hw
  exact fun hv => hw.trans (hn _ hv).le

/-- The discarded reverse and forcing integrals together cannot finance
even one retained sample of the wrong sign after a reversal. -/
theorem adverse (hr : ∀ᶠ n in along, (d n).run (x n) (t-c.r) t)
    (hy : segment y t ≠ 0) (hz : y s i = 0)
    (hσ : |σ| = 1) (hd : σ*drive η y i s < 0)
    (hu : Tendsto u along (𝓝 s)) (hv : Tendsto v along (𝓝 s))
    (hh : ∀ᶠ n in along, (d n).η.read i t ≤ u n ∧ u n ≤ v n ∧ v n ≤ t ∧
      σ*x n (u n) i < 0 ∧ cost (d n)*‖segment (x n) t‖ < σ*x n (v n) i) :
    False := by
  obtain ⟨l,r,hs,he⟩ := h.favorable_near hz hσ hd
  obtain ⟨B,_,hB⟩ := h.path.history.bounded (continuous_segment y) (t-c.r) t
  have hc := ((cost_limit h.small).const_mul 2).mul_const B
  rw [mul_zero,zero_mul] at hc
  obtain ⟨n,hsol,h₁,h₂,h₃,h₄,h₅,h₆⟩ := (hr.and (hh.and (he.and (hB.and
    ((hu.eventually_const_lt hs.1).and ((hv.eventually_lt_const hs.2).and
      (hc.eventually_lt (h.at_cut t).norm (norm_pos_iff.mpr hy)))))))).exists
  obtain ⟨ha,huv,ht,hneg,hpos⟩ := h₁
  have hl : t-c.r ≤ u n := by linarith [((d n).η.band i t).1]
  have hn := Trial.increment hsol True i hσ hl huv ht hl (fun _ => ha) ht
    (fun _ h' => h₃ _ (Icc_subset_Icc hl ht h'))
    (h₂.mono fun _ h' hm => h' (Icc_subset_Icc h₄.le h₅.le hm))
  have hcost : 2*(d n).ν*B ≤ cost (d n)*‖segment (x n) t‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h₆.le (cost_bound (d n)))
    rw [show cost (d n)*(2*cost (d n)*B) = 2*cost (d n)^2*B by ring,cost,
      Real.sq_sqrt (d n).budget]
  linarith only [hneg,hpos,hn,hcost]

end Limit
end Asymptotic

end CyclicDelay
