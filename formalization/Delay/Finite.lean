module

public import Delay.CircuitGain

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c}
  {μ a t s : ℝ} {k : ℕ}

open Chain

theorem weighted_past_extend
    (h : ∃ B : ℝ, ∀ u ≤ (0:ℝ), Real.exp (μ*u)*‖x u‖ ≤ B) (s : ℝ) :
    ∃ B : ℝ, ∀ u ≤ s, Real.exp (μ*u)*‖x u‖ ≤ B := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨C,hC⟩ := isCompact_Icc (a := (0:ℝ)) (b := s) |>.bddAbove_image
    (f := fun t => Real.exp (μ*t)*‖x t‖)
    (((continuous_const.mul continuous_id).rexp.mul x.continuous.norm).continuousOn)
  refine ⟨max B C,fun u hu => ?_⟩
  rcases le_total u 0 with h'|h'
  · exact (hB u h').trans (le_max_left _ _)
  · exact (hC (mem_image_of_mem _ (show u ∈ Icc (0:ℝ) s from ⟨h',hu⟩))).trans (le_max_right _ _)

def scores (η : Arguments c) (x : Curve c) (μ t : ℝ) (k : ℕ) : Set ℝ :=
  {r | ∃ s ≤ t, circuit η s < s ∧ Osc (coord₀ x) s ∧
    ∃ σ T, Alt (coord₀ x) (circuit η s) s σ k T ∧ r = weightedLog μ η x s k T}

theorem ExactEntire.scores_nonempty (h : ExactEntire η q b x) (hs : circuit η s < s)
    (ho : Osc (coord₀ x) s) (μ : ℝ) (k : ℕ) : (scores η x μ s k).Nonempty := by
  have hn := (h.osc_zeros ho).2
  have hh := h.clocks.circuit_strict hs
  rcases hn with hl|hr
  · obtain ⟨T,ht⟩ := alt_left hl hh abs_one k
    exact ⟨_,_,hs.le,hh,.inl hl,_,T,ht,rfl⟩
  · obtain ⟨T,ht⟩ := alt_right hr hs abs_one k
    exact ⟨_,_,le_rfl,hs,ho,_,T,ht,rfl⟩

theorem scores_bounded (η : Arguments c) (hμ : 0 ≤ μ)
    (hb : ∃ B : ℝ, ∀ u ≤ (0:ℝ), Real.exp (μ*u)*‖x u‖ ≤ B) (s : ℝ) (k : ℕ) :
    BddAbove (scores η x μ s k) := by
  obtain ⟨B,hB⟩ := weighted_past_extend hb s
  refine ⟨k*Real.log B,?_⟩
  rintro r ⟨v,hv,_,_,_,T,hT,rfl⟩
  exact weightedLog_le hμ (fun u hu => hB u (hu.trans hv)) hT

/-- A single supremum handles both possible behaviors of the earlier
circuit times, including convergence to a common fixed time. -/
theorem ExactEntire.no_osc (h : ExactEntire η q b x) (hμ : 0 ≤ μ)
    (hb : ∃ B : ℝ, ∀ u ≤ (0:ℝ), Real.exp (μ*u)*‖x u‖ ≤ B)
    (hs : circuit η s < s) : ¬Osc (coord₀ x) s := by
  intro ho
  obtain ⟨P,hP⟩ := reduction c b (breadth c)
  let D := P*Real.exp (μ*breadth c)
  have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le hP.1
    (Real.one_le_exp_iff.mpr (mul_nonneg hμ (breadth_pos c).le))
  have hd' : μ*breadth c ≤ Real.log D - Real.log P := by
    unfold D
    rw [Real.log_mul (zero_lt_one.trans_le hP.1).ne' (Real.exp_pos _).ne',Real.log_exp]
    linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (2*P*D*spanLimit c+1)
  let S := scores η x μ s k
  have hn : S.Nonempty := h.scores_nonempty hs ho μ k
  have hbounded : BddAbove S := scores_bounded η hμ hb s k
  obtain ⟨r,⟨v,hv,hg,hv',σ,T,hT,rfl⟩,hr⟩ := exists_lt_of_lt_csSup hn
    (show sSup S-1 < sSup S by linarith)
  obtain ⟨U,hU,hgain⟩ := h.circuit_gain hP hd hk.le hμ hd' hg hv' hT
  have hmem : weightedLog μ η x (circuit η v) k U ∈ S :=
    ⟨_,hg.le.trans hv,h.clocks.circuit_strict hg,(h.osc_zeros hv').2,_,_,hU,rfl⟩
  exact hr.not_ge (le_sub_iff_add_le.mpr (hgain.trans (le_csSup hbounded hmem)))

theorem ExactEntire.count_finite (h : ExactEntire η q b x) (hμ : 0 ≤ μ)
    (hb : ∃ B : ℝ, ∀ u ≤ (0:ℝ), Real.exp (μ*u)*‖x u‖ ≤ B) (s : ℝ) :
    Variation.count (Variation.atTime η x s) < ⊤ := by
  by_contra hf
  obtain ⟨u,_,hu,ho⟩ := Variation.osc_of_infinite
    (h.on_interval (circuit_band η s).2) le_rfl hf
  exact h.no_osc hμ hb hu ho

namespace Variation

theorem graphIndex_finite (hη : Clocks η) (hb : BoundedBy q b) (hg : Gated η q) :
    PastFinite (Solves (rhs q η)) (graphIndex η) := by
  intro x he hbound s
  have hh := ExactEntire.mk hη hb hg he
  have hf := hh.count_finite (le_refl (0:ℝ)) (by simpa [BackwardBounded] using hbound) s
  rw [graphIndex_segment,score]
  split
  · exact ENat.add_lt_top.mpr ⟨hf,by simp⟩
  · simp

theorem graphIndex_basic (hη : Clocks η) (hb : BoundedBy q b) (hg : Gated η q) :
    Basic (Solves (rhs q η)) η (graphIndex η) :=
  ⟨graphIndex_nonincrease hη hb hg,graphIndex_finite hη hb hg,_,
    mul_pos (by norm_num) (breadth_pos c),graphIndex_drop hη hb hg⟩

end Variation

end CyclicDelay
