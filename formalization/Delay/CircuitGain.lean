module

public import Delay.LogGain

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c}
  {a z s t K D σ μ : ℝ} {T : ℕ → ℝ} {k : ℕ}

namespace Chain

theorem vector_head (hη : Clocks η) (x : Curve c) (s : ℝ) :
    vector hη x 0 (clockSum η s) = coord₀ x s := vector_at hη x (first c) s

theorem Alt.to_parameter (hη : Clocks η) (h : Alt (coord₀ x) a z σ k T) :
    Alt (vector hη x 0) (clockSum η a) (clockSum η z) σ k (clockSum η ∘ T) ∧
      logSum (vector hη x 0) k (clockSum η ∘ T) = logSum (coord₀ x) k T := by
  constructor
  · simpa only [mul_one] using h.transfer (g := vector hη x 0)
      hη.clockSum_strict abs_one (fun i hi => by rw [mul_one,vector_head]; exact h.positive i hi)
  · simp only [logSum,Function.comp_apply,vector_head]

theorem Alt.from_last (hη : Clocks η)
    (h : Alt (vector hη x c.m) (clockSum η a) (clockSum η z) σ k T) :
    ∃ U, Alt (coord₀ x) (circuit η a) (circuit η z) (σ*c.δ) k U ∧
      logSum (coord₀ x) k U = logSum (vector hη x c.m) k T := by
  let ρ := hη.total.symm.trans hη.circuitIso
  have he (r : ℝ) : ρ (clockSum η r) = circuit η r :=
    congrArg hη.circuitIso (hη.total.symm_apply_apply r)
  have hh (u : ℝ) : vector hη x c.m u = c.δ*coord₀ x (ρ u) := by
    obtain ⟨r,rfl⟩ := hη.clockSum_onto u
    rw [vector_end,he]; rfl
  refine ⟨ρ ∘ T,?_,?_⟩
  · rw [← he a,← he z]
    apply h.transfer ρ.strictMono (delta_modulus c)
    intro i hi
    rw [mul_assoc,← hh]
    exact h.positive i hi
  · unfold logSum
    apply Finset.sum_congr rfl
    intro i _
    rw [hh,abs_mul,delta_modulus,one_mul,Function.comp_apply]

/-- The score uses the earliest allowed time, so a weighted bound on the
entire past bounds it above. -/
def weightedLog (μ : ℝ) (η : Arguments c) (x : Curve c) (s : ℝ) (k : ℕ) (T : ℕ → ℝ) : ℝ :=
  logSum (coord₀ x) k T + k*(μ*circuit η s)

theorem weightedLog_le {B : ℝ} (hm : 0 ≤ μ) (hb : ∀ u ≤ s, Real.exp (μ*u)*‖x u‖ ≤ B)
    (ht : Alt (coord₀ x) (circuit η s) s σ k T) :
    weightedLog μ η x s k T ≤ k*Real.log B := by
  have hc (i) (hi : i < k) :
      Real.log |coord₀ x (T i)| + μ*circuit η s ≤ Real.log B := by
    have he : Real.exp (μ*circuit η s)*|coord₀ x (T i)| ≤ B := by
      apply le_trans _ (hb _ (ht.inside i hi).2.le)
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (ht.inside i hi).1.le hm)) (norm_le_pi_norm (x (T i)) (first c))
          (abs_nonneg _) (Real.exp_pos _).le
    have hp := abs_pos.mpr (ht.ne hi)
    have hh := Real.log_le_log (mul_pos (Real.exp_pos _) hp) he
    rwa [Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_exp,add_comm] at hh
  simpa only [weightedLog,logSum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.range k) fun i hi =>
      hc i (Finset.mem_range.mp hi)

end Chain

open Chain

def spanLimit (c : Cycle) := c.m*(breadth c+breadth c)

theorem ExactEntire.circuit_gain (h : ExactEntire η q b x)
    (hK : Reduces c b (breadth c) K)
    (hd : 1 ≤ D) (hk : 2*K*D*spanLimit c+1 ≤ k)
    (hμ : 0 ≤ μ) (hd' : μ*breadth c ≤ Real.log D-Real.log K)
    (hs : circuit η s < s) (ho : Osc (coord₀ x) s)
    (ht : Alt (coord₀ x) (circuit η s) s σ k T) :
    ∃ U, Alt (coord₀ x) (circuit η (circuit η s)) (circuit η s) (σ*c.δ) k U ∧
      weightedLog μ η x s k T + 1 ≤ weightedLog μ η x (circuit η s) k U := by
  have he := h.on_interval ((circuit_band η (circuit η s)).2.trans hs.le)
  have hl : s-circuit η s ≤ breadth c := by linarith [(circuit_band η s).1]
  obtain ⟨Y,hY⟩ := hK.2 he le_rfl hs.le le_rfl hl
  have h₀ := (h.osc_zeros (h.osc_zeros ho).2).1
  have hz (i : ℕ) (hi : i < c.m) : vector h.clocks x i (clockSum η (circuit η s)) = 0 :=
    (vector_at _ _ ⟨i,hi⟩ _).trans (congrFun h₀ _)
  obtain ⟨ha,hlog⟩ := ht.to_parameter h.clocks
  have hh : 2*K*D*(clockSum η s - clockSum η (circuit η s))+1 ≤ k := by
    have hp := hK.1
    exact (add_le_add (mul_le_mul_of_nonneg_left (clockSum_span η hl) (by positivity))
      le_rfl).trans hk
  obtain ⟨W,hW,hw⟩ := hY.gain hz ha hd hh (le_trans (by decide : 1 ≤ 2) c.hm)
  obtain ⟨U,hU,hu⟩ := Alt.from_last h.clocks hW
  refine ⟨U,hU,?_⟩
  rw [hlog] at hw
  rw [weightedLog,weightedLog,hu]
  have hf := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (show circuit η s - circuit η (circuit η s) ≤ breadth c from
      by linarith [(circuit_band η (circuit η s)).1]) hμ).trans hd') (Nat.cast_nonneg k)
  linarith only [hf,hw]

end CyclicDelay
