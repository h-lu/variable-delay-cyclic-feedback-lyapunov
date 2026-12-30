module

public import Delay.Cone

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


/-! Numerical constants for the splitting estimates. They only use the
uniform choices and the original upper coefficient bound. -/

structure Rates (p : Parameters) (k : Constants) (w : RankBounds) : Prop where
  delay : 0 < k.D
  positive : 0 < k.gain (2*k.D)

variable {p : Parameters} {k : Constants} {w : RankBounds}

theorem Uniform.rates (h : Uniform c p k) (w : RankBounds) : Rates p k w :=
  ⟨h.2.1,h.2.2.2.2.2 _ (by have := h.2.1; positivity)⟩

namespace Separation

def δ (w : RankBounds) := min w.κ (1/2)
def G (p : Parameters) (k : Constants) := grow (4*p.bounds.M) (2*k.D)
def R (p : Parameters) (k : Constants) := G p k / k.gain (2*k.D)
def A (p : Parameters) (k : Constants) (w : RankBounds) := R p k / δ w + 1
def rate (p : Parameters) (k : Constants) (w : RankBounds) :=
  Real.log (1 + δ w / A p k w) / k.D
def prefactor (p : Parameters) (k : Constants) (w : RankBounds) :=
  A p k w * R p k * R p k / δ w
def L (p : Parameters) (k : Constants) (w : RankBounds) :=
  (A p k w + R p k + prefactor p k w) * Real.exp (rate p k w * (3*k.D))
def decay (p : Parameters) (k : Constants) (w : RankBounds) (d : ℝ) :=
  L p k w * Real.exp (-rate p k w*d)

theorem δpos (w : RankBounds) : 0 < δ w := lt_min w.positive.2.1 (by norm_num)
theorem δκ (w : RankBounds) : δ w ≤ w.κ := min_le_left _ _
theorem δlt (w : RankBounds) : δ w < 1 := (min_le_right _ _).trans_lt (by norm_num)
theorem Gpos (p : Parameters) (k : Constants) : 0 < G p k := grow_pos _ _

end Separation

open Separation

namespace Rates
variable (r : Rates p k w)
include r

theorem two : 0 < 2*k.D := by have := r.delay; positivity

theorem Rpos : 0 < R p k := div_pos (Gpos _ _) r.positive
theorem Apos : 0 < A p k w := add_pos (div_pos r.Rpos (δpos _)) one_pos
theorem rate_pos : 0 < rate p k w :=
  div_pos (Real.log_pos (lt_add_of_pos_right _ (div_pos (δpos _) r.Apos))) r.delay

theorem step : Real.exp (rate p k w*k.D) = 1 + δ w / A p k w := by
  rw [rate,div_mul_cancel₀ _ r.delay.ne',Real.exp_log (add_pos one_pos (div_pos (δpos _) r.Apos))]

theorem pref_pos : 0 < prefactor p k w :=
  div_pos (mul_pos (mul_pos r.Apos r.Rpos) r.Rpos) (δpos _)

theorem sum_pos : 0 < A p k w + R p k + prefactor p k w :=
  add_pos (add_pos r.Apos r.Rpos) r.pref_pos

theorem Lpos : 0 < L p k w := mul_pos r.sum_pos (Real.exp_pos _)

theorem decay_pos (d : ℝ) : 0 < decay p k w d := mul_pos r.Lpos (Real.exp_pos _)

theorem local_le {d u : ℝ} (hd : d ≤ u+3*k.D) :
    (A p k w + R p k + prefactor p k w) * Real.exp (-rate p k w*u) ≤ decay p k w d := by
  rw [decay,L,mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith [mul_le_mul_of_nonneg_left hd r.rate_pos.le])) r.sum_pos.le

theorem short {d : ℝ} (hd : d ≤ 3*k.D) :
    A p k w + R p k + prefactor p k w ≤ decay p k w d := by
  simpa using r.local_le (u := 0) (d := d) (by simpa)

theorem A_le_L : A p k w ≤ L p k w := by
  have hh := r.short (d := 0) (by have := r.delay; positivity)
  simp [decay] at hh
  linarith [r.Rpos,r.pref_pos]

theorem decay_zero : Tendsto (decay p k w) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_const_nhds.neg.neg_mul_atTop (neg_neg_of_pos r.rate_pos) tendsto_id)
  unfold decay
  simpa [Function.comp_def] using he.const_mul (L p k w)

end Rates

theorem System.rates (H : System c p k w) : Rates p k w := H.uniform.rates w


end CyclicDelay
