module

public import Delay.Trial

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Trial

variable {p : Parameters} {x : Curve c} {a z s t w σ B C : ℝ} {i : Row c}

variable (d : Trial c p)

/-- Ignore the reverse term on intervals where it can be charged
against the integral budget. -/
def mainTerm (drop : Prop) (x : Curve c) (i : Row c) (v : ℝ) :=
  d.q.a i v*x v i + backCoeff d.q i v*(if drop then 0 else x v (previous i)) +
    d.q.b i v*drive d.ξ x i v

def charge (drop : Prop) (i : Row c) (v : ℝ) :=
  (if drop then backCoeff d.q i v else 0) + d.E v

theorem charge_int (drop : Prop) (i : Row c) (s t : ℝ) :
    IntervalIntegrable (d.charge drop i) volume s t := by
  unfold charge
  by_cases h : drop
  · simpa only [ite_eq_left h] using
      ((d.bounds.backCoeff i).integrable s t).add (d.errors.integrable s t)
  · simpa only [ite_eq_right h,zero_add] using d.errors.integrable s t

theorem charge_le (drop : Prop) (i : Row c) (hl : w-c.r ≤ s)
    (hdrop : drop → d.η.read i w ≤ s) (hst : s ≤ t) (ht : t ≤ w) :
    (∫ v in s..t, d.charge drop i v) ≤ 2*d.ν := by
  have he := d.error_small w hl hst ht
  by_cases h : drop
  · simp only [charge,ite_eq_left h,intervalIntegral.integral_add
      ((d.bounds.backCoeff i).integrable _ _) (d.errors.integrable _ _)]
    linarith [d.reverse_small i w (hdrop h) hst ht]
  · simp only [charge,ite_eq_right h,zero_add]
    linarith [d.budget]

theorem law_le (drop : Prop) (x : Curve c) (i : Row c) (hσ : |σ| = 1) :
    ∀ᵐ v, ‖segment x v‖ ≤ B →
      σ*d.law v (segment x v) i ≤ σ*d.mainTerm drop x i v + d.charge drop i v*B := by
  filter_upwards [(d.ctrl i).2,d.errors.2,(d.bounds.backCoeff i).2] with v hu he hb
  intro hh
  have h₁ : σ*(d.u i v*d.E v*‖segment x v‖) ≤ d.E v*B := by
    apply (le_abs_self _).trans
    rw [abs_mul,hσ,one_mul,abs_mul,abs_mul,abs_of_nonneg he.1,
      abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul (mul_le_of_le_one_left he.1 (abs_le.mpr hu)) hh (norm_nonneg _) he.1
  have h₂ : σ*(backCoeff d.q i v*x v (previous i)) ≤ backCoeff d.q i v*B := by
    apply (le_abs_self _).trans
    rw [abs_mul,hσ,one_mul,abs_mul,abs_of_nonneg hb.1]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (x v) (previous i)).trans
      ((norm_now_le x v).trans hh)) hb.1
  rw [law,controlled,rhs_segment,mainTerm,charge]
  by_cases h : drop <;> simp only [h,↓reduceIte] <;> linarith

variable {d}

/-- Transfer a bound on a signed main term to a bound on the increment.
No exceptional times are removed from the endpoints. -/
theorem increment (hx : d.run x a z) (drop : Prop) (i : Row c) (hσ : |σ| = 1)
    (ha : a ≤ s) (hst : s ≤ t) (hz : t ≤ z)
    (hl : w-c.r ≤ s) (hdrop : drop → d.η.read i w ≤ s) (ht : t ≤ w)
    (hb : ∀ v ∈ Icc s t, ‖segment x v‖ ≤ B)
    (hm : ∀ᵐ v, v ∈ Icc s t → σ*d.mainTerm drop x i v ≤ C) :
    σ*(x t i-x s i) ≤ (t-s)*C + 2*d.ν*B := by
  have hc := d.charge_int drop i s t
  have hs := d.law_bounds.integrable x i s t
  have he : (∫ v in s..t, σ*d.law v (segment x v) i) ≤
      ∫ v in s..t, C + d.charge drop i v*B := by
    apply intervalIntegral.integral_mono_ae_restrict hst (hs.const_mul _)
      (intervalIntegrable_const.add (hc.mul_const _))
    change ∀ᵐ v ∂volume.restrict (Icc s t), σ*d.law v (segment x v) i ≤ C + d.charge drop i v*B
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [d.law_le (B := B) drop x i hσ,hm] with v hh hv
    exact fun hv' => (hh (hb v hv')).trans (add_le_add (hv hv') le_rfl)
  rw [intervalIntegral.integral_const_mul,(hx.restrict ha hst hz).integral,
    intervalIntegral.integral_add intervalIntegrable_const (hc.mul_const _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_mul_const] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (d.charge_le drop i hl hdrop hst ht) ((norm_nonneg _).trans (hb s (left_mem_Icc.mpr hst)))))

end Trial

end CyclicDelay
