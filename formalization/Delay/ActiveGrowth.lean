module

public import Delay.NoExt

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c}
  {i : Row c} {a z u t C K B : ℝ}

def ActiveBound (η : Arguments c) (x : Curve c) (t B : ℝ) :=
  ∀ i r, r ∈ Icc (η.read i t) t → |x r i| ≤ B

theorem ActiveBound.now (hb : ActiveBound η x t B) : ‖x t‖ ≤ B := by
  have hh (i) := hb i _ ⟨sub_nonpos.mp (η.band i t).2,le_rfl⟩
  exact (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hh (first c)))).mpr hh

theorem activeBound_history (η : Arguments c) (x : Curve c) (t : ℝ) :
    ActiveBound η x t ‖segment x t‖ := by
  intro i v hv
  let θ : Window c := ⟨v-t,⟨(η.band i t).1.trans (sub_le_sub hv.1 le_rfl),
    sub_nonpos.mpr hv.2⟩⟩
  have hh := norm_coord_le (segment x t) θ i
  change ‖x (t+(v-t)) i‖ ≤ _ at hh
  rw [add_sub_cancel] at hh
  exact hh

open Variation in
theorem ExactOn.active_forward (h : ExactOn η q b x a z)
    (hb : ActiveBound η x a B) (ht : t ∈ Icc a z) :
    ‖x t‖ ≤ B*Real.exp (4*b.M*(t-a+c.r)) := by
  have hB := (norm_nonneg _).trans hb.now
  rcases hB.eq_or_lt with he|hp
  · subst B
    have hh := h.restrict le_rfl ht.1 ht.2
    have hn : ¬Active η x a := inactive_iff.mpr fun i r hr => abs_nonpos_iff.mp (hb i r hr)
    have hz : x t = 0 := by
      by_contra hne
      exact hn ((move_common hh).active (active_now hne _))
    simp [hz]
  let ε := B * Real.exp (-(4*b.M*(a-c.r)))
  have he : 0 < ε := mul_pos hp (Real.exp_pos _)
  have hh := move_barrier (h.restrict le_rfl ht.1 ht.2) he
    (common_feasible η a) (common_feasible η t) (fun _ => ht.1)
    (fun _ => le_rfl) (fun _ => le_rfl)
  have h₀ : barrier b ε (a-c.r) = B := by
    simp [barrier,ε,mul_assoc,← Real.exp_add]
  have ht' : barrier b ε t = B*Real.exp (4*b.M*(t-a+c.r)) := by
    unfold barrier ε
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  rw [← ht']
  apply (pi_norm_le_iff_of_nonneg (barrier_pos b he t).le).mpr
  intro i
  by_contra! hn
  obtain ⟨p,hp'⟩ := hh.active ⟨entry x i t,(mem_entry _ _ _ _ _ _).mpr
    ⟨⟨(common_feasible _ _).valid _,le_rfl⟩,hn⟩⟩
  have hv : p.time ∈ Icc (η.read p.row a) a := hp'.1.1
  have he' : a-c.r ≤ p.time := by linarith [hv.1,(η.band p.row a).1]
  apply hp'.2.not_ge
  rw [hp'.1.2]
  exact (hb _ _ hv).trans (h₀.symm.trans_le (barrier_mono b he he'))

theorem integral_back_estimate {f : ℝ → ℝ} (ht : t ≤ z) (hc : 0 ≤ C)
    (h : ∀ᵐ r, r ∈ Ioc t z → ‖f r‖ ≤ K*(Real.exp (2*K*(z-r))*C)) :
    ‖∫ r in t..z, f r‖ ≤ Real.exp (2*K*(z-t))*(C/2) := by
  let g := fun r => K*(Real.exp (2*K*(z-r))*C)
  have hi : IntervalIntegrable g volume t z :=
    (continuous_const.mul
      (((continuous_const.mul (continuous_const.sub continuous_id)).rexp).mul continuous_const)
        : Continuous g).intervalIntegrable _ _
  have hd (r : ℝ) (_ : r ∈ uIcc t z) :
      HasDerivAt (fun s => -(Real.exp (2*K*(z-s))*(C/2))) (g r) r := by
    have he := ((((hasDerivAt_id' r).const_sub z).const_mul (2*K)).exp.mul_const (C/2)).neg
    convert he using 1
    unfold g
    ring
  apply (intervalIntegral.norm_integral_le_of_norm_le ht h hi).trans
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,sub_neg_eq_add]
  exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))

theorem ExactOn.identity_rhs (h : ExactOn η q b x a z) (hi : IdentityClocks η) (j : Row c) :
    ∀ᵐ r, |rhs q η r (segment x r) j| ≤ 3*b.M*‖x r‖ := by
  filter_upwards [h.row_ae j] with r hr
  obtain ⟨ha,hb,hc,_⟩ := hr
  have he (y : ℝ) (hy : |y| ≤ b.M) (i : Row c) : |y*x r i| ≤ b.M*‖x r‖ := by
    rw [abs_mul]
    exact mul_le_mul hy (norm_le_pi_norm (x r) i) (abs_nonneg _) b.pos.le
  rw [rhs_segment,drive,hi,mul_left_comm (q.b _ _)]
  apply (abs_add_le _ _).trans
  rw [abs_mul (rowSign j),rowSign_abs,one_mul]
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  exact (add_le_add (add_le_add (he _ ha j) (he (backCoeff q j r) (abs_le.mpr ⟨by linarith [hc.1,b.pos],hc.2⟩) (previous j)))
    (he (q.b j r) (abs_le.mpr ⟨by linarith [hb.1,b.hβ,b.pos],hb.2⟩) (sender j))).trans (by linarith)

theorem ExactOn.identity_back (h : ExactOn η q b x a z) (hi : IdentityClocks η)
    (ht : t ∈ Icc a z) : ‖x t‖ ≤ Real.exp (6*b.M*(z-t))*(2*‖x z‖) := by
  let K := 3*b.M
  let w (r : ℝ) := Real.exp (2*K*(z-r))
  have hw (r) : 0 < w r := Real.exp_pos _
  have hc : Continuous (fun r => (w r)⁻¹*‖x r‖) :=
    (((continuous_const.mul (continuous_const.sub continuous_id)).rexp).inv₀
      (fun _ => (hw _).ne')).mul x.continuous.norm
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ hc.continuousOn
  let C := (w v)⁻¹*‖x v‖
  have hp : 0 ≤ C := mul_nonneg (inv_nonneg.mpr (hw _).le) (norm_nonneg _)
  have hg (u) (hu : u ∈ Icc a z) : ‖x u‖ ≤ w u*C :=
    (inv_mul_le_iff₀ (hw u)).mp (hm hu)
  have he : ‖x v‖ ≤ ‖x z‖ + w v*(C/2) := by
    apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _)
      (mul_nonneg (hw _).le (by positivity)))).mpr
    intro i
    have hb := integral_back_estimate (f := fun u => rhs q η u (segment x u) i) hv.2 hp
      (K := K) (by
        filter_upwards [h.identity_rhs hi i] with u hu
        exact fun hr => hu.trans (mul_le_mul_of_nonneg_left
          (hg _ ⟨hv.1.trans hr.1.le,hr.2⟩) (mul_nonneg (by norm_num) b.pos.le)))
    rw [(h.sol.restrict hv.1 hv.2 le_rfl).integral] at hb
    rw [norm_sub_rev] at hb
    exact (norm_le_insert' _ _).trans (add_le_add (norm_le_pi_norm (x z) i) hb)
  have hC : C ≤ 2*‖x z‖ := by
    have h₁ : 1 ≤ w v := Real.one_le_exp_iff.mpr
      (mul_nonneg (by unfold K; have := b.pos; positivity) (sub_nonneg.mpr hv.2))
    have h₂ : w v*C = ‖x v‖ := mul_inv_cancel_left₀ (hw v).ne' _
    have h₃ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg (x z))
    apply le_of_mul_le_mul_left _ (hw v)
    linarith
  rw [show 6*b.M = 2*K by unfold K; ring]
  exact (hg t ht).trans (mul_le_mul_of_nonneg_left hC (hw _).le)


/-- No extinction in either alternative in the admissible class. -/
theorem ExactOn.active_later (h : ExactOn η q b x a z)
    (hc : IdentityClocks η ∨ ∀ t, circuit η t < t)
    (ha : Active η x a) : Active η x z := by
  by_contra hn
  rcases hc with hi|hg
  · have he : x z = 0 := by
      funext i
      exact inactive_iff.mp hn i _ ⟨sub_nonpos.mp (η.band _ _).2,le_rfl⟩
    have hv := h.identity_back hi (left_mem_Icc.mpr h.sol.1)
    rw [he,norm_zero,mul_zero,mul_zero] at hv
    have hv' := norm_le_zero_iff.mp hv
    obtain ⟨i,u,hu,hu'⟩ := active_iff.mp ha
    rw [hi] at hu
    exact hu' (by rw [le_antisymm hu.2 hu.1,hv']; rfl)
  · have hh := isCompact_Icc (a := a) (b := z) |>.inter_right (active_open h.clocks x).isClosed_compl
    obtain ⟨t,⟨ht,ht'⟩,hm⟩ := hh.exists_isMinOn
      ⟨z,right_mem_Icc.mpr h.sol.1,hn⟩ continuous_id.continuousOn
    have hl : a < t := ht.1.lt_of_ne (fun he => ht' (he ▸ ha))
    obtain ⟨r,hr,hu,hv⟩ := ((h.gap_inactive_left hl ht.2 ht' (hg t)).and (Ioo_mem_nhdsLT hl)).exists
    exact hv.not_ge (hm (a := r) ⟨⟨hu.le,hv.le.trans ht.2⟩,hr⟩)

end CyclicDelay
