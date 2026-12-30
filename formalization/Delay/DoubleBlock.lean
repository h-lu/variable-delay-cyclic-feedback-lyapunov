module

public import Delay.DoubleGain

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Prescribe

variable {η : Arguments c} {j : Row c} {t s v h b : ℝ}

def twoP (hη : Clocks η) (j : Row c) (hh : 0 < h) (b v t : ℝ) : Smooth :=
  response c t (-1) (η.read (first c) t) (twoF η j hh b v t) (twoF_cont hη j hh b v t)

theorem twoMargin_one (h b : ℝ) : twoMargin h b ≤ 1 := min_le_left _ _

theorem twoMargin_h (h b : ℝ) : twoMargin h b ≤ h :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

theorem twoP_left (hη : Clocks η) (ht : DoubleSlot η j h b v t)
    (hh : 0 < h) (hb : 0 < b) (hs : s ≤ η.read (first c) t-h) :
    (twoP hη j hh b v t).val s ≤ -twoMargin h b := by
  have hb' : -1 ≤ -twoMargin h b := neg_le_neg (twoMargin_one h b)
  rcases le_total (5*c.r) |s-t| with hfar|hfar
  · unfold twoP
    rw [response_shell _ _ _ _ _ _ hfar]
    exact hb'
  let w := η.read (first c) t
  have hw : s ≤ w-h := hs
  have hlow (r : ℝ) (hr : r ∈ Icc s w) : b^2 ≤ twoF η j hh b v t r := by
    rw [abs_le] at hfar
    apply twoF_pre hη ht hh hb
    exact ⟨by linarith [hr.1],hr.2.trans (le_add_of_nonneg_right hh.le)⟩
  have hi := integral_lower (twoF_cont hη j hh b v t) hw
    (show w-h ≤ w by linarith) le_rfl
    (fun r hr => (sq_nonneg b).trans (hlow _ hr))
    (fun r hr => hlow _ ⟨hw.trans hr.1,hr.2⟩)
  rw [sub_sub_cancel] at hi
  apply blend_upper (innerCut c) t hb'
  change (∫ r in w..s, twoF η j hh b v t r) ≤ _
  rw [intervalIntegral.integral_symm s w]
  exact neg_le_neg (((min_le_right _ _).trans (min_le_left _ _)).trans hi)

theorem twoP_mid (hη : Clocks η) (ht : DoubleSlot η j h b v t)
    (hh : 0 < h) (hb : 0 < b) (hs : |s-t| ≤ h) : 1 ≤ (twoP hη j hh b v t).val s := by
  let w := η.read (first c) t
  have hr := (slot_limits ht hh).1
  have hs' := abs_le.mp hs
  have hi := impulse_lower (c := c) (a := w) (v := s) (u := w)
    (twoF_cont hη j hh b v t) (quad_pos c).le hh hb le_rfl
    (by unfold w; linarith [ht.early,ht.late])
    (by unfold w; linarith [η.read_ge (first c) t])
    (fun r hr' => twoF_before hη ht hh hb ⟨hr'.1,hr'.2.trans (by linarith)⟩)
    (fun r hr' => twoF_first_pad hη ht hh hb hr')
  unfold twoP
  rwa [response_core _ _ _ _ _ _ (hs.trans (by linarith))]

theorem twoP_right (hη : Clocks η) (ht : DoubleSlot η j h b v t)
    (hh : 0 < h) (hb : 0 < b) (hs : t+4*c.r ≤ s) :
    (twoP hη j hh b v t).val s ≤ -1 := by
  rcases le_total (5*c.r) |s-t| with hfar|hfar
  · unfold twoP
    rw [response_shell _ _ _ _ _ _ hfar]
  have hr := (slot_limits ht hh).1
  have hi := impulse_lower (c := c) (f := fun r => -twoF η j hh b v t r)
    (a := t+h) (v := s) (u := η.read (first c) t)
    (twoF_cont hη j hh b v t).neg (side_pos c hh hb).le hh hb
    (by linarith [η.read_le (first c) t]) (by linarith)
    (by linarith [(abs_le.mp hfar).2,η.read_ge (first c) t])
    (fun r _ => neg_le_neg (twoF_upper hη ht hh hb r))
    (fun r hr' => twoF_second_pad hη ht hh hb hr')
  rw [intervalIntegral.integral_neg] at hi
  apply blend_upper (innerCut c) t le_rfl
  change (∫ r in η.read (first c) t..s, twoF η j hh b v t r) ≤ -1
  exact le_neg.mp hi

theorem twoP_shell (hη : Clocks η) (ht : DoubleSlot η j h b v t)
    (hh : 0 < h) (hb : 0 < b) (hs : 4*c.r ≤ |s-t|) :
    twoMargin h b ≤ |(twoP hη j hh b v t).val s| := by
  apply le_abs.mpr
  right
  apply le_neg.mpr
  rcases le_abs.mp hs with he|he
  · exact (twoP_right hη ht hh hb (by linarith)).trans (neg_le_neg (twoMargin_one _ _))
  · exact twoP_left hη ht hh hb (by linarith [η.read_ge (first c) t,(slot_limits ht hh).1])

theorem two_feasible (hη : Clocks η) (ht : DoubleSlot η j h b v t)
    (hh : 0 < h) (hb : 0 < b) (hbh : b ≤ h)
    (hm : c.m = 2 ∧ c.δ = 1) (s : ℝ) :
    Feasible (twoMargin h b) ((twoY c (η.read j v) t).val s) ((twoP hη j hh b v t).val s)
      (signedInput η (twoP hη j hh b v t).val s) ((twoY c (η.read j v) t).slope s) := by
  intro hs
  obtain ⟨hc,hnear⟩ := near_root ht hh hb hbh hs
  rw [twoY_slope _ _ _ hc]
  have hu := (slot_limits ht hh).2.2
  have hm' := twoMargin_h h b
  rcases hnear with hnear₁|hnear₂
  · rw [abs_lt] at hnear₁
    have he := ((hη (first c)).2.monotone (show s ≤ v+h by linarith [η.read_le j v])).trans ht.other
    refine ⟨.inr (.inr (by linarith)), .inr (.inl ?_)⟩
    simp only [signedInput,hm.1,hm.2,ite_true,one_mul]
    exact le_neg.mpr (twoP_left hη ht hh hb he)
  · have h' := twoP_mid hη ht hh hb (s := s) (hnear₂.le.trans (by linarith))
    rw [abs_lt] at hnear₂
    exact ⟨.inl ((twoMargin_one _ _).trans h'),.inr (.inr (by linarith))⟩

theorem double_block (hη : Clocks η) {k : Link c} (ht : DoubleSlot η k.val h b v t)
    (hh : 0 < h) (hb : 0 < b) (hbh : b ≤ h) (hm : c.m = 2 ∧ c.δ = 1) :
    ∃ w, BlockData η k 0 (twoMargin h b)
      (pulseBound c (gainBound c h b * quadBound c) (quadBound c) (18*c.r) (gainBound c h b))
      (-1) 1 t w := by
  have hr := c.hr
  refine make_block η k 0 (twoMargin h b) (-1) 1 t (η.read (first c) t) (by norm_num)
    ⟨η.read_ge _ _,η.read_le _ _⟩ (quadratic (η.read k.val v) t)
    (by rw [abs_one]; exact le_max_left _ _) (by positivity)
    (quad_small ht hh) (quad_slope ht hh) (twoB η hh b t) (twoB_cont _ _ _ _)
    (twoB_ge η hh hb t) (twoB_le η hh hb t) (twoB_off ht hh)
    (twoF η k.val hh b v t) (twoF_cont hη _ _ _ _ _)
    (mul_nonneg (gainBound_pos c hh hb).le (quad_pos _).le)
    (twoF_bound ht hh hb) (fun _ => by rw [add_zero]; rfl)
    (fun _ => twoP_shell hη ht hh hb) (two_feasible hη ht hh hb hbh hm) ?_
  right
  refine ⟨hm.1,?_,?_,?_⟩
  · change (twoY c (η.read k.val v) t).val t = 0
    rw [twoY_eq _ _ _ (by simp; positivity),sub_self,mul_zero]
  · rw [response_core _ _ _ _ _ _ (abs_le.mpr
      ⟨by linarith [η.read_ge (first c) t],by linarith [η.read_le (first c) t]⟩),
      intervalIntegral.integral_same]
  · exact (one_pos.trans_le (twoP_mid hη ht hh hb (s := t) (by simpa using hh.le))).ne'

theorem double_failure (hη : Clocks η) {k : Link c} {J : Set (Link c)}
    (hk : k ∈ J) (hm : c.m = 2 ∧ c.δ = 1) (hs : DoubleSlots η k.val) :
    GraphFailure η J := by
  obtain ⟨h,b,hh,hb,hbh,hslots⟩ := hs
  apply graph_failure_of_blocks (M :=
    pulseBound c (gainBound c h b * quadBound c) (quadBound c) (18*c.r) (gainBound c h b))
    (P := -1) (Y := 1) hη hk one_pos (twoMargin_pos hh hb)
  intro L
  obtain ⟨t,ht,v,hv⟩ := hslots L
  rw [priorInput_two J k 1 hm.1]
  exact ⟨t,ht,double_block hη hv hh hb hbh hm⟩

end Prescribe

end CyclicDelay
