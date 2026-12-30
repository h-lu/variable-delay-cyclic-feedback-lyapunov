module

public import Delay.Block

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Prescribe

variable {η : Arguments c} {j : Row c} {t s g h : ℝ}

def oneY (η : Arguments c) (j : Row c) (t : ℝ) : Smooth :=
  blend (outerCut c) t 0 (ramp (η.read j t))

def oneF (η : Arguments c) (j : Row c) (t g s : ℝ) : ℝ :=
  (oneY η j t).val (η.read j s) + g

theorem oneF_cont (hη : Clocks η) (j : Row c) (t g : ℝ) :
    Continuous (oneF η j t g) :=
  ((oneY η j t).continuous.comp (hη j).1).add continuous_const

def oneP (hη : Clocks η) (j : Row c) (t g : ℝ) : Smooth :=
  response c t 1 t (oneF η j t g) (oneF_cont hη j t g)

def oneMargin (h : ℝ) := min 1 (min h (h^2))
def tolerance (c : Cycle) (h : ℝ) := (h^2)/(5*c.r)

theorem tolerance_pos (c : Cycle) (hh : 0 < h) : 0 < tolerance c h :=
  div_pos (sq_pos_of_pos hh) (mul_pos (by norm_num) c.hr)

theorem oneY_small (η : Arguments c) (j : Row c) (t s : ℝ) (hs : |s-t| ≤ 8*c.r) :
    |(ramp (η.read j t)).val s| ≤ 9*c.r := by
  change |s-η.read j t| ≤ _
  rw [abs_le] at hs ⊢
  constructor <;> linarith [η.read_ge j t,η.read_le j t,c.hr]

theorem oneY_bound (η : Arguments c) (j : Row c) (t s : ℝ) :
    |(oneY η j t).val s| ≤ 9*c.r :=
  blend_bound (outerCut c) t (a := 0)
    (by rw [abs_zero]; linarith [c.hr]) (oneY_small η j t) s

theorem oneY_eq (η : Arguments c) (j : Row c) (t : ℝ) (hs : |s-t| ≤ 7*c.r) :
    (oneY η j t).val s = s-η.read j t := blend_core _ _ _ _ hs

theorem oneY_read (η : Arguments c) (j : Row c) (t : ℝ) (hs : |s-t| ≤ 5*c.r) :
    (oneY η j t).val (η.read j s) = η.read j s - η.read j t := by
  apply oneY_eq
  rw [abs_le] at hs ⊢
  constructor <;> linarith [η.read_ge j s,η.read_le j s,c.hr]

theorem drift (hg : |g| ≤ tolerance c h) (hs : |s-t| ≤ 5*c.r) :
    |(s-t)*g| ≤ h^2 := by
  rw [abs_mul]
  have hr := c.hr
  exact (mul_le_mul hs hg (abs_nonneg _) (by positivity)).trans_eq
    (mul_div_cancel₀ _ (by positivity : 5*c.r ≠ 0))

theorem oneF_primitive (hη : Clocks η) (j : Row c) (t g s : ℝ) :
    (∫ r in t..s, oneF η j t g r) =
      (∫ r in t..s, (oneY η j t).val (η.read j r)) + (s-t)*g := by
  unfold oneF
  rw [intervalIntegral.integral_add (f := fun r => (oneY η j t).val (η.read j r))
    (g := fun _ => g) (((oneY η j t).continuous.comp (hη j).1).intervalIntegrable t s) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul]

theorem oneF_left (hη : Clocks η) (hh : 0 < h) (ht : SingleSlot η j h t)
    (hg : |g| ≤ tolerance c h) (hs : |s-t| ≤ 5*c.r) (he : s ≤ η.read j t + h) :
    h^2 ≤ ∫ r in t..s, oneF η j t g r := by
  have hu := ht.gap
  have hst : s ≤ t := by linarith
  let z := η.read j t
  have hmid : Icc (z+h) (z+3*h) ⊆ Icc s t := Icc_subset_Icc he (by unfold z; linarith)
  have hread (r : ℝ) (hr : r ∈ Icc s t) :
      (oneY η j t).val (η.read j r) = η.read j r - η.read j t := by
    apply oneY_read
    rw [abs_le] at hs ⊢
    constructor <;> linarith [hr.1,hr.2,c.hr]
  have hi := integral_upper (f := fun r => (oneY η j t).val (η.read j r))
    (a := z+h) (b := z+3*h) (u := s) (v := t) (m := 2*h)
    ((oneY η j t).continuous.comp (hη j).1) he (by linarith) (by unfold z; linarith)
    (fun r hr => by rw [hread _ hr]; exact sub_nonpos.mpr ((hη j).2.monotone hr.2))
    (fun r hr => by
      rw [hread _ (hmid hr)]
      have hl : r ≤ η.read j t + 4*h := by change r ≤ z + 4*h; linarith [hr.2]
      linarith [((hη j).2.monotone hl).trans ht.before])
  rw [oneF_primitive hη,intervalIntegral.integral_symm s t]
  linarith [(abs_le.mp (drift hg hs)).1, sq_nonneg h]

theorem oneF_right (hη : Clocks η) (hh : 0 < h) (ht : SingleSlot η j h t)
    (hg : |g| ≤ tolerance c h) (hs : |s-t| ≤ 5*c.r) (he : t + 4*c.r ≤ s) :
    h^2 ≤ ∫ r in t..s, oneF η j t g r := by
  have hr := c.hr
  have hmid : Icc (t+2*c.r) (t+3*c.r) ⊆ Icc t s := Icc_subset_Icc (by linarith) (by linarith)
  have hread (r : ℝ) (hu : r ∈ Icc t s) :
      (oneY η j t).val (η.read j r) = η.read j r - η.read j t := by
    apply oneY_read
    rw [abs_le] at hs ⊢
    constructor <;> linarith [hu.1,hu.2]
  have hi := integral_lower (f := fun r => (oneY η j t).val (η.read j r))
    (a := t+2*c.r) (b := t+3*c.r) (u := t) (v := s) (m := c.r)
    ((oneY η j t).continuous.comp (hη j).1) (by linarith) (by linarith) (by linarith)
    (fun r hu => by rw [hread _ hu]; exact sub_nonneg.mpr ((hη j).2.monotone hu.1))
    (fun r hu => by
      rw [hread _ (hmid hu)]
      linarith [η.read_ge j r,η.read_le j t,hu.1])
  have hh' : 4*h ≤ c.r := by linarith [ht.gap,η.read_ge j t]
  have hh'' := pow_le_pow_left₀ (by positivity : 0 ≤ 4*h) hh' 2
  rw [oneF_primitive hη]
  linarith [(abs_le.mp (drift hg hs)).1,sq_nonneg h]

theorem oneP_lower (hη : Clocks η) (hh : 0 < h) (ht : SingleSlot η j h t)
    (hg : |g| ≤ tolerance c h) (he : s ≤ η.read j t + h ∨ t+4*c.r ≤ s) :
    oneMargin h ≤ (oneP hη j t g).val s := by
  rcases le_total (5*c.r) |s-t| with hs|hs
  · unfold oneP
    rw [response_shell _ _ _ _ _ _ hs]
    exact min_le_left _ _
  · apply blend_lower (innerCut c) t (min_le_left _ _)
    apply le_trans ((min_le_right _ _).trans (min_le_right h (h^2)))
    exact he.elim (oneF_left hη hh ht hg hs) (oneF_right hη hh ht hg hs)

theorem one_feasible (hη : Clocks η) (hh : 0 < h) (ht : SingleSlot η j h t)
    (hg : |g| ≤ tolerance c h) (hm : ¬ (c.m = 2 ∧ c.δ = 1)) (s : ℝ) :
    Feasible (oneMargin h) ((oneY η j t).val s) ((oneP hη j t g).val s)
      (signedInput η (oneP hη j t g).val s) ((oneY η j t).slope s) := by
  intro hsmall
  have he : s ≤ η.read j t + h ∨ t+5*c.r ≤ s := by
    rcases le_or_gt |s-t| (7*c.r) with hl|hl
    · rw [oneY_eq _ _ _ hl] at hsmall
      have hm' : oneMargin h ≤ h := (min_le_right _ _).trans (min_le_left _ _)
      exact .inl (by linarith [(abs_lt.mp hsmall).2])
    · rw [lt_abs] at hl
      rcases hl with hl|hl
      · exact .inr (by linarith [c.hr])
      · exact .inl (by linarith [η.read_ge j t,c.hr])
  have hp := oneP_lower hη hh ht hg (s := s) (he.imp_right fun hv => by linarith [c.hr])
  refine ⟨.inl hp,.inr (.inl ?_)⟩
  unfold signedInput
  split
  · next hm' =>
    have hd : c.δ = -1 := c.hδ.resolve_left fun hd => hm ⟨hm',hd⟩
    rw [hd,neg_one_mul,neg_neg]
    apply oneP_lower hη hh ht hg
    exact he.imp (fun hl => (η.read_le _ _).trans hl)
      (fun hl => by linarith [η.read_ge (first c) s])
  · rw [neg_neg]; exact min_le_left _ _

theorem single_block (hη : Clocks η) {k : Link c} (hh : 0 < h)
    (ht : SingleSlot η k.val h t) (hg : |g| ≤ tolerance c h)
    (hm : ¬ (c.m = 2 ∧ c.δ = 1)) :
    ∃ w, BlockData η k g (oneMargin h) (pulseBound c (9*c.r+|g|) (9*c.r) 1 1) 1 0 t w := by
  have hr := c.hr
  refine make_block η k g (oneMargin h) 1 0 t t (by norm_num)
    ⟨sub_le_self _ hr.le,le_rfl⟩ (ramp (η.read k.val t)) (by rw [abs_zero]; positivity)
    zero_le_one (oneY_small η _ t) (fun _ _ => by simp [ramp]) (fun _ => 1)
    continuous_const (fun _ => le_rfl) (fun _ => by norm_num) (fun _ _ => rfl)
    (oneF η k.val t g) (oneF_cont hη _ _ _) (by positivity)
    (fun s => (abs_add_le _ _).trans (add_le_add (oneY_bound η k.val t _) le_rfl))
    (fun s => by rw [one_mul]; rfl) ?_ (one_feasible hη hh ht hg hm) ?_
  · intro s hs
    apply le_trans (oneP_lower hη hh ht hg (s := s) _) (le_abs_self _)
    rw [le_abs] at hs
    rcases hs with hs|hs
    · exact .inr (by linarith)
    · exact .inl (by linarith [η.read_ge k.val t])
  · left
    refine ⟨?_,?_,?_⟩
    · rw [response_core _ _ _ _ _ _ (by simp; positivity),intervalIntegral.integral_same]
    · change (oneY η k.val t).val (η.read k.val t) = 0
      rw [oneY_eq _ _ _ _,sub_self]
      exact abs_le.mpr ⟨by linarith [η.read_ge k.val t],by linarith [η.read_le k.val t]⟩
    · change (oneY η k.val t).val t ≠ 0
      rw [oneY_eq _ _ _ (by simp; positivity)]
      linarith [ht.gap]

theorem single_failure (hη : Clocks η) {k : Link c} {J : Set (Link c)}
    (hk : k ∈ J) (hm : ¬ (c.m = 2 ∧ c.δ = 1))
    (hh : 0 < h) (hs : OftenLate (SingleSlot η k.val h)) : GraphFailure η J := by
  have he := tolerance_pos c hh
  let g := priorInput J k (tolerance c h)
  apply graph_failure_of_blocks (M := pulseBound c (9*c.r+|g|) (9*c.r) 1 1) (P := 1) (Y := 0)
    hη hk he (show 0 < oneMargin h by unfold oneMargin; positivity)
  intro L
  obtain ⟨t,ht,hslot⟩ := hs L
  exact ⟨t,ht,single_block hη hh hslot (priorInput_small J k he.le) hm⟩

end Prescribe

end CyclicDelay
