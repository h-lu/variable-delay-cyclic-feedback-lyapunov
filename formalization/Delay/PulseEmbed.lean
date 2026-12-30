module

public import Delay.PulseGains

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Prescribe

variable {j : Link c} {η : Arguments c} {J : Set (Link c)}
  {p y dp dy B : ℝ → ℝ} {ε κ : ℝ}

theorem prior_ne (j : Link c) : previous j.val ≠ j.val := by
  have h := j.property
  intro he
  have := congrArg Fin.val he
  simp only [previous] at this
  omega

theorem prior_facts (j : Link c) : sender (previous j.val) = j.val ∧
    rowSign (previous j.val) = 1 := by
  have h := j.property
  have he : (previous j.val).val + 1 = j.val.val := by simp only [previous]; omega
  have hl : (previous j.val).val + 1 < c.m := by rw [he]; exact j.val.isLt
  exact ⟨by rw [sender, dite_eq_left hl]; exact Fin.ext he,
    by rw [rowSign,ite_eq_right hl.ne]⟩

theorem sign_sq (i : Row c) : rowSign i * rowSign i = 1 := by
  rw [← pow_two, ← sq_abs,rowSign_abs,one_pow]

def pair (j : Link c) (p y : ℝ → ℝ) : Signal c :=
  fun i => if i = j.val then y else if i = previous j.val then p else fun _ => -rowSign j.val

@[simp] theorem pair_out (j : Link c) (p y : ℝ → ℝ) : pair j p y j.val = y := by simp [pair]

@[simp] theorem pair_in (j : Link c) (p y : ℝ → ℝ) :
    pair j p y (previous j.val) = p := by simp [pair,prior_ne]

theorem pair_other {i : Row c} (p y : ℝ → ℝ) (hj : i ≠ j.val)
    (hp : i ≠ previous j.val) : pair j p y i = fun _ => -rowSign j.val := by
  simp [pair, hj, hp]

theorem pair_bc (j : Link c) (hp : BC p) (hy : BC y) : ∀ i, BC (pair j p y i) := by
  intro i
  unfold pair
  split
  · exact hy
  · split
    · exact hp
    · exact const_bc _

def signedInput (η : Arguments c) (p : ℝ → ℝ) (s : ℝ) : ℝ :=
  if c.m = 2 then c.δ * p (η.read (first c) s) else -1

theorem signedInput_bc (hη : Clocks η) (hp : BC p) : BC (signedInput η p) := by
  change BC (fun s => signedInput η p s)
  by_cases hm : c.m = 2
  · simp only [signedInput,hm,ite_true]
    exact (const_bc _).mul (hp.comp (hη _).1)
  · simp only [signedInput,hm,ite_false]
    exact const_bc _

theorem pair_signed (η : Arguments c) (j : Link c) (p y : ℝ → ℝ) (s : ℝ) :
    rowSign j.val * pair j p y (sender j.val) (η.read (sender j.val) s) = signedInput η p s := by
  have hj := j.property
  have hm' := c.hm
  have hlt := j.val.isLt
  unfold signedInput
  split
  · next hm =>
    have he := two_link hm j
    have hp : previous j.val = first c := Fin.ext (by simp [previous, first, he])
    have hs : sender j.val = first c := by simp [sender,he,hm]
    have hr : rowSign j.val = c.δ := by simp [rowSign,he,hm]
    rw [hs,hr, ← hp,pair_in]
  · next hm =>
    have hf : sender j.val ≠ j.val ∧ sender j.val ≠ previous j.val := by
      unfold sender
      split
      · constructor <;> intro h <;> have := congrArg Fin.val h <;>
          simp only [previous] at this <;> omega
      · constructor <;> intro h <;> have := congrArg Fin.val h <;>
          simp only [first,previous] at this <;> omega
    rw [pair_other p y hf.1 hf.2, mul_neg, sign_sq]

def priorWeight (J : Set (Link c)) (j : Link c) (ε : ℝ) : ℝ :=
  if Active J (previous j.val) then ε else 0

def priorInput (J : Set (Link c)) (j : Link c) (ε : ℝ) : ℝ :=
  priorWeight J j ε * -rowSign j.val

theorem priorInput_two (J : Set (Link c)) (j : Link c) (ε : ℝ) (hm : c.m = 2) :
    priorInput J j ε = 0 := by
  have h : ¬ Active J (previous j.val) :=
    fun hh => hh.nonzero (by simp [previous,two_link hm j])
  simp [priorInput,priorWeight,h]

theorem priorInput_small (J : Set (Link c)) (j : Link c) (hε : 0 ≤ ε) :
    |priorInput J j ε| ≤ ε := by
  rw [priorInput, abs_mul, abs_neg, rowSign_abs, mul_one, priorWeight]
  split <;> simp [abs_of_nonneg hε,hε]

theorem pair_priorInput (J : Set (Link c)) (j : Link c) (ε : ℝ) (p y : ℝ → ℝ) (t : ℝ) :
    priorWeight J j ε * pair j p y (previous (previous j.val)) t = priorInput J j ε := by
  by_cases h : Active J (previous j.val)
  · have h₁ := h.nonzero
    have h₂ := j.property
    have hne : previous (previous j.val) ≠ j.val ∧
        previous (previous j.val) ≠ previous j.val := by
      simp only [previous] at h₁
      constructor <;> intro he <;> have := congrArg Fin.val he <;>
        simp only [previous] at this <;> omega
    rw [pair_other p y hne.1 hne.2]
    rfl
  · simp [priorInput,priorWeight,h]

theorem admits_other (hη : Clocks η) (hp : BC p) (hy : BC y) (J : Set (Link c))
    (i : Row c) (hj : i ≠ j.val) (hpr : i ≠ previous j.val) :
    AdmitsRow η J (pair j p y) i := by
  let d : ℝ := if Active J i then 1 else 0
  let z := -rowSign j.val
  let input (t : ℝ) := d * pair j p y (previous i) t +
    rowSign i * pair j p y (sender i) (η.read (sender i) t)
  have hx := pair_bc j hp hy
  have hi : BC input := ((const_bc d).mul (hx _)).add
    ((const_bc _).mul ((hx _).comp (hη _).1))
  refine ⟨fun t => -(input t)*z, fun _ => 1, fun _ => d, hi.neg.mul (const_bc z),
    const_bc _,const_bc _,⟨1,one_pos, fun _ => le_rfl⟩,?_,fun t => ?_⟩
  · split
    · next h => exact ⟨1,one_pos,fun _ => by simp [d,h]⟩
    · next h => simp [d,h]
  · rw [pair_other p y hj hpr, mul_one, add_assoc, mul_assoc]
    have he : z * -rowSign j.val = 1 := by simp only [z, neg_mul_neg, sign_sq]
    rw [he,mul_one]
    change HasDerivAt (fun _ => z) (-input t + input t) t
    rw [neg_add_cancel]
    exact hasDerivAt_const _ _

theorem admits_out (hη : Clocks η) (hj : j ∈ J) (hp : BC p) (hy : BC y)
    (hd : BC dy) (hdy : ∀ t, HasDerivAt y (dy t) t)
    (hk : 0 < κ) (he : ∀ t, Feasible κ (y t) (p t) (signedInput η p t) (dy t)) :
    AdmitsRow η J (pair j p y) j.val := by
  obtain ⟨a,b,d,ha,hb,hd',hb',hd'',he'⟩ :=
    realize_two hk hy hp (signedInput_bc hη hp) hd he
  refine ⟨a,b,d,ha,hb,hd',hb',by rw [ite_eq_left ((active_iff J j).mpr hj)]; exact hd'',?_⟩
  intro t
  rw [pair_out,pair_in,mul_comm (rowSign j.val),mul_assoc (b t),pair_signed,← he']
  exact hdy t

theorem admits_in (hη : Clocks η) (hp : BC p) (hy : BC y)
    (hd : BC dp) (hdp : ∀ t, HasDerivAt p (dp t) t) (hB : BC B) (hB' : Positive B)
    (hε : 0 < ε) (hk : 0 < κ)
    (he : ∀ t, |p t| < κ → dp t = B t * y (η.read j.val t) + priorInput J j ε) :
    AdmitsRow η J (pair j p y) (previous j.val) := by
  obtain ⟨a,ha,he'⟩ := realize_one hk hp hd
    ((hB.mul (hy.comp (hη j.val).1)).add (const_bc (priorInput J j ε))) he
  refine ⟨a,B,fun _ => priorWeight J j ε,ha,hB,const_bc _,hB',?_,fun t => ?_⟩
  · split
    · next h => exact ⟨ε,hε,fun _ => by simp [priorWeight,h]⟩
    · next h => simp [priorWeight,h]
  · rw [pair_in,(prior_facts j).1,(prior_facts j).2,one_mul,pair_out,
      pair_priorInput,add_assoc, add_comm (priorInput _ _ _),← he']
    exact hdp t

def Event (η : Arguments c) (j : Link c) (p y : ℝ → ℝ) (t : ℝ) : Prop :=
  (p t = 0 ∧ y (η.read j.val t) = 0 ∧ y t ≠ 0) ∨
  (c.m = 2 ∧ y t = 0 ∧ p (η.read (first c) t) = 0 ∧ p t ≠ 0)

theorem event_lateZeros (hp : BC p) (hy : BC y) (he : OftenLate (Event η j p y)) :
    LateZeros η (path (pair_bc j hp hy)) := by
  intro L
  obtain ⟨t,ht,h⟩ := he L
  let x := path (pair_bc j hp hy)
  have hn (i : Row c) (hi : pair j p y i t ≠ 0) : segment x t ≠ 0 := by
    intro hz
    apply hi
    change x t i = _
    rw [← segment_at x t,hz]
    rfl
  have ha (i : Row c) (hi : pair j p y i t = 0)
      (hd : pair j p y (sender i) (η.read (sender i) t) = 0) : Adjacent η t (segment x t) := by
    refine ⟨i,Prod.ext ?_ ?_⟩
    · change segment x t (origin c) i = 0
      rw [show segment x t (origin c) = x t from segment_at _ _]
      exact hi
    · rw [segment_read]
      exact hd
  refine ⟨t,ht,?_⟩
  rcases h with ⟨h₁,h₂,h₃⟩ | ⟨hm,h₁,h₂,h₃⟩
  · exact ⟨hn j.val (by rw [pair_out]; exact h₃), ha (previous j.val) (by rwa [pair_in])
      (by rwa [(prior_facts j).1,pair_out])⟩
  · have he' := two_link hm j
    have hf : sender j.val = first c := by simp [sender,he',hm]
    have hv : previous j.val = first c := Fin.ext (by simp [previous,first,he'])
    exact ⟨hn (previous j.val) (by rw [pair_in]; exact h₃), ha j.val (by rwa [pair_out])
      (by rw [hf,← hv,pair_in,hv]; exact h₂)⟩

theorem graph_failure_of_pair (hη : Clocks η) (hj : j ∈ J) (hp : BC p) (hy : BC y)
    (hdp : BC dp) (hdy : BC dy) (hp' : ∀ t, HasDerivAt p (dp t) t)
    (hy' : ∀ t, HasDerivAt y (dy t) t) (hB : BC B) (hB' : Positive B)
    (hε : 0 < ε) (hk : 0 < κ)
    (hi : ∀ t, |p t| < κ → dp t = B t * y (η.read j.val t) + priorInput J j ε)
    (ho : ∀ t, Feasible κ (y t) (p t) (signedInput η p t) (dy t))
    (he : OftenLate (Event η j p y)) :
    GraphFailure η J := by
  apply graph_failure_of_rows hη (pair_bc j hp hy) _ (event_lateZeros hp hy he)
  intro i
  by_cases h : i = j.val
  · subst i
    exact admits_out hη hj hp hy hdy hy' hk ho
  by_cases h' : i = previous j.val
  · subst i
    exact admits_in hη hp hy hdp hp' hB hB' hε hk hi
  exact admits_other hη hp hy J i h h'

end Prescribe

end CyclicDelay
