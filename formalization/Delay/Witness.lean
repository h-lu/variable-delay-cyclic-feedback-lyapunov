module

public import Delay.Records

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Variation

variable {S : Set (Sample c)} {k n : ℕ} {f g : ℕ → Sample c} {p q : Sample c}

theorem Zigzag.part (h : Zigzag S k f) (hn : n ≤ k) : Zigzag S n f :=
  ⟨fun i hi => h.mem i (hi.trans hn),fun i hi => h.order i (hi.trans_le hn),
    fun i hi => h.opp i (hi.trans_le hn)⟩

def Ends (S : Set (Sample c)) (q : Sample c) (k : ℕ) :=
  ∃ f, Zigzag S k f ∧ f k = q

theorem Zigzag.prefix (h : Zigzag S k f) (hp : p ∈ S)
    (ho : p.loc ≤ (f 0).loc) (hopp : p.value*(f 0).value < 0) :
    Ends S (f k) (k+1) := by
  let g : ℕ → Sample c := fun i => Nat.casesOn i p f
  refine ⟨g,⟨?_,?_,?_⟩,rfl⟩
  · rintro (_|i) hi
    · exact hp
    · exact h.mem i (by omega)
  · rintro (_|i) hi
    · exact ho
    · exact h.order i (by omega)
  · rintro (_|i) hi
    · exact hopp
    · exact h.opp i (by omega)

theorem Zigzag.suffix (h : Zigzag S k f) (hq : q ∈ S)
    (ho : (f k).loc ≤ q.loc) (hopp : (f k).value*q.value < 0) :
    Ends S q (k+1) := by
  let g (i : ℕ) := if i ≤ k then f i else q
  refine ⟨g,⟨?_,?_,?_⟩,ite_eq_right (by omega)⟩
  · intro i _
    unfold g; split
    · exact h.mem i (by assumption)
    · exact hq
  · intro i hi
    rw [show g i = f i from ite_eq_left (by omega)]
    unfold g
    split
    · exact h.order _ (by omega)
    · exact (show i = k by omega).symm ▸ ho
  · intro i hi
    rw [show g i = f i from ite_eq_left (by omega)]
    unfold g
    split
    · exact h.opp _ (by omega)
    · exact (show i = k by omega).symm ▸ hopp

theorem Zigzag.replace (h : Zigzag S k f) (hq : q ∈ S)
    (ho : (f k).loc ≤ q.loc) (hs : 0 < (f k).value*q.value) :
    Ends S q k := by
  cases k with
  | zero => exact ⟨fun _ => q,⟨fun _ _ => hq,by simp,by simp⟩,rfl⟩
  | succ k =>
    apply (h.part (Nat.le_succ k)).suffix hq ((h.order k (by omega)).trans ho)
    have hh := mul_neg_of_neg_of_pos (h.opp k (by omega)) hs
    rw [show (f k).value * (f (k+1)).value * ((f (k+1)).value*q.value) =
      (f k).value*q.value * (f (k+1)).value^2 by ring] at hh
    exact neg_of_mul_neg_left hh (sq_nonneg _)

theorem Zigzag.shaded (h : Zigzag S k f) {z : ℤ} (hs : 0 < shade z*(f 0).value) :
    0 < shade (z+k)*(f k).value := by
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    have hp := ih (h.part (Nat.le_succ _))
    have hn := mul_neg_of_pos_of_neg hp (h.opp k (by omega))
    rw [show shade (z+k)*(f k).value*((f k).value*(f (k+1)).value) =
      (shade (z+k)*(f (k+1)).value)*(f k).value^2 by ring] at hn
    have he := neg_of_mul_neg_left hn (sq_nonneg _)
    rw [Nat.cast_succ,← add_assoc,shade_add,show shade 1 = -1 by simp [shade]]
    linarith

def longest (S : Set (Sample c)) (n : ℕ) (q : Sample c) := Nat.findGreatest (Ends S q) n

theorem longest_spec (n : ℕ) (hp : p ∈ S) : Ends S p (longest S n p) :=
  Nat.findGreatest_spec (Nat.zero_le n) ⟨fun _ => p,⟨fun _ _ => hp,by simp,by simp⟩,rfl⟩

theorem Ends.le (h : Ends S p k) (hn : ∀ f, ¬Zigzag S (n+1) f) : k ≤ longest S n p := by
  have hk : k ≤ n := by
    by_contra! he
    obtain ⟨f,hf,_⟩ := h
    exact hn f (hf.part he)
  exact Nat.le_findGreatest hk h

theorem longest_mono (hl : ∀ q ∈ S, q.value ≠ 0) (hn : ∀ f, ¬Zigzag S (n+1) f)
    (hp : p ∈ S) (hq : q ∈ S) (ho : p.loc ≤ q.loc) : longest S n p ≤ longest S n q := by
  obtain ⟨f,hf,he⟩ := longest_spec n hp
  have ht := show (f (longest S n p)).loc ≤ q.loc by rw [he]; exact ho
  have hv : (f (longest S n p)).value*q.value ≠ 0 := by rw [he]; exact mul_ne_zero (hl _ hp) (hl _ hq)
  rcases hv.lt_or_gt with h|h
  · exact (Nat.le_succ _).trans ((hf.suffix hq ht h).le hn)
  · exact (hf.replace hq ht h).le hn

theorem longest_common (hl : ∀ q ∈ S, q.value ≠ 0) (hn : ∀ f, ¬Zigzag S (n+1) f)
    (hf : Zigzag S (longest S n p) f) (he : f (longest S n p) = p)
    (hg : Zigzag S (longest S n q) g) (he' : g (longest S n q) = q) :
    0 < (f 0).value*(g 0).value := by
  have hp := hf.mem 0 (Nat.zero_le _)
  have hq := hg.mem 0 (Nat.zero_le _)
  apply lt_of_le_of_ne _ (mul_ne_zero (hl _ hp) (hl _ hq)).symm
  by_contra! ho
  rcases le_total (f 0).loc (g 0).loc with h|h
  · have hh := hg.prefix hp h ho
    rw [he'] at hh
    exact (Nat.lt_irrefl _) (hh.le hn)
  · rw [mul_comm] at ho
    have hh := hf.prefix hq h ho
    rw [he] at hh
    exact (Nat.lt_irrefl _) (hh.le hn)

/-- The failure of a width bound always has a witness of a prescribed
finite length. Endpoints and singletons use the same weak position order. -/
theorem colorable_iff_no_zigzag (hl : ∀ q ∈ S, q.value ≠ 0) :
    Colorable n S ↔ ∀ f, ¬ Zigzag S (n+1) f := by
  refine ⟨fun h _ hf => (Nat.lt_irrefl _) (hf.le h),?_⟩
  intro hn
  rcases S.eq_empty_or_nonempty with h|⟨p,hp⟩
  · rw [h]; exact colorable_empty _ _
  obtain ⟨f,hf,he⟩ := longest_spec n hp
  let z : ℤ := digit (f 0).value
  have hz : 0 < shade z*(f 0).value := digit_sign _ (hl _ (hf.mem _ (Nat.zero_le _)))
  refine ⟨fun q => z+longest S n q,?_,?_,?_⟩
  · intro q hq
    obtain ⟨g,hg,he'⟩ := longest_spec n hq
    have hh := hg.shaded (shade_congr hz (longest_common hl hn hf he hg he'))
    rwa [he'] at hh
  · exact fun _ hp _ hq ho => add_le_add_right (Int.ofNat_le.mpr (longest_mono hl hn hp hq ho)) _
  · intro q _ r _
    have hh : longest S n r ≤ n := Nat.findGreatest_le _
    omega

end Variation

end CyclicDelay
