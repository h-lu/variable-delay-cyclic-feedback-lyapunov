module

public import Delay.Paint

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

theorem parity_plus_two {n : ℕ} (h : parity c n) : parity c (n+2) := by
  unfold parity at *
  rw [pow_add,h]
  ring

theorem parity_minus_two {n : ℕ} (h : parity c n) (h₂ : 2 ≤ n) : parity c (n-2) := by
  unfold parity at *
  conv at h => lhs; arg 2; rw [← Nat.sub_add_cancel h₂]
  rw [pow_add] at h
  simpa using h

theorem parity_above (c : Cycle) (n : ℕ) : ∃ m, n ≤ m ∧ parity c m := by
  rcases neg_one_pow_eq_or ℝ n with he|he <;> rcases c.hδ with h|h
  · exact ⟨n,le_rfl,he.trans h.symm⟩
  · exact ⟨n+1,by omega,by simp [parity,pow_succ,h,he]⟩
  · exact ⟨n+1,by omega,by simp [parity,pow_succ,h,he]⟩
  · exact ⟨n,le_rfl,he.trans h.symm⟩

namespace Variation

variable {S T : Set (Sample c)} {n m : ℕ}

/-- The least sign width of the prescribed parity, allowing infinity. -/
def count (S : Set (Sample c)) : ℕ∞ :=
  if h : ∃ n, parity c n ∧ Colorable n S then (Nat.find h : ℕ∞) else ⊤

theorem count_le (h : Colorable n S) (hn : parity c n) : count S ≤ (n : ℕ∞) := by
  have he : ∃ m, parity c m ∧ Colorable m S := ⟨n,hn,h⟩
  rw [count,dite_eq_left he]
  exact ENat.natCast_le_natCast.mpr (Nat.find_min' he ⟨hn,h⟩)

theorem count_spec (hf : count S < ⊤) :
    ∃ n : ℕ, count S = (n:ℕ∞) ∧ parity c n ∧ Colorable n S := by
  unfold count at hf ⊢
  split
  · next h =>
    exact ⟨Nat.find h,rfl,Nat.find_spec h⟩
  · simp_all

theorem count_colorable (hle : count S ≤ (n:ℕ∞)) : Colorable n S := by
  obtain ⟨m,hm,_,hc⟩ := count_spec (hle.trans_lt (ENat.natCast_lt_top _))
  rw [hm] at hle
  exact hc.mono (ENat.natCast_le_natCast.mp hle)

theorem count_le_iff (hn : parity c n) : count S ≤ (n:ℕ∞) ↔ Colorable n S :=
  ⟨count_colorable,fun h => count_le h hn⟩

theorem Colorable.finite (h : Colorable n S) : count S < ⊤ := by
  obtain ⟨m,hm,hp⟩ := parity_above c n
  exact (count_le (h.mono hm) hp).trans_lt (ENat.natCast_lt_top _)

theorem count_compare (h : ∀ n, parity c n → Colorable n T → Colorable n S) :
    count S ≤ count T := by
  rcases eq_or_lt_of_le (le_top : count T ≤ ⊤) with he|hf
  · rw [he]; exact le_top
  obtain ⟨n,hn,hp,hc⟩ := count_spec hf
  rw [hn]
  exact count_le (h n hp hc) hp

theorem count_mono (h : S ⊆ T) : count S ≤ count T :=
  count_compare fun _ _ hc => hc.restrict h

theorem count_finite_test (N : ℕ∞)
    (h : ∀ A : Set (Sample c), A.Finite → A ⊆ S → count A ≤ N) : count S ≤ N := by
  rcases eq_or_ne N ⊤ with rfl|hne
  · exact le_top
  obtain ⟨n,rfl⟩ := ENat.ne_top_iff_exists.mp hne
  have hf : Colorable n S :=
    colorable_of_finite fun A hA hsub => count_colorable (h A hA hsub)
  obtain ⟨m,hm,hp,hc⟩ := count_spec hf.finite
  by_contra! he
  rw [hm, ENat.natCast_lt_natCast] at he
  have hne' : ¬ ∃ k ≤ n, parity c k ∧ Colorable k S := by
    rintro ⟨k,hk,hpk,hck⟩
    have hl := count_le hck hpk
    rw [hm,ENat.natCast_le_natCast] at hl
    omega
  have hnp : ¬parity c n := fun hn => hne' ⟨n,le_rfl,hn,hf⟩
  have hprev : ∃ k, k+1 = n ∧ parity c k := by
    cases n with
    | zero =>
      obtain ⟨k,hk,hpk,_⟩ := count_spec ((h ∅ finite_empty (empty_subset _)).trans_lt
        (ENat.natCast_lt_top _))
      have hh := h ∅ finite_empty (empty_subset S)
      rw [hk,ENat.natCast_le_natCast] at hh
      exact False.elim (hnp ((show k = 0 by omega) ▸ hpk))
    | succ n =>
      refine ⟨n,rfl,?_⟩
      unfold parity at *
      rw [pow_succ] at hnp
      rcases c.hδ with h|h <;> rcases neg_one_pow_eq_or ℝ n with hv|hv <;>
        simp_all
  obtain ⟨k,rfl,hpk⟩ := hprev
  apply hne'
  refine ⟨k,by omega,hpk,colorable_of_finite fun A hA hs => ?_⟩
  obtain ⟨i,hi,hpi,hci⟩ := count_spec ((h A hA hs).trans_lt (ENat.natCast_lt_top _))
  have hl := h A hA hs
  rw [hi,ENat.natCast_le_natCast] at hl
  exact hci.mono (by have : i ≠ k+1 := fun e => hnp (e ▸ hpi); omega)

/-- Signed copies turn the cyclic ordering condition into an ordinary
nondecreasing sequence of integer labels. -/
structure Mark (c : Cycle) where
  turn : ℤ
  point : Sample c

abbrev Street (c : Cycle) := ℤ ×ₗ Place c

def Mark.loc (p : Mark c) : Street c := toLex (p.turn,p.point.loc)
def Mark.next (p : Mark c) : Mark c := ⟨p.turn+1,p.point⟩
def Mark.val (p : Mark c) : ℝ := c.δ ^ p.turn * p.point.value
def Mark.label (p : Mark c) (n : ℕ) (ℓ : Sample c → ℤ) : ℤ :=
  ℓ p.point + p.turn * n

theorem mark_le {p q : Mark c} :
    p.loc ≤ q.loc ↔ p.turn < q.turn ∨ p.turn = q.turn ∧ p.point.loc ≤ q.point.loc :=
  Prod.Lex.toLex_le_toLex

theorem mark_lt {p q : Mark c} :
    p.loc < q.loc ↔ p.turn < q.turn ∨ p.turn = q.turn ∧ p.point.loc < q.point.loc :=
  Prod.Lex.toLex_lt_toLex

theorem Mark.label_next (p : Mark c) (n : ℕ) (ℓ : Sample c → ℤ) :
    p.next.label n ℓ = p.label n ℓ + n := by simp [next,label,add_mul,add_assoc]

variable {ℓ : Sample c → ℤ}

theorem Paint.sign_lift (h : Paint n S ℓ) (hn : parity c n)
    (p : Mark c) (hp : p.point ∈ S) : 0 < shade (p.label n ℓ) * p.val := by
  have he : shade (p.turn * n) = c.δ ^ p.turn := by
    rw [shade,mul_comm,zpow_mul,zpow_natCast]
    exact congrArg (fun x : ℝ => x^p.turn) hn
  rw [Mark.val,Mark.label,shade_add,← he,mul_comm (shade (p.turn * n)) p.point.value,
    mul_mul_mul_comm,shade_sq,mul_one]
  have hs := h.sign _ hp
  exact hs

theorem Paint.lift_order (h : Paint n S ℓ) (p q : Mark c)
    (hp : p.point ∈ S) (hq : q.point ∈ S) (he : p.loc ≤ q.loc) :
    p.label n ℓ ≤ q.label n ℓ := by
  rw [Mark.label,Mark.label]
  rcases mark_le.mp he with r|⟨r,hr⟩
  · have he' := mul_le_mul_of_nonneg_right (show p.turn+1 ≤ q.turn by omega)
      (Int.natCast_nonneg n)
    linarith [h.width _ hq _ hp]
  · rw [r]
    exact add_le_add_left (h.order _ hp _ hq hr) _

theorem Colorable.wrap (h : Colorable n S) (hn : parity c n)
    (f : Sample c → Mark c)
    (hf : ∀ p ∈ T, (f p).point ∈ S)
    (hs : ∀ p ∈ T, 0 < (f p).val * p.value)
    (ho : ∀ p ∈ T, ∀ q ∈ T, p.loc ≤ q.loc → (f p).loc ≤ (f q).loc)
    (hw : ∀ p ∈ T, ∀ q ∈ T, (f q).loc ≤ (f p).next.loc) : Colorable n T := by
  obtain ⟨ℓ,hℓ⟩ := h
  refine ⟨fun p => (f p).label n ℓ, fun p hp =>
    shade_congr (hℓ.sign_lift hn _ (hf p hp)) (hs p hp),
    fun p hp q hq he => hℓ.lift_order _ _ (hf p hp) (hf q hq) (ho p hp q hq he),
    fun p hp q hq => ?_⟩
  rw [← Mark.label_next]
  exact hℓ.lift_order _ _ (hf q hq) (hf p hp) (hw p hp q hq)

end Variation

end CyclicDelay
