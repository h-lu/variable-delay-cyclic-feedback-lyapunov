module

public import Delay.Variation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Variation

/-- Delete a missing integer sign level and the adjacent redundant level in
each period of length n. Integer division is Euclidean, including below zero. -/
def compress (n : ℕ) (k z : ℤ) := z - 2*((z-k)/n)

theorem compress_step {n : ℕ} (hn : 2 ≤ n) (k x : ℤ) :
    compress n k (x+n) = compress n k x + ((n-2 : ℕ) : ℤ) := by
  unfold compress
  rw [show x+n-k = x-k+n by ring, Int.add_ediv_of_dvd_right (dvd_refl _),
    Int.ediv_self (by omega), Int.natCast_sub hn]
  omega

theorem compress_le {n : ℕ} (hn : 2 ≤ n) {k x y : ℤ}
    (he : x ≤ y) (hmiss : ∀ r : ℤ, y + r*n ≠ k) :
    compress n k x ≤ compress n k y := by
  have hpos : (0:ℤ) < n := by omega
  have hx := Int.emod_add_ediv_mul (x-k) n
  have hy := Int.emod_add_ediv_mul (y-k) n
  have hxl := Int.emod_lt_of_pos (x-k) hpos
  have hyl : 0 < (y-k) % n := by
    apply (Int.emod_nonneg _ hpos.ne').lt_of_ne
    intro he'
    apply hmiss (-((y-k)/n))
    rw [neg_mul]
    omega
  unfold compress
  by_cases hd : (y-k)/n ≤ (x-k)/n
  · omega
  have hh := mul_nonneg (show 0 ≤ (y-k)/n - (x-k)/n - 1 by omega)
    (show 0 ≤ (n:ℤ)-2 by omega)
  linarith

variable {S T : Set (Sample c)} {n : ℕ} {ℓ : Sample c → ℤ}

theorem Paint.compress (h : Paint n S ℓ) (hn : 2 ≤ n) (k : ℤ)
    (hmiss : ∀ p ∈ S, ∀ r : ℤ, ℓ p + r*n ≠ k) :
    Colorable (n-2) S := by
  refine ⟨fun p => Variation.compress n k (ℓ p),?_,?_,?_⟩
  · intro p hp
    rw [Variation.compress,shade_shift]
    exact h.sign p hp
  · exact fun p hp q hq he => compress_le hn (h.order p hp q hq he) (hmiss q hq)
  · intro p hp q hq
    rw [← compress_step hn]
    apply compress_le hn (h.width p hp q hq)
    intro r hr
    apply hmiss p hp (r+1)
    linarith

structure Triple (S : Set (Sample c)) (a b d : Mark c) : Prop where
  mem₁ : a.point ∈ S
  mem₂ : b.point ∈ S
  mem₃ : d.point ∈ S
  le₁ : a.loc ≤ b.loc
  le₂ : b.loc ≤ d.loc
  single : d.loc ≤ a.next.loc
  opp₁ : a.val * b.val < 0
  opp₂ : b.val * d.val < 0

theorem Triple.labels {a b d : Mark c} (h : Triple S a b d) (hp : parity c n)
    (hc : Paint n S ℓ) :
    a.label n ℓ < b.label n ℓ ∧ b.label n ℓ < d.label n ℓ ∧ 2 ≤ n := by
  have ha := hc.sign_lift hp _ h.mem₁
  have hb := hc.sign_lift hp _ h.mem₂
  have hd := hc.sign_lift hp _ h.mem₃
  have h₁ := (hc.lift_order a b h.mem₁ h.mem₂ h.le₁).lt_of_ne (opposite_labels ha hb h.opp₁)
  have h₂ := (hc.lift_order b d h.mem₂ h.mem₃ h.le₂).lt_of_ne (opposite_labels hb hd h.opp₂)
  have hu := hc.lift_order d a.next h.mem₃ h.mem₁ h.single
  rw [Mark.label_next] at hu
  exact ⟨h₁,h₂,by omega⟩

theorem Triple.compress {a b d : Mark c} (h : Triple S a b d) (hp : parity c n)
    (hc : Colorable n S) (hT : T ⊆ S)
    (hgap : ∀ p ∈ T, ∀ r : ℤ, ¬ (a.loc < (Mark.mk r p).loc ∧ (Mark.mk r p).loc < d.loc)) :
    2 ≤ n ∧ Colorable (n-2) T := by
  obtain ⟨ℓ,hℓ⟩ := hc
  obtain ⟨h₁,h₂,hn⟩ := h.labels hp hℓ
  refine ⟨hn,(hℓ.restrict hT).compress hn (b.label n ℓ) ?_⟩
  intro p ht r he
  change (Mark.mk r p).label n ℓ = b.label n ℓ at he
  apply hgap p ht r
  constructor
  · exact lt_of_not_ge fun hu => h₁.not_ge (he ▸ hℓ.lift_order _ _ (hT ht) h.mem₁ hu)
  · exact lt_of_not_ge fun hu => h₂.not_ge (he ▸ hℓ.lift_order _ _ h.mem₃ (hT ht) hu)

/-- An arbitrary finite collection of earlier samples leaves a gap in the signed
list. If an alternating triple fits in the gap, that collection loses two units. -/
theorem Triple.drop {a b d : Mark c} (h : Triple S a b d) (hf : count S < ⊤)
    (hT : T ⊆ S)
    (hgap : ∀ p ∈ T, ∀ r : ℤ, ¬ (a.loc < (Mark.mk r p).loc ∧ (Mark.mk r p).loc < d.loc)) :
    count T < count S := by
  obtain ⟨n,hn,hpar,hc⟩ := count_spec hf
  obtain ⟨h₂,ht⟩ := h.compress hpar hc hT hgap
  rw [hn]
  exact (count_le ht (parity_minus_two hpar h₂)).trans_lt (ENat.natCast_lt_natCast.mpr (by omega))

/-- When the count is finite, a finite subset already has the same count. -/
theorem finite_pins (hf : count S < ⊤) :
    ∃ T : Set (Sample c), T.Finite ∧ T ⊆ S ∧ count T = count S := by
  obtain ⟨n,hn,hp,hc⟩ := count_spec hf
  by_contra! h
  have he (T : Set (Sample c)) (hT : T.Finite) (hs : T ⊆ S) : count T < (n:ℕ∞) := by
    rw [← hn]
    exact (count_mono hs).lt_of_ne (h T hT hs)
  have hpos : 0 < n := by
    have hi := he ∅ finite_empty (empty_subset _)
    by_contra! hz
    rw [show n = 0 by omega,Nat.cast_zero] at hi
    exact (not_lt_of_ge bot_le) hi
  have hlt : count S ≤ ((n-1:ℕ):ℕ∞) := by
    apply count_finite_test
    intro A hA hs
    obtain ⟨m,hm,_,_⟩ := count_spec ((count_mono hs).trans_lt hf)
    have hi := he A hA hs
    rw [hm,ENat.natCast_lt_natCast] at hi
    rw [hm,ENat.natCast_le_natCast]
    omega
  rw [hn,ENat.natCast_le_natCast] at hlt
  omega

end Variation

end CyclicDelay
