module

public import Delay.Trace

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Asymptotic
open Variation

variable {p : Parameters} {d : ℕ → Trial c p} {x : ℕ → Curve c} {η : Arguments c}
  {y : Curve c} {t : ℝ} {a b : ℕ → Sample c} {e f : Site c}
  {u v : ℕ → ℝ} {m w : ℕ → Mark c} {k : ℕ}

structure Representative (η : Arguments c) (y : Curve c) (t : ℝ)
    (a : ℕ → Sample c) (e : Site c) (u : ℕ → ℝ) (m : ℕ → Mark c) : Prop where
  valid : e.ValidAt η y t
  trace : e.Follows a
  partner : e.Match η y t u m

theorem Stays.representative (ha : Stays d x t a)
    (hl : Limit d x η y) (hr : ∀ᶠ n in along, (d n).run (x n) (t-c.r) t)
    (hc : OrdinaryCut η y t) : ∃ e u m, Representative η y t a e u m := by
  obtain ⟨e,h₁,h₂⟩ := ha.extract hl
  obtain ⟨u,m,hm⟩ := h₁.represent (hl.equation hr) le_rfl le_rfl hc
  exact ⟨e,u,m,h₁,h₂,hm⟩

theorem Representative.compare (he : Representative η y t a e u m)
    (hf : Representative η y t b f v w)
    (hl : Limit d x η y) (hr : ∀ᶠ n in along, (d n).run (x n) (t-c.r) t)
    (hy : segment y t ≠ 0) (hc : OrdinaryCut η y t)
    (ha : Stays d x t a) (hb : Stays d x t b)
    (ho : ∀ᶠ n in along, (a n).loc ≤ (b n).loc)
    (hp : ∀ᶠ n in along, (a n).value*(b n).value < 0) :
    ∀ᶠ n in along, (m n).loc ≤ (w n).loc ∧ (m n).val*(w n).val < 0 := by
  have hs := he.trace.opposed hf.trace hp
  apply Eventually.and
  · rcases he.trace.positions hf.trace ho with hi|⟨hi,ht,hv⟩
    · exact he.partner.order hf.partner (mark_lt.mpr (.inr ⟨rfl,loc_lt.mpr (.inl hi)⟩))
    rcases ht.lt_or_eq with ht|ht
    · exact he.partner.order hf.partner (mark_lt.mpr (.inr
        ⟨rfl,loc_lt.mpr (.inr ⟨hi,ht⟩)⟩))
    · exact collision hl hr hy hc ha hb he.trace hf.trace he.valid hf.valid
        he.partner hf.partner hi ht hs hv
  · filter_upwards [he.partner.oriented,hf.partner.oriented] with n hn hn'
    rw [hs,neg_mul,neg_pos] at hn'
    rw [mul_comm]
    exact marked_opposite e.sign hn' hn

theorem Limit.zigzag_le (hl : Limit d x η y) (hr : ∀ᶠ n in along, (d n).run (x n) (t-c.r) t)
    (hy : segment y t ≠ 0) (hc : OrdinaryCut η y t)
    (hk : parity c k) (hcount : Colorable k (atTime η y t))
    {j : ℕ} {F : ℕ → ℕ → Sample c}
    (hF : ∀ᶠ n in along, Zigzag (retained (d n).η (cost (d n)) (x n) t) j (F n)) :
    j ≤ k := by
  have : Nonempty (Site c) := ⟨⟨first c,0,1,abs_one⟩⟩
  have : Nonempty (Mark c) := ⟨current (commonTime c t) y (first c)⟩
  have hh (i : ℕ) (hi : i ≤ j) : Stays d x t (fun n => F n i) :=
    hF.mono fun _ hn => hn.mem i hi
  choose! E U M hM using fun i (hi : i ≤ j) => (hh i hi).representative hl hr hc
  obtain ⟨ℓ,hℓ⟩ := hcount
  have hm (i : ℕ) (hi : i ≤ j) : ∀ᶠ n in along, (M i n).point ∈ atTime η y t :=
    (hM i hi).partner.near.mono fun _ hn => hn.kept
  have hw (i : ℕ) (hi : i ≤ j) : ∀ᶠ n in along,
      (M 0 n).label k ℓ + (i:ℤ) ≤ (M i n).label k ℓ := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hj : i ≤ j := by omega
      have he := (hM i hj).compare (hM _ hi) hl hr hy hc (hh _ hj) (hh _ hi)
        (hF.mono fun _ hn => hn.order i hi) (hF.mono fun _ hn => hn.opp i hi)
      filter_upwards [ih hj,he,hm _ hj,hm _ hi] with n hn hs ht ht'
      have hlt := (hℓ.lift_order _ _ ht ht' hs.1).lt_of_ne
        (opposite_labels (hℓ.sign_lift hk _ ht) (hℓ.sign_lift hk _ ht') hs.2)
      omega
  have hb := (hM j le_rfl).partner.wrap (hM 0 (Nat.zero_le _)).partner
  obtain ⟨n,hn,hs,ht,ht'⟩ := ((hw j le_rfl).and
    (hb.and ((hm j le_rfl).and (hm 0 (Nat.zero_le _))))).exists
  have he := hℓ.lift_order (M j n) (M 0 n).next ht ht' hs
  rw [Mark.label_next] at he
  omega

/-- At an ordinary cut in a long plateau, the shrinking-threshold count
is eventually no greater than the exact count. -/
theorem Limit.trim (hl : Limit d x η y) (hr : ∀ᶠ n in along, (d n).run (x n) (t-c.r) t)
    (hy : segment y t ≠ 0) (hc : OrdinaryCut η y t) :
    ∀ᶠ n in along, trimmedCount (d n).η (cost (d n)) t (segment (x n) t) ≤
      count (atTime η y t) := by
  rcases eq_or_lt_of_le (le_top : count (atTime η y t) ≤ ⊤) with he|hf
  · rw [he]; exact Eventually.of_forall fun _ => le_top
  obtain ⟨k,he,hk,hcount⟩ := count_spec hf
  rw [he]
  have : Nonempty (Sample c) := ⟨entry y (first c) t⟩
  by_contra hn
  have hh : ∀ᶠ n in along, ∃ F, Zigzag (retained (d n).η (cost (d n)) (x n) t) (k+1) F := by
    filter_upwards [along_not.mp hn] with n h'
    rw [trimmed_eq,count_le_iff hk,colorable_iff_no_zigzag
      (S := retained (d n).η (cost (d n)) (x n) t) (fun _ hp =>
      abs_pos.mp ((mul_nonneg (cost_bound (d n)) (norm_nonneg _)).trans_lt hp.2))] at h'
    exact not_forall_not.mp h'
  obtain ⟨F,hF⟩ := along_choice hh
  exact (Nat.lt_irrefl _) (hl.zigzag_le hr hy hc hk hcount hF)

end Asymptotic

end CyclicDelay
