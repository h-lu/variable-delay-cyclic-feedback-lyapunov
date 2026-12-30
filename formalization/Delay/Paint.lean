module

public import Delay.Geometry

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

/-! A sign run on the ordered list can be assigned an integer, with the
sign determined by the parity of the integer. The bound on the range of
integers is precisely what is needed for a signed periodic continuation. -/
namespace Variation

abbrev Place (c : Cycle) := Row c ×ₗ ℝ

structure Sample (c : Cycle) where
  row : Row c
  time : ℝ
  value : ℝ

def Sample.loc (p : Sample c) : Place c := toLex (p.row, p.time)

theorem loc_le {p q : Sample c} :
    p.loc ≤ q.loc ↔ p.row < q.row ∨ p.row = q.row ∧ p.time ≤ q.time :=
  Prod.Lex.toLex_le_toLex

theorem loc_lt {p q : Sample c} :
    p.loc < q.loc ↔ p.row < q.row ∨ p.row = q.row ∧ p.time < q.time :=
  Prod.Lex.toLex_lt_toLex

def shade (i : ℤ) : ℝ := (-1:ℝ)^i

theorem shade_add (i j : ℤ) : shade (i+j) = shade i * shade j :=
  zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0) i j

theorem shade_two (i : ℤ) : shade (2*i) = 1 := by
  unfold shade
  rw [zpow_mul,show (-1:ℝ)^(2:ℤ) = 1 by norm_num,one_zpow]

theorem shade_shift (i j : ℤ) : shade (i-2*j) = shade i := by
  rw [show i-2*j = i+2*(-j) by ring, shade_add,shade_two,mul_one]

theorem shade_sign (i : ℤ) : shade i = 1 ∨ shade i = -1 := by
  have hs : shade i * shade i = 1 := by rw [← shade_add, ← two_mul, shade_two]
  have he : (shade i-1)*(shade i+1) = 0 := by linarith
  rcases mul_eq_zero.mp he with h|h
  · exact .inl (by linarith)
  · exact .inr (by linarith)

theorem shade_sq (i : ℤ) : shade i * shade i = 1 := by rw [← shade_add, ← two_mul,shade_two]

theorem shade_congr {x y : ℝ} {i : ℤ} (hx : 0 < shade i * x) (h : 0 < x*y) :
    0 < shade i * y := by
  rcases mul_pos_iff.mp hx with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact mul_pos h₁ (pos_of_mul_pos_right h h₂.le)
  · rcases mul_pos_iff.mp h with ⟨h',_⟩|⟨_,h'⟩
    · linarith
    · exact mul_pos_of_neg_of_neg h₁ h'

theorem opposite_labels {x y : ℝ} {i j : ℤ} (hx : 0 < shade i * x)
    (hy : 0 < shade j * y) (hop : x*y < 0) : i ≠ j := by
  rintro rfl
  have he := mul_pos hx hy
  rw [mul_mul_mul_comm,shade_sq,one_mul] at he
  exact hop.not_ge he.le

structure Paint (n : ℕ) (S : Set (Sample c)) (ℓ : Sample c → ℤ) : Prop where
  sign : ∀ p ∈ S, 0 < shade (ℓ p) * p.value
  order : ∀ p ∈ S, ∀ q ∈ S, p.loc ≤ q.loc → ℓ p ≤ ℓ q
  width : ∀ p ∈ S, ∀ q ∈ S, ℓ q ≤ ℓ p + (n:ℤ)

def Colorable (n : ℕ) (S : Set (Sample c)) : Prop :=
  ∃ ℓ, Paint n S ℓ

variable {S T : Set (Sample c)} {n m : ℕ} {ℓ : Sample c → ℤ}

theorem Paint.restrict (h : Paint n S ℓ) (hT : T ⊆ S) : Paint n T ℓ :=
  ⟨fun p hp => h.sign p (hT hp),
    fun p hp q hq => h.order p (hT hp) q (hT hq),
    fun p hp q hq => h.width p (hT hp) q (hT hq)⟩

theorem Colorable.restrict (h : Colorable n S) (hT : T ⊆ S) : Colorable n T := by
  obtain ⟨ℓ,hℓ⟩ := h
  exact ⟨ℓ,hℓ.restrict hT⟩

theorem Colorable.mono (h : Colorable n S) (hn : n ≤ m) : Colorable m S := by
  obtain ⟨ℓ,hℓ⟩ := h
  exact ⟨ℓ,hℓ.sign,hℓ.order,fun p hp q hq => (hℓ.width p hp q hq).trans
    (by gcongr)⟩

theorem colorable_empty (c : Cycle) (n : ℕ) : Colorable n (∅ : Set (Sample c)) :=
  ⟨fun _ => 0, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩

/-- Order and signs may be transferred on a finite selection, even if two
consecutive samples of the same sign are represented by the very same point. -/
theorem Colorable.pull (h : Colorable n S) (f : Sample c → Sample c)
    (hf : MapsTo f T S)
    (hs : ∀ p ∈ T, 0 < (f p).value * p.value)
    (ho : ∀ p ∈ T, ∀ q ∈ T, p.loc ≤ q.loc → (f p).loc ≤ (f q).loc) :
    Colorable n T := by
  obtain ⟨ℓ,hℓ⟩ := h
  exact ⟨ℓ ∘ f,fun p hp => shade_congr (hℓ.sign _ (hf hp)) (hs p hp),
    fun p hp q hq he => hℓ.order _ (hf hp) _ (hf hq) (ho p hp q hq he),
    fun p hp q hq => hℓ.width _ (hf hp) _ (hf hq)⟩

/-- A finite witness criterion. Normalize at one anchor to avoid an unbounded
translation of the integer labels, then use compactness of the product. -/
theorem colorable_of_finite (h : ∀ A : Set (Sample c), A.Finite → A ⊆ S → Colorable n A) :
    Colorable n S := by
  rcases S.eq_empty_or_nonempty with he|⟨p,hp⟩
  · rw [he]
    exact colorable_empty _ _
  let X := Icc (-(n:ℤ)) ((n:ℤ)+1)
  let r (u : S × S) : Set (Sample c → X) := {f |
    0 < shade (f u.1.val) * u.1.val.value ∧
      (u.1.val.loc ≤ u.2.val.loc → (f u.1.val).val ≤ (f u.2.val).val) ∧
      (f u.2.val).val ≤ (f u.1.val).val + n}
  have hclosed (u : S × S) : IsClosed (r u) := by
    let P : Set (X × X) := {x |
      0 < shade x.1 * u.1.val.value ∧
        (u.1.val.loc ≤ u.2.val.loc → x.1.val ≤ x.2.val) ∧ x.2.val ≤ x.1.val + n}
    have hP : IsClosed P := (Set.toFinite _).isClosed
    have hc : Continuous (fun f : Sample c → X => (f u.1.val,f u.2.val)) :=
      (continuous_apply _).prodMk (continuous_apply _)
    exact hP.preimage hc
  have hsub (U : Finset (S × S)) : (univ ∩ ⋂ u ∈ U, r u).Nonempty := by
    let left := fun u : S × S => u.1.val
    let right := fun u : S × S => u.2.val
    let A := insert p (left '' (U : Set (S × S)) ∪ right '' (U : Set (S × S)))
    have ha : A.Finite :=
      ((U.finite_toSet.image left).union (U.finite_toSet.image right)).insert _
    have hA : A ⊆ S := by
      rintro x (rfl|⟨u,_,rfl⟩|⟨u,_,rfl⟩)
      · exact hp
      · exact u.1.property
      · exact u.2.property
    obtain ⟨l,hl⟩ := h A ha hA
    have hp' : p ∈ A := mem_insert _ _
    have hn (x : Sample c) (hx : x ∈ A) : l x - 2*(l p / 2) ∈ X := by
      have := hl.width p hp' x hx
      have := hl.width x hx p hp'
      change _ ∈ Icc _ _
      rw [mem_Icc]
      omega
    let f : Sample c → X := fun x => if hx : x ∈ A then ⟨_,hn x hx⟩ else ⟨_,hn p hp'⟩
    have he (x : Sample c) (hx : x ∈ A) : (f x).val = l x - 2*(l p / 2) := by
      simp [f,hx]
    refine ⟨f,mem_univ _,mem_iInter₂.mpr fun u hu => ?_⟩
    have hl' : u.1.val ∈ A := mem_insert_of_mem _ (.inl ⟨u,hu,rfl⟩)
    have hr' : u.2.val ∈ A := mem_insert_of_mem _ (.inr ⟨u,hu,rfl⟩)
    simp only [r, mem_ofPred_eq,he _ hl',he _ hr',shade_shift]
    exact ⟨hl.sign _ hl', fun he' => sub_le_sub (hl.order _ hl' _ hr' he') le_rfl,
      by have := hl.width _ hl' _ hr'; omega⟩
  obtain ⟨f,_,hf⟩ := isCompact_univ.inter_iInter_nonempty r hclosed hsub
  have he (x : Sample c) (hx : x ∈ S) (y : Sample c) (hy : y ∈ S) :=
    show f ∈ r (⟨x,hx⟩,⟨y,hy⟩) from mem_iInter.mp hf _
  exact ⟨fun x => (f x).val,fun x hx => (he x hx x hx).1,
    fun x hx y hy => (he x hx y hy).2.1,fun x hx y hy => (he x hx y hy).2.2⟩

end Variation

end CyclicDelay
