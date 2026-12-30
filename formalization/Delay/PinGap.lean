module

public import Delay.PairEstimate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Variation

def Clear (T : Set (Sample c)) (a d : Mark c) : Prop :=
  ∀ r : Mark c, r.point ∈ T → ¬ (a.loc < r.loc ∧ r.loc < d.loc)

def Vacant (T : Set (Sample c)) (a : Mark c) : Prop :=
  ∀ r : Mark c, r.point ∈ T → r.loc ≠ a.loc

variable {S T : Set (Sample c)} {A B D : Mark c} {n : ℕ}
  {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c}
  {d e : Cut c} {i : Row c} {a z s t σ : ℝ}

theorem Clear.mono (hg : Clear T A D) (hs : S ⊆ T) : Clear S A D :=
  fun _ hp => hg _ (hs hp)

theorem Clear.join (h : Clear T A B) (h' : Clear T B D) (hv : Vacant T B) :
    Clear T A D := by
  intro p hp he
  rcases (hv p hp).lt_or_gt with hl|hl
  · exact h p hp ⟨he.1,hl⟩
  · exact h' p hp ⟨hl,he.2⟩

theorem Clear.one_turn (h : Clear T A D) (ht : T.Nonempty) : D.loc ≤ A.next.loc := by
  obtain ⟨p,hp⟩ := ht
  by_contra! hlt
  rcases lt_or_ge A.point.loc p.loc with hl|hl
  · have he : (Mark.mk A.turn p).loc < A.next.loc :=
      mark_lt.mpr (.inl (by change A.turn < A.turn+1; omega))
    exact h ⟨A.turn,p⟩ hp ⟨mark_lt.mpr (.inr ⟨rfl,hl⟩), he.trans hlt⟩
  · have he : (Mark.mk (A.turn+1) p).loc ≤ A.next.loc := mark_le.mpr (.inr ⟨rfl,hl⟩)
    exact h ⟨A.turn+1,p⟩ hp ⟨mark_lt.mpr (.inl (by change A.turn < A.turn+1; omega)),
      he.trans_lt hlt⟩

theorem clear_next (η : Arguments c) (d : Cut c) (x : Curve c) (i : Row c) :
    Clear (available η d x) (current d x i) (toRight η d x i) :=
  fun _ hp he => he.2.not_ge (next_immediate hp he.1)

theorem clear_preceding (h : FeasibleCut η d) (hη : Clocks η) (hi : i.val ≠ 0)
    (hl : lag η i (d i) = 0) (x : Curve c) :
    Clear (available η d x) (toLeft d x i) (current d x i) :=
  fun _ hp he => he.1.not_ge (left_immediate hi (h.singleton hη hi hl).2 hp he.2)

structure Locked (η : Arguments c) (d : Cut c) (x : Curve c) (T : Set (Sample c)) : Prop where
  sub : T ⊆ untrimmed η d x
  live : T.Nonempty
  finite : count (untrimmed η d x) < ⊤
  maximal : count T = count (untrimmed η d x)

theorem Locked.valid (h : Locked η d x T) : T ⊆ available η d x :=
  fun _ hp => (h.sub hp).1

theorem mark_live (h : A.point ∈ available η d x) (hne : σ*A.val ≠ 0) :
    A.point ∈ untrimmed η d x := by
  exact ⟨h,abs_pos.mpr fun he => hne (by simp [Mark.val,he])⟩

theorem marked_opposite {p r : ℝ} (hs : |σ| = 1) (hp : σ*p < 0) (hr : 0 < σ*r) :
    p*r < 0 := by
  have he := mul_neg_of_neg_of_pos hp hr
  rwa [mul_mul_mul_comm, ← sq, ← sq_abs,hs,one_pow,one_mul] at he

theorem Locked.impossible (h : Locked η d x T)
    (ha : A.point ∈ available η d x) (hb : B.point ∈ available η d x)
    (hd : D.point ∈ available η d x) (hle : A.loc ≤ B.loc) (hle' : B.loc ≤ D.loc)
    (hs : |σ| = 1) (h₁ : σ*A.val < 0) (h₂ : 0 < σ*B.val) (h₃ : σ*D.val < 0)
    (hc : Clear T A D) : False := by
  have ht : Triple (untrimmed η d x) A B D :=
    ⟨mark_live ha h₁.ne,mark_live hb h₂.ne',mark_live hd h₃.ne,hle,hle',
      hc.one_turn h.live,marked_opposite hs h₁ h₂,by rw [mul_comm]; exact marked_opposite hs h₃ h₂⟩
  exact (ht.drop h.finite h.sub fun p hp r => hc ⟨r,p⟩ hp).ne h.maximal

theorem finite_nonempty_pins (hl : S.Nonempty) (hf : count S < ⊤) :
    ∃ T : Set (Sample c), T.Finite ∧ T ⊆ S ∧ T.Nonempty ∧ count T = count S := by
  obtain ⟨T,hT,hs,he⟩ := finite_pins hf
  obtain ⟨p,hp⟩ := hl
  have hu := insert_subset hp hs
  exact ⟨insert p T,hT.insert _,hu,insert_nonempty _ _,
    le_antisymm (count_mono hu) (he.ge.trans (count_mono (subset_insert _ _)))⟩

theorem Flat.lock_pins (h : Flat η q b x a z) (hd : FeasibleCut η d)
    (ha : ∀ i, a ≤ d i) (hz : ∀ i, d i ≤ z)
    {ι : Type} {l : Filter ι} {F : ι → Cut c}
    (hl : ∀ i, Tendsto (fun u => F u i) l (𝓝 (d i)))
    (hc : ∀ᶠ u in l, FeasibleCut η (F u) ∧ (∀ i, a ≤ F u i) ∧ (∀ i, F u i ≤ z)) :
    ∃ T : Set (Sample c), T.Finite ∧ T ⊆ untrimmed η d x ∧
      ∀ᶠ u in l, Locked η (F u) x (project η (F u) x '' T) := by
  obtain ⟨hs,he⟩ := h.along hd ha hz
  obtain ⟨T,hT,hsub,ht,heq⟩ := finite_nonempty_pins hs (he.trans_lt h.finite)
  refine ⟨T,hT,hsub,?_⟩
  filter_upwards [hc,pins_persist h.clocks (w := fun _ => 0) continuous_const
    (fun _ => le_rfl) hT hsub hl (hc.mono fun _ hu => hu.1)] with u hu hv
  have hh := (h.along hu.1 hu.2.1 hu.2.2).2
  refine ⟨hv.1,ht.image _,hh.trans_lt h.finite,le_antisymm (count_mono hv.1) ?_⟩
  exact (hh.trans (heq.trans he).symm).le.trans hv.2

theorem projected_vacant {ι : Type} {l : Filter ι} {F : ι → Cut c} {P : ι → Mark c}
    (hη : Clocks η) (hT : T.Finite) (hsub : T ⊆ untrimmed η d x)
    (hl : ∀ i, Tendsto (fun u => F u i) l (𝓝 (d i)))
    (ha : ∀ u, (P u).point ∈ available η (F u) x)
    (hz : Tendsto (fun u => (P u).point.value) l (𝓝 0)) :
    ∀ᶠ u in l, Vacant (project η (F u) x '' T) (P u) := by
  have hn (p : Sample c) (hp : p ∈ T) :
      ∀ᶠ u in l, (project η (F u) x p).value ≠ (P u).point.value := by
    have h' := hsub hp
    have ht := clamped_tendsto hη h'.1.1 hl
    have he : Tendsto (fun u => (project η (F u) x p).value) l (𝓝 p.value) := by
      rw [h'.1.2]
      exact (continuous_coord x _).continuousAt.tendsto.comp ht
    have he' := (he.sub hz).eventually_ne (by rw [sub_zero]; exact abs_pos.mp h'.2 : p.value-0 ≠ 0)
    exact he'.mono fun v hv => sub_ne_zero.mp hv
  filter_upwards [hT.eventually_all.mpr hn] with u hu
  rintro r ⟨p,hp,hpr⟩ he
  have hl' : r.point.loc = (P u).point.loc := (Prod.mk.inj (toLex.injective he)).2
  have hxy := Prod.mk.inj (toLex.injective hl')
  apply hu p hp
  rw [hpr]
  have hr : r.point.value = x r.point.time r.point.row := by rw [← hpr]; rfl
  rw [hr,(ha u).2,hxy.1,hxy.2]

end Variation

end CyclicDelay
