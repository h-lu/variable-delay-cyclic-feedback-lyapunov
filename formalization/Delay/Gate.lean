module

public import Delay.Periodic
public import Delay.Obstruction

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

/-- The zero-product gate (paper (gate)), in the a.e. coefficient convention. -/
def Gated (η : Arguments c) (q : Coeff c) : Prop :=
  ∀ j, ∀ᵐ t, lag η j.val t = 0 ∨ q.back j t = 0

variable {η : Arguments c} {q : Coeff c} {J : Set (Link c)} {b : Bounds}

theorem Clocks.lag_continuous (h : Clocks η) (i : Row c) : Continuous (lag η i) :=
  continuous_id.sub (h i).1

theorem lag_zero_read {i : Row c} {t : ℝ} (h : lag η i t = 0) : η.read i t = t :=
  (sub_eq_zero.mp h).symm

theorem two_link (hm : c.m = 2) (j : Link c) : j.val.val = 1 := by
  have := j.val.isLt
  have := j.property
  omega

theorem two_inputs (hc : c.m = 2 ∧ c.δ = 1) (j : Link c) :
    rowSign j.val = 1 ∧ sender j.val = first c ∧ previous j.val = first c := by
  have he := two_link hc.1 j
  simp [rowSign, sender, hc.1, hc.2, he]
  exact Fin.ext (by simp [previous, first, he])

def Bounds.twice (b : Bounds) : Bounds :=
  ⟨2*b.M, b.β, by linarith [b.hM], b.hβ, by linarith [b.hM,b.hβM]⟩

def transferred (η : Arguments c) (t : ℝ) : Prop :=
  c.m = 2 ∧ c.δ = 1 ∧ lag η (first c) t = 0

def gatedCoeff (η : Arguments c) (q : Coeff c) : Coeff c where
  a := q.a
  b i t := q.b i t +
    if hi : i.val = 0 then 0 else if transferred η t then q.back ⟨i,hi⟩ t else 0
  back j t := if transferred η t then 0 else q.back j t

/-- In the exceptional positive two-row system the current reverse input in
row one can be included in the last forward coefficient whenever clock zero
is the identity at that time. Both observations stay unchanged. -/
theorem gatedCoeff_eq (η : Arguments c) (q : Coeff c) :
    rhs (gatedCoeff η q) η = rhs q η := by
  funext t φ i
  by_cases hi : i.val = 0
  · simp [rhs, reverseTerm, gatedCoeff, hi]
  by_cases ht : transferred η t
  · obtain ⟨hs, hf, hp⟩ := two_inputs ⟨ht.1, ht.2.1⟩ (⟨i,hi⟩ : Link c)
    change rowSign i = 1 at hs
    change sender i = first c at hf
    change previous i = first c at hp
    have he : (observe η t φ i).2 = φ (origin c) (previous i) := by
      have hw : (⟨η.read (sender i) t - t, η.band (sender i) t⟩ : Window c) = origin c := by
        apply Subtype.ext
        change η.read (sender i) t - t = 0
        rw [hf, lag_zero_read ht.2.2, sub_self]
      simp only [observe, hw]
      rw [hf, hp]
    simp only [rhs, reverseTerm, gatedCoeff, he, hs, ht, ite_true, dite_eq_right hi, origin]
    ring
  · simp [rhs, reverseTerm, gatedCoeff, hi, ht]

theorem gatedCoeff_bounds (h : BoundedBy q b) (hη : Clocks η) :
    BoundedBy (gatedCoeff η q) b.twice := by
  have ht : MeasurableSet {t | transferred η t} := by
    unfold transferred
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (isClosed_eq (hη.lag_continuous _) continuous_const).measurableSet)
  constructor
  · intro i
    refine ⟨⟨(h.1 i).1.1, ?_⟩, ?_, ?_⟩
    · filter_upwards [(h.1 i).1.2] with t ht'
      exact ⟨by change -(2*b.M) ≤ q.a i t; linarith [b.hM,ht'.1],
        by change q.a i t ≤ 2*b.M; linarith [b.hM,ht'.2]⟩
    · apply AEMeasurable.add (h.1 i).2.1
      by_cases hi : i.val = 0
      · simp only [dite_eq_left hi]
        exact aemeasurable_const
      · simp only [dite_eq_right hi]
        apply ((h.2 ⟨i,hi⟩).1.indicator ht).congr
        filter_upwards with t
        simp [Set.indicator]
    · have hr : ∀ᵐ t, ∀ j, q.back j t ∈ Icc 0 b.M :=
        ae_all_iff.mpr fun j => (h.2 j).2
      filter_upwards [(h.1 i).2.2, hr] with t hb hc
      change q.b i t + _ ∈ Icc b.β (2*b.M)
      split
      · exact ⟨by linarith [hb.1], by linarith [hb.2,b.hM]⟩
      · next hi =>
        split
        · exact ⟨by linarith [hb.1,(hc ⟨i,hi⟩).1], by linarith [hb.2,(hc ⟨i,hi⟩).2]⟩
        · exact ⟨by linarith [hb.1], by linarith [hb.2,b.hM]⟩
  · intro j
    refine ⟨((h.2 j).1.indicator ht.compl).congr ?_, ?_⟩
    · filter_upwards with t
      by_cases ht' : transferred η t <;> simp [Set.indicator,gatedCoeff,ht']
    filter_upwards [(h.2 j).2] with t hj
    change (if transferred η t then 0 else q.back j t) ∈ Icc 0 (2*b.M)
    split
    · exact ⟨le_rfl, by linarith [b.hM]⟩
    · exact ⟨hj.1, by linarith [hj.2,b.hM]⟩

theorem GraphCondition.gated (hg : GraphCondition η J) (hs : Supported J q) :
    Gated η (gatedCoeff η q) := by
  intro j
  by_cases hj : j ∈ J
  · filter_upwards with t
    by_cases hlag : lag η j.val t = 0
    · exact .inl hlag
    have h := hg j hj
    split at h
    · next hc =>
      have ht : transferred η t := ⟨hc.1,hc.2,(mul_eq_zero.mp (h t)).resolve_left hlag⟩
      exact .inr (ite_eq_left ht)
    · exact .inl (h t)
  · filter_upwards [hs j hj] with t ht
    exact .inr (by simp [gatedCoeff,ht])

theorem GraphCondition.realization (hg : GraphCondition η J) (hη : Clocks η)
    (hq : OfPattern J q) :
    ∃ q' b', Gated η q' ∧ BoundedBy q' b' ∧ rhs q' η = rhs q η := by
  obtain ⟨hs,b,hb⟩ := hq
  exact ⟨_,_,hg.gated hs,gatedCoeff_bounds hb hη,gatedCoeff_eq _ _⟩

end CyclicDelay
