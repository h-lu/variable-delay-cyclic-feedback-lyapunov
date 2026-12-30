module

public import Delay.Transverse

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Variation

def GenericAt (f : ℝ → ℝ) (t : ℝ) := f t = 0 → ∀ᶠ u in 𝓝 t, f u = 0

theorem generic_one {f : ℝ → ℝ} (hf : Continuous f) {S : Set ℝ}
    (ho : IsOpen S) (hs : S.Nonempty) :
    ∃ T ⊆ S, IsOpen T ∧ T.Nonempty ∧ ∀ t ∈ T, GenericAt f t := by
  by_cases h : ∀ t ∈ S, f t = 0
  · exact ⟨S,Subset.rfl,ho,hs,fun _ ht _ => Eventually.mono (ho.mem_nhds ht) (fun _ hu => h _ hu)⟩
  push Not at h
  obtain ⟨s,hs,he⟩ := h
  exact ⟨S ∩ {t | f t ≠ 0},inter_subset_left,ho.inter (isOpen_ne_fun hf continuous_const),
    ⟨s,hs,he⟩,fun _ ht hz => (ht.2 hz).elim⟩

theorem generic_many {ι : Type} (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (A : Finset ι) {S : Set ℝ} (ho : IsOpen S) (hs : S.Nonempty) :
    ∃ T ⊆ S, IsOpen T ∧ T.Nonempty ∧ ∀ i ∈ A, ∀ t ∈ T, GenericAt (f i) t := by
  induction A using Finset.induction_on with
  | empty => exact ⟨S,Subset.rfl,ho,hs,by simp⟩
  | @insert i A _ ih =>
    obtain ⟨V,hV,ho',hs',hV'⟩ := ih
    obtain ⟨T,hT,h₁,h₂,h₃⟩ := generic_one (hf i) ho' hs'
    refine ⟨T,hT.trans hV,h₁,h₂,?_⟩
    intro j hj t ht
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact h₃ t ht
    · exact hV' j hj t (hT ht)

structure OrdinaryCut (η : Arguments c) (x : Curve c) (t : ℝ) : Prop where
  regular : ∀ i s, s ∈ Icc (η.read i t) t → x s i = 0 → drive η x i s ≠ 0
  ends : ∀ i s, s ∈ Icc (η.read i t) t → x s i = 0 →
    s ∈ Ioo (η.read i t) t ∨ (η.read i t = t ∧ s = t ∧ Silent x t i)

variable {η : Arguments c} {x : Curve c} {i : Row c} {b : Bounds}
  {q : Coeff c} {a z s u v t σ : ℝ}

theorem neg_orient {r : ℝ} (h : r ≠ 0) : ∃ σ : ℝ, |σ| = 1 ∧ σ*r < 0 := by
  obtain ⟨σ,hσ,hσ'⟩ := orient r
  exact ⟨-σ,by rw [abs_neg,hσ],by rw [neg_mul,hσ']; exact neg_neg_of_pos (abs_pos.mpr h)⟩

theorem generic_ends (h : ExactOn η q b x a z) (ha : a ≤ η.read i t) (hz : t ≤ z)
    (hr : GenericAt (fun u => x u i) t) (hl : GenericAt (fun u => x (η.read i u) i) t)
    (hs : s ∈ Icc (η.read i t) t) (hx : x s i = 0) (hd : drive η x i s ≠ 0) :
    s ∈ Ioo (η.read i t) t ∨ (η.read i t = t ∧ s = t ∧ Silent x t i) := by
  obtain ⟨σ,hσ,hσ'⟩ := neg_orient hd
  have hh := h.stored_cross hs ha hz hx hσ hσ'
  rcases hs.2.eq_or_lt with rfl|hst
  · have he : Silent x s i := (hr hx).filter_mono nhdsWithin_le_nhds
    refine Or.inr ⟨hs.1.eq_or_lt.resolve_right ?_,rfl,he⟩
    intro ht
    obtain ⟨u,hu,hu'⟩ := (he.and (hh.1 ht)).exists
    simp [hu] at hu'
  · refine Or.inl ⟨hs.1.eq_or_lt.resolve_left ?_,hst⟩
    intro ht
    have he : Tendsto (η.read i) (𝓝[>] t) (𝓝[>] s) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · rw [← ht]
        exact (h.clocks i).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact ht.symm.trans_lt ((h.clocks i).2 hw)
    have h₀ : ∀ᶠ w in 𝓝[>] t, x (η.read i w) i = 0 :=
      (hl (show x (η.read i t) i = 0 by rw [ht,hx])).filter_mono nhdsWithin_le_nhds
    obtain ⟨w,hw,hw'⟩ := (h₀.and (he.eventually (hh.2 hst))).exists
    simp [hw] at hw'

theorem Flat.ordinary (h : Flat η q b x a z)
    (hu : a+4*breadth c ≤ u) (huv : u < v) (hz : v ≤ z) :
    ∃ t ∈ Ioo u v, OrdinaryCut η x t := by
  obtain ⟨S,hS,ho,hs,h₁⟩ := generic_many (fun i t => x t i) (continuous_coord x)
    Finset.univ isOpen_Ioo (nonempty_Ioo.mpr huv)
  obtain ⟨T,hT,_,⟨t,ht⟩,h₂⟩ := generic_many (fun i t => x (η.read i t) i)
    (fun i => (continuous_coord x i).comp (h.clocks i).1) Finset.univ ho hs
  have ht' := hS (hT ht)
  have he (i : Row c) : a < η.read i t-3*breadth c := by
    linarith [ht'.1,(η.band i t).1,breadth_ge c]
  have htz := ht'.2.le.trans hz
  have hd (i : Row c) (s : ℝ) (hs : s ∈ Icc (η.read i t) t) (hx : x s i = 0) :
      drive η x i s ≠ 0 :=
    fun hd => h.no_adjacent (by linarith [he i,hs.1] : a < s-3*breadth c)
      (hs.2.trans htz) (adjacent_iff_drive.mpr ⟨i,hx,hd⟩)
  exact ⟨t,ht',hd,fun i s hs hx => generic_ends h.toExactOn
    (by linarith [he i,breadth_pos c]) htz (h₁ i (Finset.mem_univ _) t (hT ht))
    (h₂ i (Finset.mem_univ _) t ht) hs hx (hd i s hs hx)⟩

end Variation

end CyclicDelay
