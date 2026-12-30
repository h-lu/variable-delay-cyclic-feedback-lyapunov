module

public import Delay.PairCut

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


theorem orient_neg {y : ℝ} (hy : y ≠ 0) : ∃ σ : ℝ, |σ| = 1 ∧ σ*y < 0 := by
  obtain ⟨σ,hσ,h⟩ := orient y
  exact ⟨-σ,by rw [abs_neg,hσ],by rw [neg_mul,h]; exact neg_neg_of_pos (abs_pos.mpr hy)⟩

namespace Variation

variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c}
  {i : Row c} {a z s u σ τ : ℝ} {T : Set (Sample c)} {d : Cut c}

theorem project_available (hd : FeasibleCut η d) (x : Curve c) (T : Set (Sample c)) :
    project η d x '' T ⊆ available η d x :=
  image_subset_iff.mpr fun p _ => ⟨clamped_mem hd p,rfl⟩

theorem right_current (hi : i ≠ lastRow c) (he : d (sender i) = η.read (sender i) (d i))
    (x : Curve c) :
    toRight η d x i = current d x (sender i) := by
  simp [toRight,current,hi,he]

theorem Flat.pair_strict (h : Flat η q b x a z) (hi : i ≠ lastRow c)
    (ha : a < η.read (sender i) s) (hs : s ≤ z)
    (h₁ : x s i = 0) (h₂ : x (η.read (sender i) s) (sender i) = 0)
    (hσ : |σ| = 1)
    (ht : ∀ᶠ r in 𝓝[<] (η.read (sender i) s), σ*drive η x (sender i) r < 0) : False := by
  apply h.right_witness_excludes (pairPath h.clocks ha hs) ha h₁ h₂ hσ
    (by rw [(successor_nonlast i hi).2,mul_one] : σ = σ*rowSign i)
    (ht.mono fun _ hh => hh.le) ht.frequently
  intro T _ _
  filter_upwards [(h.clocks.left_limit (sender i) s).eventually ht] with u hu
  have hd := pairCut_valid η i u
  have he := pairCut_sender η hi u
  have hr := right_current hi (by rw [he,pairCut_self] :
    pairCut η i u (sender i) = η.read (sender i) (pairCut η i u i)) x
  refine ⟨toRight η (pairCut η i u) x (sender i),right_available hd _ _,?_,?_,?_⟩
  · rw [hr]; exact (current_lt_right _ _ _ _).le
  · rw [right_val,he]; exact hu
  · rw [hr]; exact (clear_next _ _ _ _).mono (project_available hd _ _)

theorem Flat.pair_next_zero (h : Flat η q b x a z) (hi : i ≠ lastRow c)
    (ha : a < η.read (sender i) s) (hs : s ≤ z)
    (h₁ : x s i = 0) (h₂ : x (η.read (sender i) s) (sender i) = 0) :
    drive η x (sender i) (η.read (sender i) s) = 0 := by
  by_contra he
  obtain ⟨σ,hσ,hn⟩ := orient_neg he
  apply h.pair_strict hi ha hs h₁ h₂ hσ
  exact ((continuous_const.mul (h.clocks.continuous_drive x _)).continuousAt.eventually_lt
    continuousAt_const hn).filter_mono nhdsWithin_le_nhds

def firstCopy (x : Curve c) (r : ℝ) : Mark c := ⟨1,entry x (first c) r⟩

theorem firstCopy_val (x : Curve c) (r : ℝ) :
    (firstCopy x r).val = c.δ * x r (first c) := by simp [firstCopy,Mark.val,entry]

theorem firstCopy_mono {r v : ℝ} (x : Curve c) (h : r ≤ v) :
    (firstCopy x r).loc ≤ (firstCopy x v).loc :=
  mark_le.mpr (.inr ⟨rfl,loc_le.mpr (.inr ⟨rfl,h⟩)⟩)

theorem no_early_pin {r : ℝ} (ht : ∀ p ∈ T, p.row = first c → r ≤ p.time)
    (hd : r ≤ d (first c)) (p : Sample c) (hp : p ∈ project η d x '' T)
    (hrow : p.row = first c) : r ≤ p.time := by
  obtain ⟨w,hw,rfl⟩ := hp
  change w.row = first c at hrow
  exact le_min (by rwa [hrow]) (le_max_of_le_right (ht w hw hrow))

theorem clear_across {r : ℝ} (hsub : T ⊆ available η d x)
    (ht : ∀ p ∈ T, p.row = first c → r ≤ p.time) :
    Clear T (current d x (lastRow c)) (firstCopy x r) := by
  intro p hp he
  have ha := (hsub hp).1.2
  obtain ⟨hl,hr⟩ := he
  rw [mark_lt] at hl hr
  simp only [current,firstCopy,entry,loc_lt] at hl hr
  have ht' : 0 < p.turn := by
    rcases hl with h|⟨_,h|⟨h₁,h₂⟩⟩
    · exact h
    · exact False.elim (h.not_ge (le_last _))
    · rw [h₁] at h₂; exact False.elim (h₂.not_ge ha)
  rcases hr with h|⟨_,h|⟨h₁,h₂⟩⟩
  · omega
  · exact h.not_ge (first_le _)
  · exact h₂.not_ge (ht _ hp h₁)

theorem lower_first (η : Arguments c) (d : Cut c) :
    lowerTime η d (first c) = η.read (first c) (d (lastRow c)) := by
  rw [lowerTime,receiver,ite_eq_left (show (first c).val = 0 from rfl)]

theorem Flat.pair_weak (h : Flat η q b x a z) (hi : i ≠ lastRow c) (hj : sender i = lastRow c)
    {F : ℝ → Cut c} (hp : PathAt η F i s a z)
    (he : ∀ u, F u (sender i) = η.read (sender i) u)
    (hw : η.read (first c) (F s (lastRow c)) < F s (first c))
    (h₁ : x s i = 0) (h₂ : x (η.read (sender i) s) (sender i) = 0)
    (hσ : |σ| = 1)
    (ht : ∀ᶠ r in 𝓝[<] (η.read (sender i) s), σ*drive η x (sender i) r ≤ 0)
    (hf : ∃ᶠ r in 𝓝[<] (η.read (sender i) s), σ*drive η x (sender i) r < 0) : False := by
  have ha : a < η.read (sender i) s := by rw [← he]; exact hp.start _
  apply h.right_witness_excludes hp ha h₁ h₂ hσ
    (by rw [(successor_nonlast i hi).2,mul_one] : σ = σ*rowSign i) ht hf
  intro T _ hsub
  filter_upwards [self_mem_nhdsWithin, ((hp.cont _).continuousAt.eventually_const_lt hw).filter_mono
    (nhdsWithin_le_nhds (s := Iio s))] with u hu hw'
  obtain ⟨v,hv,hv₁,hv₂⟩ :=
    (hf.and_eventually (Ioo_mem_nhdsLT ((h.clocks (sender i)).2 hu))).exists
  let r := η.read (first c) v
  have hr : r < η.read (first c) (F s (lastRow c)) := by
    rw [← hj,he]; exact (h.clocks _).2 hv₂
  have hru := hr.le.trans (le_of_lt hw')
  have hr' : lowerTime η (F u) (first c) ≤ r := by
    rw [lower_first,← hj,he]; exact ((h.clocks _).2 hv₁).le
  have hrz := right_current hi (by rw [hp.time,he] :
    F u (sender i) = η.read (sender i) (F u i)) x
  rw [hj] at hrz
  refine ⟨firstCopy x r,⟨⟨hr',hru⟩,rfl⟩,?_,?_,?_⟩
  · rw [hrz]; exact mark_le.mpr (.inl (show (0:ℤ) < 1 by decide))
  · rw [firstCopy_val]
    rw [drive,hj,(successor_last c).1,(successor_last c).2] at hv
    exact hv
  · rw [hrz]
    apply clear_across (project_available (hp.valid u) _ _)
    apply no_early_pin _ hru
    intro p hpt hrow
    have hl := (hsub hpt).1.1.1
    rw [hrow,lower_first] at hl
    exact hr.le.trans hl

end Variation

end CyclicDelay
