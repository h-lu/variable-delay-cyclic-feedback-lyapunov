module

public import Delay.Adverse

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
  {y : Curve c} {s t σ : ℝ} {i : Row c} {u v : ℕ → ℝ}
  {m w : ℕ → Mark c} {a b : ℕ → Sample c} {e f : Site c}

def Stays (d : ℕ → Trial c p) (x : ℕ → Curve c) (t : ℝ) (a : ℕ → Sample c) :=
  ∀ᶠ n in along, a n ∈ retained (d n).η (cost (d n)) (x n) t

theorem Stays.live (h : Stays d x t a) : ∀ᶠ n in along, 0 < |(a n).value| :=
  h.mono fun n hn => (mul_nonneg (cost_bound (d n)) (norm_nonneg _)).trans_lt hn.2

theorem Stays.orient (h : Stays d x t a) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ᶠ n in along, 0 < σ*(a n).value := by
  rcases along_or.mp (h.live.mono fun _ hn => lt_abs.mp hn) with hh|hh
  · exact ⟨1,abs_one,by simpa only [one_mul]⟩
  · exact ⟨-1,by simp,by simpa only [neg_one_mul]⟩

theorem Stays.extract (h : Stays d x t a) (hl : Limit d x η y) :
    ∃ e : Site c, e.ValidAt η y t ∧ e.Follows a := by
  obtain ⟨i,hi⟩ := (along_exists (P := fun i n => (a n).row = i)).mp
    (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  obtain ⟨σ,hσ,hσ'⟩ := h.orient
  obtain ⟨s,hs,hs'⟩ := (hl.at_cut t).limit_time (u := fun n => (a n).time) (i := i)
    (by
      filter_upwards [h,hi] with n hn hn'
      have hh := (retained_valid hn).1
      rwa [hn'] at hh)
  refine ⟨⟨i,s,σ,hσ⟩,⟨hs,?_⟩,hi,hs',hσ'⟩
  apply ge_of_tendsto ((hl.path.row i hs').const_mul σ)
  filter_upwards [h,hi,hσ'] with n hn hn' hv
  rw [(retained_valid hn).2.1,hn'] at hv
  exact hv.le

theorem Stays.details (h : Stays d x t a) (he : e.Follows a) :
    ∀ᶠ n in along, (a n).time ∈ Icc ((d n).η.read e.row t) t ∧
      cost (d n)*‖segment (x n) t‖ < e.σ*x n (a n).time e.row := by
  filter_upwards [h,he.row,he.oriented] with n hn hr hs
  obtain ⟨ht,hv,hh⟩ := retained_valid hn
  rw [hr] at ht hv
  rw [← sign_abs e.sign hs,hv] at hh
  exact ⟨ht,hh⟩

theorem Site.Follows.opposed (he : e.Follows a) (hf : f.Follows b)
    (h : ∀ᶠ n in along, (a n).value*(b n).value < 0) : f.σ = -e.σ := by
  obtain ⟨n,ha,hb,hn⟩ := (he.oriented.and (hf.oriented.and h)).exists
  have hne : f.σ ≠ e.σ := fun hh =>
    hn.not_ge (sign_agree e.sign ha (hh ▸ hb)).le
  have he' := abs_eq (show (0:ℝ) ≤ 1 from zero_le_one) |>.mp e.sign
  have hf' := abs_eq (show (0:ℝ) ≤ 1 from zero_le_one) |>.mp f.sign
  rcases he' with h₁|h₁ <;> rcases hf' with h₂|h₂ <;> simp_all

theorem Site.Follows.positions (he : e.Follows a) (hf : f.Follows b)
    (ho : ∀ᶠ n in along, (a n).loc ≤ (b n).loc) :
    e.row < f.row ∨ e.row = f.row ∧ e.time ≤ f.time ∧
      ∀ᶠ n in along, (a n).time ≤ (b n).time := by
  by_cases hh : e.row < f.row
  · exact Or.inl hh
  have hv : ∀ᶠ n in along, e.row = f.row ∧ (a n).time ≤ (b n).time := by
    filter_upwards [ho,he.row,hf.row] with n hn hn' hn''
    rw [loc_le,hn',hn''] at hn
    exact hn.resolve_left hh
  have ht := hv.mono fun _ hn => hn.2
  exact Or.inr ⟨hv.exists.choose_spec.1,le_of_tendsto_of_tendsto he.time hf.time ht,ht⟩

theorem collision (hl : Limit d x η y)
    (hr : ∀ᶠ n in along, (d n).run (x n) (t-c.r) t)
    (hy : segment y t ≠ 0) (hc : OrdinaryCut η y t)
    (ha : Stays d x t a) (hb : Stays d x t b)
    (he : e.Follows a) (hf : f.Follows b) (h₁ : e.ValidAt η y t) (h₂ : f.ValidAt η y t)
    (hm : e.Match η y t u m) (hw : f.Match η y t v w)
    (hi : e.row = f.row) (ht : e.time = f.time) (hs : f.σ = -e.σ)
    (ho : ∀ᶠ n in along, (a n).time ≤ (b n).time) :
    ∀ᶠ n in along, (m n).loc ≤ (w n).loc := by
  have hz : y e.time e.row = 0 := by
    have hh := h₂.orientation
    rw [hs,← hi,← ht,neg_mul] at hh
    exact (mul_eq_zero.mp (le_antisymm (neg_nonneg.mp hh) h₁.orientation)).resolve_left
      (abs_pos.mp (by rw [e.sign]; exact one_pos))
  have hn : e.input η y ≠ 0 := mul_ne_zero (abs_pos.mp (by rw [e.sign]; exact one_pos))
    (hc.regular _ _ h₁.stored hz)
  have hd : e.input η y < 0 := by
    rcases hn.lt_or_gt with hh|hh
    · exact hh
    apply False.elim
    have hh' : -e.σ*drive η y e.row e.time < 0 := by rw [neg_mul]; exact neg_neg_of_pos hh
    apply hl.adverse hr hy hz (by rw [abs_neg,e.sign]) hh' he.time (ht.symm ▸ hf.time)
    filter_upwards [ha.details he,hb.details hf,ho] with n hn hn' ho'
    rw [← hi,hs] at hn'
    refine ⟨hn.1.1,ho',hn'.1.2,?_,hn'.2⟩
    rw [neg_mul]
    exact neg_neg_of_pos ((mul_nonneg (cost_bound _) (norm_nonneg _)).trans_lt hn.2)
  have hd' : 0 < f.input η y := by
    rw [Site.input,← ht,← hi,hs,neg_mul]
    exact neg_pos.mpr hd
  have heq : (e.atPin y).loc = (f.atPin y).loc := by simp [Site.atPin,Site.pin,hi,ht]
  filter_upwards [hm.before hz hd,hw.after (by rwa [← hi,← ht]) hd'] with n hn hn'
  exact (hn.trans (heq.trans_lt hn')).le

end Asymptotic

end CyclicDelay
