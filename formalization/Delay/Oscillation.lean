module

public import Delay.AlignedChain

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


def OscLeft (f : ℝ → ℝ) (s : ℝ) :=
  ∀ u < s, ∀ σ : ℝ, |σ| = 1 → ∃ v ∈ Ioo u s, 0 < σ*f v

def OscRight (f : ℝ → ℝ) (s : ℝ) :=
  ∀ u > s, ∀ σ : ℝ, |σ| = 1 → ∃ v ∈ Ioo s u, 0 < σ*f v

def Osc (f : ℝ → ℝ) (s : ℝ) := OscLeft f s ∨ OscRight f s

variable {f g : ℝ → ℝ} {a s t z u σ : ℝ}

theorem Osc.zero (h : Osc f s) (hc : Continuous f) : f s = 0 := by
  by_contra he
  obtain ⟨τ,hτ,ht⟩ := orient_neg he
  obtain ⟨u,v,hs,hneg⟩ := ((continuous_const.mul hc).continuousAt.eventually_lt
    continuousAt_const ht).exists_Ioo_subset
  rcases h with hl|hr
  · obtain ⟨w,hw,hp⟩ := hl u hs.1 _ hτ
    exact hp.not_ge (le_of_lt (hneg ⟨hw.1,hw.2.trans hs.2⟩))
  · obtain ⟨w,hw,hp⟩ := hr v hs.2 _ hτ
    exact hp.not_ge (le_of_lt (hneg ⟨hs.1.trans hw.1,hw.2⟩))

theorem Osc.transfer (h : Osc f s) (ρ : ℝ ≃o ℝ) (δ : ℝ) (hd : |δ| = 1)
    (he : ∀ v τ, |τ| = 1 → 0 < τ*f v → 0 < (τ*δ)*g (ρ v)) :
    Osc g (ρ s) := by
  have ha (τ : ℝ) (hτ : |τ| = 1) : |τ*δ| = 1 := by rw [abs_mul,hτ,hd,mul_one]
  have hb (v τ : ℝ) (hτ : |τ| = 1) (hv : 0 < τ*δ*f v) : 0 < τ*g (ρ v) := by
    simpa only [mul_assoc τ δ δ,← sq,← sq_abs δ,hd,one_pow,mul_one] using he v _ (ha _ hτ) hv
  rcases h with hl|hr
  · left
    intro u hu τ hτ
    obtain ⟨v,hv,hp⟩ := hl _ (ρ.symm_apply_lt.mpr hu) _ (ha _ hτ)
    exact ⟨ρ v,⟨ρ.symm_apply_lt.mp hv.1,ρ.strictMono hv.2⟩,hb _ _ hτ hp⟩
  · right
    intro u hu τ hτ
    obtain ⟨v,hv,hp⟩ := hr _ (ρ.lt_symm_apply.mpr hu) _ (ha _ hτ)
    exact ⟨ρ v,⟨ρ.strictMono hv.1,ρ.lt_symm_apply.mp hv.2⟩,hb _ _ hτ hp⟩

namespace Variation

def digit (x : ℝ) : ℕ := if x < 0 then 1 else 0

theorem digit_le (x : ℝ) : digit x ≤ 1 := by unfold digit; split <;> omega

theorem digit_sign (x : ℝ) (hx : x ≠ 0) : 0 < shade (digit x)*x := by
  rcases hx.lt_or_gt with h|h
  · simp [digit,h,shade]
  · simp [digit,h.not_gt,shade,h]

theorem digit_mul {x : ℝ} (hσ : |σ| = 1) (hx : x ≠ 0) (hh : 0 ≤ σ*x) :
    0 < shade (digit σ)*x := by
  have hn : σ ≠ 0 := abs_pos.mp (by rw [hσ]; exact one_pos)
  exact shade_congr (digit_sign σ hn) (hh.lt_of_ne (mul_ne_zero hn hx).symm)

theorem shade_pad (k j : ℕ) : shade ((j+2*k : ℕ) : ℤ) = shade j := by
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,shade_add,shade_two,mul_one]

/-- Monotone labels on a compact interval. Zero values impose no sign. -/
def Coded (f : ℝ → ℝ) (a z : ℝ) :=
  ∃ ℓ : ℝ → ℕ, Monotone ℓ ∧ ∀ s ∈ Icc a z, f s ≠ 0 → 0 < shade (ℓ s)*f s

theorem Coded.restrict (h : Coded f a z) (ha : a ≤ s) (hz : t ≤ z) :
    Coded f s t := by
  obtain ⟨ℓ,hm,hl⟩ := h
  exact ⟨ℓ,hm,fun r hr => hl _ (Icc_subset_Icc ha hz hr)⟩

theorem Coded.point (f : ℝ → ℝ) (s : ℝ) : Coded f s s := by
  refine ⟨fun _ => digit (f s),monotone_const,?_⟩
  intro r hr
  rw [le_antisymm hr.2 hr.1]
  exact digit_sign _

theorem Coded.join (h : Coded f a s) (h' : Coded f s z) : Coded f a z := by
  obtain ⟨l,hm,hl⟩ := h
  obtain ⟨r,hm',hr⟩ := h'
  refine ⟨fun v => if v ≤ s then l v else r v + 2*l s,?_,?_⟩
  · intro u v hu
    dsimp only
    split <;> split
    · exact hm hu
    · next h _ => have := hm h; omega
    · next h h' => exact (h (hu.trans h')).elim
    · exact Nat.add_le_add_right (hm' hu) _
  · intro t ht
    dsimp only
    split
    · next he => exact hl t ⟨ht.1,he⟩
    · next he =>
      rw [shade_pad]
      exact hr t ⟨le_of_not_ge he,ht.2⟩

theorem coded_left (h : ¬OscLeft f s) : ∃ u < s, Coded f u s := by
  unfold OscLeft at h
  push Not at h
  obtain ⟨r,hr,τ,hτ,he⟩ := h
  obtain ⟨u,hu,hu'⟩ := exists_between hr
  refine ⟨u,hu',fun t => if t < s then digit (-τ) else digit (f s)+2*1,?_,?_⟩
  · intro v w hv
    have := digit_le (-τ)
    dsimp only
    split <;> split <;> first | omega | linarith
  intro t ht hn
  dsimp only
  split
  · next hlt =>
    exact digit_mul (by rw [abs_neg,hτ]) hn (by
      rw [neg_mul]; exact neg_nonneg.mpr (he t ⟨hu.trans_le ht.1,hlt⟩))
  · next hle =>
    have hts := le_antisymm ht.2 (le_of_not_gt hle)
    rw [shade_pad,← hts]
    exact digit_sign _ hn

theorem coded_right (h : ¬OscRight f s) : ∃ u > s, Coded f s u := by
  unfold OscRight at h
  push Not at h
  obtain ⟨r,hr,τ,hτ,he⟩ := h
  obtain ⟨u,hu,hu'⟩ := exists_between hr
  refine ⟨u,hu,fun t => if t ≤ s then digit (f s) else digit (-τ)+2*1,?_,?_⟩
  · intro v w hv
    have := digit_le (f s)
    dsimp only
    split <;> split <;> first | omega | linarith
  intro t ht hn
  dsimp only
  split
  · next hle =>
    rw [← le_antisymm hle ht.1]
    exact digit_sign _ hn
  · next hlt =>
    rw [shade_pad]
    exact digit_mul (by rw [abs_neg,hτ]) hn (by
      rw [neg_mul]; exact neg_nonneg.mpr (he t ⟨lt_of_not_ge hlt,ht.2.trans_lt hu'⟩))

theorem coded_of_no_osc (ha : a ≤ z) (h : ∀ s ∈ Icc a z, ¬Osc f s) : Coded f a z := by
  let S := {t | Coded f a t}
  have hc : IsClosed (S ∩ Icc a z) := by
    apply isClosed_iff_frequently.mpr
    intro s hs
    have ht := isClosed_Icc.mem_of_frequently_of_tendsto
      (hs.mono fun _ hh => hh.2) tendsto_id
    refine ⟨?_,ht⟩
    obtain ⟨u,hu,hc⟩ := coded_left (show ¬OscLeft f s from fun ho => h s ht (.inl ho))
    obtain ⟨t,⟨ht',_⟩,hut⟩ := (hs.and_eventually (lt_mem_nhds hu)).exists
    rcases le_total s t with he|he
    · exact Coded.restrict ht' le_rfl he
    · exact Coded.join ht' (hc.restrict (le_of_lt hut) le_rfl)
  have hh : Icc a z ⊆ S := by
    apply hc.Icc_subset_of_forall_mem_nhdsWithin (Coded.point _ _)
    intro s hs
    obtain ⟨u,hu,hc⟩ := coded_right
      (show ¬OscRight f s from fun ho => h s (Ico_subset_Icc_self hs.2) (.inr ho))
    filter_upwards [Ioo_mem_nhdsGT hu] with t ht
    exact Coded.join hs.1 (hc.restrict le_rfl ht.2.le)
  exact hh (right_mem_Icc.mpr ha)

end Variation

end CyclicDelay
