module

public import Delay.PlateauEnd

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


theorem receiver_not_last {i : Row c} (hi : i ≠ first c) : receiver i ≠ lastRow c := by
  intro he
  exact hi (by rw [← sender_receiver i,he,(successor_last c).1])

theorem row_induction {P : Row c → Prop} (h₀ : P (first c))
    (h : ∀ i, i ≠ lastRow c → P i → P (sender i)) (i : Row c) : P i := by
  suffices hh : ∀ n (j : Row c), j.val = n → P j from hh _ i rfl
  intro n
  induction n with
  | zero =>
    intro j hj
    rw [show j = first c from Fin.ext hj]
    exact h₀
  | succ n ih =>
    intro j hj
    have hn := receiver_not_last (show j ≠ first c from fun he =>
      by rw [he] at hj; change 0 = n+1 at hj; omega)
    have hk := (successor_nonlast (receiver j) hn).1
    rw [sender_receiver,hj] at hk
    have hp := h _ hn (ih (receiver j) (by omega))
    rwa [sender_receiver] at hp

theorem row_reverse {P : Row c → Prop} (hN : P (lastRow c))
    (h : ∀ i, i ≠ lastRow c → P (sender i) → P i) (i : Row c) : P i := by
  suffices hh : ∀ n (j : Row c), c.m-1-j.val = n → P j from hh _ i rfl
  intro n
  induction n with
  | zero =>
    intro j hj
    rw [show j = lastRow c from Fin.ext (show j.val = c.m-1 by omega)]
    exact hN
  | succ n ih =>
    intro j hj
    have hn : j ≠ lastRow c := fun he => by
      have : j.val = c.m-1 := congrArg Fin.val he
      omega
    exact h j hn (ih _ (by rw [(successor_nonlast _ hn).1]; omega))

variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c}
  {a z u s t v : ℝ} {i : Row c}

theorem Clocks.aligned_left (hη : Clocks η) (i : Row c) (t : ℝ) :
    Tendsto (fun u => aligned η u i) (𝓝[<] t) (𝓝[<] (aligned η t i)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨(hη.aligned_cont i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu using hη.aligned_strict i hu

theorem drive_eq_zero :
    drive η x i s = 0 ↔ x (η.read (sender i) s) (sender i) = 0 := by
  have hn : rowSign i ≠ 0 := abs_pos.mp (by rw [rowSign_abs]; exact one_pos)
  rw [drive,mul_eq_zero,or_iff_right hn]

namespace Variation

/-- The final forced input of the aligned chain has a weak sign and
is not identically zero on any left interval. -/
theorem Flat.end_signal (h : Flat η q b x a z)
    (ha : a < circuit η s) (hs : s ≤ z)
    (hz : alignedVector η x s = 0)
    (hn : ∃ᶠ u in 𝓝[<] s, alignedVector η x u ≠ 0) :
    ∃ σ : ℝ, |σ| = 1 ∧
      (∀ᶠ v in 𝓝[<] (aligned η s (lastRow c)), σ*drive η x (lastRow c) v ≤ 0) ∧
      (∃ᶠ v in 𝓝[<] (aligned η s (lastRow c)), σ*drive η x (lastRow c) v < 0) := by
  obtain ⟨τ,hτ,ht⟩ := h.input_left ha hs (h.gap ha.le hs hz)
  have hf := h.toExactOn.aligned_excitation ha hs hz hn
  have hne : τ ≠ 0 := abs_pos.mp (by rw [hτ]; exact one_pos)
  refine ⟨τ*c.δ,by rw [abs_mul,hτ,delta_modulus,mul_one],?_,?_⟩
  · rw [← aligned_last] at ht
    filter_upwards [(h.clocks.left_limit _ _).eventually ht] with r hr
    rw [drive,(successor_last c).1,(successor_last c).2,← mul_assoc,delta_twice]
    exact hr
  · apply (h.clocks.aligned_left (lastRow c) s).frequently
    apply (hf.and_eventually (h.clocks.circuit_left s |>.eventually ht)).mono
    rintro r ⟨hr,hr'⟩
    rw [drive,(successor_last c).1,(successor_last c).2,← mul_assoc,delta_twice,aligned_last]
    exact hr'.lt_of_ne (mul_ne_zero hne hr)

theorem Flat.no_left_end (h : Flat η q b x a z) (ha : a < circuit η s) (hs : s ≤ z)
    (hz : alignedVector η x s = 0)
    (hn : ∃ᶠ u in 𝓝[<] s, alignedVector η x u ≠ 0) : False := by
  let i := receiver (lastRow c)
  have hi : i ≠ lastRow c := receiver_not_last (first_not_last c).symm
  have hj : sender i = lastRow c := sender_receiver _
  obtain ⟨σ,hσ,ht,hf⟩ := h.end_signal ha hs hz hn
  have hp := h.clocks.path_feasible i ha hs
  have he (u) : h.clocks.alignedPath i u (sender i) = η.read (sender i) u := by
    have hu := aligned_succ η ((h.clocks.alignIso i).symm u) hi
    change h.clocks.alignedPath i u (sender i) =
      η.read (sender i) (h.clocks.alignedPath i u i) at hu
    rwa [h.clocks.path_time] at hu
  have hw : η.read (first c) (h.clocks.alignedPath i (aligned η s i) (lastRow c)) <
      h.clocks.alignedPath i (aligned η s i) (first c) := by
    rw [h.clocks.path_at,aligned_last,aligned_first]
    exact h.gap ha.le hs hz
  have h₂ : x (η.read (sender i) (aligned η s i)) (sender i) = 0 := by
    rw [← aligned_succ _ _ hi]
    exact congrFun hz _
  apply h.pair_weak hi hj hp he hw (congrFun hz i) h₂ hσ
  · rwa [← aligned_succ _ _ hi,hj]
  · rwa [← aligned_succ _ _ hi,hj]

/-- A collapsed aligned vector gives a last active point at most one
circuit earlier. At that point the last two vanishing rows force a drop. -/
theorem Flat.no_collapse (h : Flat η q b x a z)
    (ha : a < s-2*breadth c) (hs : s ≤ z) : alignedVector η x s ≠ 0 := by
  intro hz
  have hh := (circuit_band η s).1
  obtain ⟨u,hu,hn⟩ := h.aligned_active (by linarith [breadth_pos c]) hs hz
  have hne : alignedVector η x u ≠ 0 := fun he => hn (congrFun he (first c))
  obtain ⟨v,hv,hz',hn'⟩ := left_boundary (h.clocks.aligned_vector_cont x) hu.2 hne hz
  exact h.no_left_end (by linarith [hu.1,hv.1,(circuit_band η v).1]) (hv.2.trans hs) hz' hn'

end Variation

end CyclicDelay
