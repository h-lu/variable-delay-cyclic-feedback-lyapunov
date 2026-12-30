module

public import Delay.Separation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Separation

variable {p : Parameters} {k : Constants} {w : RankBounds} {s t a : ℝ}
  {x y z : History c} {n : ℕ}

namespace System
variable (H : System c p k w)

theorem small_sum (hn : Level c k.P n) (ht : s ≤ t) (hi : H.Cone n s (x+y))
    (hx : H.Outside n t (H.U t s x)) (hy : H.Outside n t (H.U t s y)) :
    ‖x+y‖ ≤ decay p k w (t-s)*(‖x‖+‖y‖) := by
  have hd := H.rates.decay_pos (t-s)
  by_cases he : x+y = 0
  · rw [he,norm_zero]; positivity
  have h₁ := H.separates_mul hn ht hi he hx
  have h₂ := H.separates_mul hn ht hi he hy
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (H.live ht hi he))
  rw [mul_comm ‖x+y‖,mul_add,add_mul, map_add]
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans
  rw [add_mul]
  simpa only [map_add] using add_le_add h₁ h₂

theorem zero_out (n : ℕ) (s : ℝ) : H.StaysOut n s 0 := by
  intro t _ h
  exact h.1 (map_zero _)

theorem add_out (hn : Level c k.P n) (hx : H.StaysOut n s x) (hy : H.StaysOut n s y) :
    H.StaysOut n s (x+y) := by
  intro t ht
  rw [map_add]
  rintro ⟨he,hi⟩
  have hl := H.rates.decay_zero.mul_const (‖H.U t s x‖+‖H.U t s y‖)
  rw [zero_mul] at hl
  obtain ⟨u,hu,hh⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (hl.eventually_lt_const (norm_pos_iff.mpr he))).exists
  have ht' := le_add_of_nonneg_right hu (a := t)
  have hf := H.small_sum hn ht' hi (H.persists ht hx _ ht') (H.persists ht hy _ ht')
  rw [add_sub_cancel_left] at hf
  exact hh.not_ge hf

def slow (n : ℕ) (s : ℝ) : Space c :=
  if h : Level c k.P n then
    { carrier := {x | H.StaysOut n s x}
      zero_mem' := H.zero_out n s
      add_mem' := H.add_out h
      smul_mem' := by
        intro b x hx t ht
        rw [map_smul]
        exact H.scale_out (hx t ht) b }
  else ⊥

theorem mem_slow (hn : Level c k.P n) : x ∈ H.slow n s ↔ H.StaysOut n s x := by
  rw [slow,dite_eq_left hn]; rfl

theorem slow_out (hn : Level c k.P n) (hx : x ∈ H.slow n s) : H.Outside n s x :=
  H.outside ((H.mem_slow hn).mp hx)

theorem slow_map (hn : Level c k.P n) (ht : s ≤ t) :
    MapsTo (H.U t s) (H.slow n s) (H.slow n t) :=
  fun _ hx => (H.mem_slow hn).mpr (H.persists ht ((H.mem_slow hn).mp hx))

theorem limit_out (hn : Level c k.P n) {ι : Type} {l : Filter ι} [l.NeBot]
    {Y : ι → History c} (hy : Tendsto Y l (𝓝 y))
    (hh : ∀ᶠ i in l, H.Outside n (s+k.D) (H.U (s+k.D) s (Y i))) : H.Outside n s y := by
  rintro ⟨he,hi⟩
  have ht := ((hy.const_add (-y)).norm.const_mul (A p k w))
  rw [neg_add_cancel,norm_zero,mul_zero] at ht
  exact (norm_pos_iff.mpr he).not_ge (le_of_tendsto_of_tendsto hy.norm ht
    (hh.mono fun _ h => (H.angle hn (H.neg hi) h).2))

theorem limit_slow (hn : Level c k.P n) {ι : Type} {l : Filter ι} [l.NeBot]
    {Y : ι → History c} (hy : Tendsto Y l (𝓝 y))
    (hh : ∀ t ≥ s, ∀ᶠ i in l, H.Outside n t (H.U t s (Y i))) : y ∈ H.slow n s := by
  apply (H.mem_slow hn).mpr
  intro t ht
  apply H.limit_out hn ((H.U t s).continuous.continuousAt.tendsto.comp hy)
  have hv := le_add_of_nonneg_right H.Dpos.le (a := t)
  filter_upwards [hh _ (ht.trans hv)] with i hi
  simpa only [Function.comp_apply,H.comp ht hv]

theorem slow_closed (hn : Level c k.P n) (s : ℝ) : IsClosed (H.slow n s : Set (History c)) := by
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨z,hz,he⟩ := Asymptotic.of_closure hy
  exact H.limit_slow hn he fun t ht => Eventually.of_forall fun i => (H.mem_slow hn).mp (hz i) _ ht

end System


end CyclicDelay
