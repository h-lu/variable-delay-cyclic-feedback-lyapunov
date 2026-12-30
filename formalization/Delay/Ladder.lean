module

public import Delay.ChainNorm

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Chain

/-- A chain of scalar integrations with strictly positive masses on
nontrivial intervals. The first coordinate changes only by a positive
scale and the boundary input stays fixed. -/
structure Ladder (n : ℕ) (a z P : ℝ) (φ : ℝ → ℝ → ℝ) (x y : Vec) : Prop where
  one : 1 ≤ P
  time : a ≤ z
  cont : ∀ i ≤ n, Continuous (y i)
  lower : ∀ u v, u < v → 0 < φ u v
  step : ∀ i < n, ∃ f, Flux P φ f ∧ RateEq a z (y i) (fun t => f t*y (i+1) t)
  start : ∃ g, Factor P g ∧ ∀ t, y 0 t = g t*x 0 t
  stop : ∀ t, y n t = x n t
  norm : EquivBound n P x y

variable {A : Tri} {n i : ℕ} {φ : ℝ → ℝ → ℝ} {K a z V W P L : ℝ} {x v y : Vec}

theorem ladder_zero (hb : Band A 0 K φ) (hx : Motion A 0 a z x) : Ladder 0 a z 1 φ x x :=
  ⟨le_rfl,hx.time,hx.cont,hb.positive,fun _ hi => (Nat.not_lt_zero _ hi).elim,
    ⟨fun _ => 1,⟨le_rfl,continuous_const,by simp⟩,by simp⟩,fun _ => rfl,
    by simp [EquivBound]⟩

theorem step_head (hb : Band A (n+1) K φ) (hx : Motion A (n+1) a z x)
    (hv : Reference A (n+1) a z V v)
    (hy : Ladder n a z W φ (diff (n+1) v x) y) :
    ∃ f, Flux (K*(V*V)*W) φ f ∧
      RateEq a z (rescale (n+1) v x 0) (fun t => f t*y 0 t) := by
  obtain ⟨g,hg,he⟩ := hy.start
  have hn : 0 < n+1 := Nat.succ_pos _
  refine ⟨_,(right_flux hb hv hn).mul hg.inv,?_⟩
  apply (rescale_row hb hv hx hn).congr
  filter_upwards [left_vanish hb v] with t ht
  intro _
  rw [ht,zero_mul,sub_zero,he]
  field_simp [(hg.pos t).ne']

theorem ladder_prepend (hb : Band A (n+1) K φ) (hx : Motion A (n+1) a z x)
    (hv : Reference A (n+1) a z V v)
    (hy : Ladder n a z W φ (diff (n+1) v x) y)
    (hV : V ≤ P) (hW : W ≤ P) (hhead : K*(V*V)*W ≤ P)
    (hup : W*(2*V) ≤ P) (hdown : V*(1+n*W) ≤ P) :
    Ladder (n+1) a z P φ x (prepend (rescale (n+1) v x 0) y) := by
  refine ⟨hv.one.trans hV,hx.time,?_,hb.positive,?_,?_,?_,
    hv.prepend_bounds hy.norm hy.one hV hup hdown⟩
  · intro i hi
    cases i with
    | zero =>
      exact (hx.cont 0 (Nat.zero_le _)).div (hv.factor 0).cont (fun t => ((hv.factor 0).pos t).ne')
    | succ i => exact hy.cont i (by omega)
  · intro i hi
    cases i with
    | zero =>
      obtain ⟨f,hf,he⟩ := step_head hb hx hv hy
      exact ⟨f,hf.weaken hhead,he⟩
    | succ i =>
      obtain ⟨f,hf,he⟩ := hy.step i (by omega)
      exact ⟨f,hf.weaken hW,he⟩
  · refine ⟨_,(hv.factor 0).inv.weaken hV,?_⟩
    intro t
    rw [prepend,rescale,div_eq_inv_mul]
  · intro t
    rw [prepend,hy.stop,diff_end]

/-- Uniformity is in the upper coefficient bound, the dimension and
length only. In particular the mass lower function is quantified later. -/
theorem ladder_bound (c : Cycle) (n : ℕ) (hn : n ≤ c.m) (K L : ℝ) :
    ∃ P ≥ (1:ℝ), ∀ (A : Tri) (φ : ℝ → ℝ → ℝ) (a z : ℝ) (x : Vec),
      z-a ≤ L → Band A n K φ → Motion A n a z x → ∃ y, Ladder n a z P φ x y := by
  induction n generalizing K with
  | zero =>
    exact ⟨1,le_rfl,fun _ _ _ _ x _ hb hx => ⟨x,ladder_zero hb hx⟩⟩
  | succ n ih =>
    let V := refSize K L
    obtain ⟨W,hw,ih'⟩ := ih (by omega) (2*(K*(V*V)))
    let P := max (max V W) (max (K*(V*V)*W) (max (W*(2*V)) (V*(1+n*W))))
    have hW : W ≤ P := le_max_of_le_left (le_max_right _ _)
    refine ⟨P,hw.trans hW,?_⟩
    intro A φ a z x hl hb hx
    obtain ⟨v,hv⟩ := hb.reference hn hx.time hl
    obtain ⟨y,hy⟩ := ih' _ _ _ _ _ hl (hb.reduced_band hv) (diff_motion hb hv hx)
    exact ⟨_,ladder_prepend hb hx hv hy (le_max_of_le_left (le_max_left _ _)) hW
      (le_max_of_le_right (le_max_left _ _))
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
      (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩

end Chain

end CyclicDelay
