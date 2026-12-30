module

public import Delay.AxesTest

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Asymptotic

def HasStorage (c : Cycle) (p : Parameters) (h : ℝ) :=
  ∀ η : Arguments c, Regular p η → ¬IdentityClocks η → ∀ t, ∃ i, h ≤ lag η i t

theorem storage (c : Cycle) (p : Parameters) :
    ∃ h > (0:ℝ), HasStorage c p h := by
  by_contra! hn
  have bad (n : ℕ) : ∃ (η : Arguments c) (t : ℝ), Regular p η ∧ ¬IdentityClocks η ∧
      ∀ i, lag η i t < small n := by
    have hh := hn _ (small_pos n)
    unfold HasStorage at hh
    push Not at hh
    obtain ⟨η,hr,he,t,ht⟩ := hh
    exact ⟨η,t,hr,he,ht⟩
  choose η t hr he ht using bad
  let f (n : ℕ) := (η n).shift (t n)
  obtain ⟨g,_,hg,_⟩ := clock_limit (f := f) (fun n => (hr n).shift (t n))
  have hh : ∀ i, g.read i 0 = 0 := by
    intro i
    have hl : Tendsto (fun n => lag (f n) i 0) along (𝓝 0) :=
      tends_small (fun n => (lag_range _ _ _).1) fun n => by
        unfold f; rw [lag_shift,zero_add]; exact (ht n i).le
    have hev := tendsto_nhds_unique ((hg i).at_point 0 |>.const_sub 0) hl
    linarith
  have hp : ∀ t, p.a ≤ t - circuit g t := by
    apply hg.gap (p := p)
    refine Eventually.of_forall fun n v => ?_
    unfold f
    rw [circuit_shift]
    linarith [(hr n).kind.resolve_left (he n) (v+t n)]
  have hv := hp 0
  rw [circuit_fixed hh,sub_self] at hv
  exact p.ha.not_ge hv

namespace Tent

variable {h r t s u v : ℝ} {k j N : ℕ}

def radius (h : ℝ) (N : ℕ) := h/(2*N)
def center (h r : ℝ) (k : ℕ) := -h+(2*k+1)*r
def shape (r s u : ℝ) := max (1-|u-s|/r) 0

theorem rad_pos (hh : 0 < h) (hn : 0 < N) : 0 < radius h N := by
  unfold radius; positivity

theorem full (h : ℝ) (hn : 0 < N) : 2*(N:ℝ)*radius h N = h :=
  mul_div_cancel₀ _ (by positivity)

theorem center_interval (hh : 0 < h) (hk : k < N) :
    center h (radius h N) k ∈ Icc (-h) 0 := by
  have hn := (Nat.zero_le k).trans_lt hk
  have hp := rad_pos hh hn
  have he : (k:ℝ)+1 ≤ N := by exact_mod_cast hk
  have ht := mul_le_mul_of_nonneg_right he hp.le
  unfold center
  exact ⟨le_add_of_nonneg_right (by positivity),by nlinarith [full h hn]⟩

theorem bounds (hr : 0 < r) (s u : ℝ) : shape r s u ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _,max_le (sub_le_self _ (by positivity)) zero_le_one⟩

theorem inside (hr : 0 < r) (hh : shape r s u ≠ 0) : |u-s| < r := by
  have hp := lt_of_le_of_ne (bounds hr s u).1 hh.symm
  exact (div_lt_one hr).mp (sub_pos.mp ((lt_max_iff.mp hp).resolve_right (lt_irrefl _)))

theorem ordered (hr : 0 < r) (hk : shape r (center h r k) u ≠ 0)
    (hj : shape r (center h r j) v ≠ 0) (hu : u ≤ v) : k ≤ j := by
  by_contra! hkj
  have h₁ := (abs_lt.mp (inside hr hk)).1
  have h₂ := (abs_lt.mp (inside hr hj)).2
  have he : (j:ℝ)+1 ≤ k := by exact_mod_cast hkj
  unfold center at h₁ h₂
  linarith [mul_le_mul_of_nonneg_right he hr.le]

theorem lip (hr : 0 < r) (s u v : ℝ) :
    |shape r s u-shape r s v| ≤ r⁻¹*|u-v| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos hr,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((abs_abs_sub_abs_le _ _).trans_eq
    (by rw [sub_sub_sub_cancel_right,abs_sub_comm])) hr.le

end Tent


end CyclicDelay
