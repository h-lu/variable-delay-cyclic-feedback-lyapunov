module

public import Delay.Fast

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation

namespace Moment

abbrev Rows (c : Cycle) := Row c → C(ℝ,ℝ)
def pos (i : Row c) (z : ℝ) := i.val+z
def Mark (f : Rows c) (i : Row c) (z : ℝ) := z ∈ Ioo (0:ℝ) 1 ∧ f i z ≠ 0
def Live (f : Rows c) := ∃ i z, Mark f i z
def power (f : Rows c) (k : ℕ) := ∑ i : Row c, ∫ z in (0:ℝ)..1, pos i z ^ k * f i z

variable {i j : Row c} {z u b : ℝ} {n : ℕ} {f : Rows c} {a : ℤ}

structure Labels (f : Rows c) (n : ℕ) (a : ℤ) (ℓ : Row c → ℝ → ℤ) : Prop where
  sign : ∀ i z, Mark f i z → 0 < shade (ℓ i z) * f i z
  order : ∀ i z, Mark f i z → ∀ j u, Mark f j u → pos i z ≤ pos j u → ℓ i z ≤ ℓ j u
  range : ∀ i z, Mark f i z → ℓ i z ∈ Icc a (a+n)

def width (f : Rows c) (n : ℕ) := ∃ a ℓ, Labels f n a ℓ

theorem pos_lt (hi : i < j) (hz : z ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    pos i z < pos j u := by
  have he : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hi)
  unfold pos; linarith [hz.2,hu.1]

theorem pos_le (hz : z ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) (he : pos i z ≤ pos j u) :
    i < j ∨ i = j ∧ z ≤ u := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact Or.inl h
  · exact Or.inr ⟨rfl,le_of_add_le_add_left he⟩
  exact ((pos_lt h hu hz).not_ge he).elim

/-- Multiplication by one linear factor. -/
def factor (f : Rows c) (b : ℝ) : Rows c := fun i =>
  ⟨fun z => (pos i z-b)*f i z,
    (((continuous_const.add continuous_id).sub continuous_const).mul (f i).continuous)⟩

theorem Mark.old (h : Mark (factor f b) i z) : Mark f i z :=
  ⟨h.1,right_ne_zero_of_mul h.2⟩

theorem Mark.ne (h : Mark (factor f b) i z) : pos i z ≠ b :=
  sub_ne_zero.mp (left_ne_zero_of_mul h.2)

theorem Live.factor_live (h : Live f) (b : ℝ) : Live (factor f b) := by
  obtain ⟨i,z,hz,he⟩ := h
  have hh : ∀ᶠ v in 𝓝 z, v ∈ Ioo (0:ℝ) 1 ∧ f i v ≠ 0 :=
    (isOpen_Ioo.eventually_mem hz).and ((f i).continuous.continuousAt.eventually_ne he)
  obtain ⟨l,r,hl,hv⟩ := hh.exists_Ioo_subset
  obtain ⟨u,hu,hu'⟩ := exists_between hl.2
  obtain ⟨v,hv',hv''⟩ := exists_between hu'
  have hf : pos i u < pos i v := add_lt_add_right hv' _
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ Ioo l r, pos i y ≠ b := by
    by_cases h : pos i u = b
    · exact ⟨v,⟨hl.1.trans (hu.trans hv'),hv''⟩,(h ▸ hf : b < pos i v).ne'⟩
    exact ⟨u,⟨hl.1.trans hu,hu'⟩,h⟩
  exact ⟨i,y,(hv hy).1,mul_ne_zero (sub_ne_zero.mpr hy') (hv hy).2⟩

theorem power_factor (f : Rows c) (b : ℝ) (k : ℕ) :
    power (factor f b) k = power f (k+1) - b*power f k := by
  unfold power
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi (j : ℕ) : IntervalIntegrable (fun z => pos i z ^ j * f i z) volume 0 1 :=
    (((continuous_const.add continuous_id).pow j).mul (f i).continuous).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hi (k+1)) ((hi k).const_mul _)]
  apply intervalIntegral.integral_congr
  intro v _
  change pos i v^k*((pos i v-b)*f i v) = _
  ring

end Moment


end CyclicDelay
