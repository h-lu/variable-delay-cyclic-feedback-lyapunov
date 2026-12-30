module

public import Delay.CloseTwist

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open Asymptotic
open scoped ComplexConjugate
variable {l : ℕ} {K d C B τ p ε : ℝ} {z w : ℂ}

open scoped Real
open Complex (I)
variable {δ x y : ℝ}

variable {u v : ℂ} {κ g t R : ℝ} {Y H : ℕ → ℝ} {U V : ℕ → ℂ}

variable {θ φ : ℂ} {Z W : ℕ → ℂ} {G : ℕ → ℝ}

theorem complex_pairs (h : RateLimit l d G Y Z t u) (k : RateLimit l d G Y W R v)
    (he : ∀ᶠ n in along, sparseDet l d C (G n) 0 (Z n) = 0 ∧
      sparseDet l d C (G n) 0 (W n) = 0)
    (hr : ∀ᶠ n in along, (Z n).re = (W n).re)
    (hi : ∀ᶠ n in along, (Z n).im < (W n).im)
    (ht : ∀ᶠ n in along, pairTwist l d (G n) (Z n) (W n) ≠ 0) :
    ∀ᶠ n in along, GoodPair l d C (G n) (Z n) (W n) := by
  filter_upwards [h.positive,h.good (he.mono fun _ hh => hh.1),
    k.good (he.mono fun _ hh => hh.2),hr,hi,ht] with n hn hl hh hr hi ht
  exact ⟨hl,hh,hr,hn.le,hi,fun h => (hn.ne' h).elim,fun _ => ht⟩

theorem unit_ratio (hy : Tendsto Y along atTop) :
    Tendsto (fun n => Y n/Y n) along (𝓝 1) :=
  tendsto_const_nhds.congr' ((hy.eventually (eventually_ne_atTop 0)).mono fun _ hn =>
    (div_self hn).symm)

theorem shifted_ratio (hy : Tendsto Y along atTop) (g : ℝ) :
    Tendsto (fun n => (Y n+g)/Y n) along (𝓝 1) := by
  simpa only [add_div,add_zero] using (unit_ratio hy).add (hy.const_div_atTop g)

namespace AdjacentSystem

theorem limits (hy : Tendsto Y along atTop)
    {T : ℕ → ℝ} (ht : Tendsto (fun n => T n/Y n) along (𝓝 1))
    (hθ : Tendsto (fun n => roll (d*T n)) along (𝓝 θ))
    (hk : Tendsto H along (𝓝 κ)) (hu : Tendsto U along (𝓝 0))
    (l : ℕ) (B : ℝ) :
    CloseRate l d (fun n => scaledGain l d B (Y n) (H n/Y n)) Y
      (fun n => placed l B (Y n) (T n) (U n)) (-(κ:ℂ)*θ) := by
  have hr := placed_lim hy hu ht l B
  rw [Complex.ofReal_one,one_mul] at hr
  exact ⟨hy,hr,adjacent_feedback hy hk hθ hu hr⟩

theorem offset_gap {P : ℕ → PairVars} {a : PairVars} (hy : Tendsto Y along atTop)
    (hp : Tendsto P along (𝓝 a)) (l : ℕ) (B g : ℝ) :
    Tendsto (fun n => placed l B (Y n) (Y n + g) (secondOffset (P n) (Y n)) -
      placed l B (Y n) (Y n) (P n).1) along (𝓝 ((g:ℂ)*I)) := by
  have hh := ((offset_lim hy hp).sub hp.fst_nhds).const_add ((g:ℂ)*I)
  rw [sub_self,add_zero] at hh
  exact hh.congr' (Eventually.of_forall fun n => by
    simp only [placed,baseRoot,Complex.ofReal_add];ring)

theorem close_pairs (h : CloseRate l d G Y Z (-(κ:ℂ)*θ))
    (k : CloseRate l d G Y W (-(κ:ℂ)*φ))
    (he : ∀ᶠ n in along, sparseDet l d C (G n) 0 (Z n) = 0 ∧
      sparseDet l d C (G n) 0 (W n) = 0)
    (hr : ∀ᶠ n in along, (Z n).re = (W n).re)
    (hw : Tendsto (fun n => W n-Z n) along (𝓝 (g*I)))
    (hg : 0 < g) (ha : 0 < (θ-φ).re)
    (h₂ : l = 0 → angled d (θ-φ)) (hk : κ = ((l:ℝ)+2)*g/(θ-φ).re) :
    ∀ᶠ n in along, GoodPair l d C (G n) (Z n) (W n) := by
  apply complex_pairs h.basic k.basic he hr
  · have hh := to_imag hw
    rw [show ((g:ℂ)*I).im = g by simp] at hh
    filter_upwards [hh.eventually (lt_mem_nhds hg)] with n hn
    rw [Complex.sub_im] at hn
    exact sub_pos.mp hn
  filter_upwards [(close_twist h k hw).eventually_ne (leading_ne hg ha h₂ hk)] with n hn
  exact right_ne_zero_of_mul hn

end AdjacentSystem

open AdjacentSystem in
theorem Rotating.abundant (h : Rotating l d δ) (hB : 0 < B) (hd : 1 < ((l:ℝ)+2)*d) :
    Abundant l d (δ*B) := by
  obtain ⟨x,y,he,hδ,hr,ha,h₂⟩ := h
  let g := y-x
  have hg : 0 < g := sub_pos.mpr he
  have hxy : x+g = y := add_sub_cancel _ _
  rw [← hxy] at hr ha h₂
  obtain ⟨Y,hy,hy₀,hθ⟩ := roll_shift d x
  have hφ := phase_lim d g hθ
  have hh (n) : roll (Y n+g) = roll (Y n) := by
    rw [roll_add,hy₀,← roll_add,hr]
  let κ := ((l:ℝ)+2)*g/(roll (d*x)-roll (d*(x+g))).re
  have hκ : 0 < κ := by unfold κ;positivity
  obtain ⟨P,hp,hf⟩ := solve l d B g hy hθ hφ ha (κ := κ) rfl
  have hK := hp.snd_nhds.snd_nhds
  have hu := hp.fst_nhds
  have hv := offset_lim hy hp
  have h₁ := limits hy (unit_ratio hy) hθ hK hu l B
  have h₃ := limits hy (shifted_ratio hy g) hφ hK hv l B
  apply abundant_along (adjacent_decay hy hK hd B) _ (placed_far hy hu l B Y)
    (close_pairs h₁ h₃ _ _ (offset_gap hy hp l B g) hg ha h₂ rfl)
  · filter_upwards [hK.eventually (lt_mem_nhds hκ),hy.eventually (eventually_gt_atTop 0)]
      with n hn hy
    unfold scaledGain
    positivity
  · filter_upwards [hf,hy.eventually (eventually_gt_atTop 0)] with n hn hy
    exact unpack hB hy (by rw [hy₀,hδ]) (hh n) (P n) hn
  filter_upwards with n
  simp [placed,base_re,secondOffset]

end Auto

end CyclicDelay
