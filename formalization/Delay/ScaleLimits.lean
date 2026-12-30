module

public import Delay.RootScaling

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

theorem inv_scale (hy : Tendsto Y along atTop) :
    Tendsto (fun n => (Y n)⁻¹) along (𝓝 0) := tendsto_inv_atTop_zero.comp hy

theorem div_scale (hy : Tendsto Y along atTop) (hu : Tendsto U along (𝓝 u)) :
    Tendsto (fun n => U n/(Y n:ℂ)) along (𝓝 0) := by
  simpa only [div_eq_mul_inv,Complex.ofReal_inv,Complex.ofReal_zero,mul_zero] using
    hu.mul (inv_scale hy).ofReal

theorem depth_far (hy : Tendsto Y along atTop) (l : ℕ) (B : ℝ) :
    Tendsto (fun n => depth l B (Y n)) along atBot :=
  tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp
    ((Real.tendsto_log_atTop.comp hy).const_mul_atTop (show 0 < (l:ℝ)+2 by positivity)))

theorem depth_limit (hy : Tendsto Y along atTop) (l : ℕ) (B : ℝ) :
    Tendsto (fun n => depth l B (Y n)/Y n) along (𝓝 0) := by
  have ht : Tendsto (fun n => Real.log (Y n)/Y n) along (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hy
  simpa only [depth,sub_div,mul_div_assoc,mul_zero,sub_zero] using
    (hy.const_div_atTop (Real.log B)).sub (ht.const_mul ((l:ℝ)+2))

theorem placed_far (hy : Tendsto Y along atTop) (hu : Tendsto U along (𝓝 u))
    (l : ℕ) (B : ℝ) (T : ℕ → ℝ) :
    Tendsto (fun n => (placed l B (Y n) (T n) (U n)).re) along atBot := by
  simp only [placed,base_re]
  exact (depth_far hy _ _).atBot_add (to_real hu)

theorem placed_lim (hy : Tendsto Y along atTop) (hu : Tendsto U along (𝓝 u))
    {T : ℕ → ℝ} (ht : Tendsto (fun n => T n/Y n) along (𝓝 t)) (l : ℕ) (B : ℝ) :
    Tendsto (fun n => placed l B (Y n) (T n) (U n)/Y n) along (𝓝 ((t:ℂ)*I)) := by
  have hh := ((depth_limit hy l B).ofReal.add (ht.ofReal.mul_const I)).add (div_scale hy hu)
  simp only [Complex.ofReal_zero,zero_add,add_zero,Complex.ofReal_div] at hh
  exact hh.congr' (Eventually.of_forall fun n => by unfold placed baseRoot;ring)

theorem gain_decay (hy : Tendsto Y along atTop) (hk : Tendsto H along (𝓝 κ))
    {m : ℕ} (hd : (m:ℝ) < ((l:ℝ)+2)*d) (B : ℝ) :
    Tendsto (fun n => H n*Y n^m*Real.exp (depth l B (Y n)*d)) along (𝓝 0) := by
  have ht := tendsto_neg_atTop_atBot.comp
    ((Real.tendsto_log_atTop.comp hy).const_mul_atTop (sub_pos.mpr hd))
  have ht' : Tendsto (fun n => Real.log B*d - (((l:ℝ)+2)*d-m)*Real.log (Y n))
      along atBot := tendsto_const_nhds.add_atBot ht
  have hh := hk.mul (Real.tendsto_exp_atBot.comp ht')
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [hy.eventually (eventually_gt_atTop 0)] with n hn
  dsimp
  rw [show Real.log B*d - (((l:ℝ)+2)*d-m)*Real.log (Y n) =
      m*Real.log (Y n) + depth l B (Y n)*d by unfold depth;ring,
    Real.exp_add,Real.exp_nat_mul,Real.exp_log hn,mul_assoc]

theorem adjacent_decay (hy : Tendsto Y along atTop) (hk : Tendsto H along (𝓝 κ))
    (hd : 1 < ((l:ℝ)+2)*d) (B : ℝ) :
    Tendsto (fun n => scaledGain l d B (Y n) (H n/Y n)) along (𝓝 0) := by
  apply (gain_decay hy hk (m := 1) (by simpa using hd : (1:ℕ) < ((l:ℝ)+2)*d) B).congr'
  filter_upwards [hy.eventually (eventually_gt_atTop 0)] with n hn
  dsimp [scaledGain]
  field_simp

theorem separated_decay (hy : Tendsto Y along atTop) (hk : Tendsto H along (𝓝 κ))
    (hd : 2 < ((l:ℝ)+2)*d) (B : ℝ) :
    Tendsto (fun n => scaledGain l d B (Y n) (H n)) along (𝓝 0) :=
  gain_decay hy hk (m := 2) (by simpa using hd) B

theorem abundant_along {G : ℕ → ℝ} {Z W : ℕ → ℂ}
    (hg : Tendsto G along (𝓝 0)) (hp : ∀ᶠ n in along, 0 < G n)
    (hz : Tendsto (fun n => (Z n).re) along atBot)
    (hh : ∀ᶠ n in along, GoodPair l d C (G n) (Z n) (W n)) :
    Abundant l d C := by
  intro ε he R
  obtain ⟨n,ha,hb,hc,he⟩ :=
    (hp.and ((hg.eventually (gt_mem_nhds he)).and
      ((hz.eventually (eventually_lt_atBot R)).and hh))).exists
  exact ⟨G n,Z n,W n,⟨ha,hb⟩,hc,he⟩

end Auto

end CyclicDelay
