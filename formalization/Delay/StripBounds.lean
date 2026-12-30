module

public import Delay.LogStrip

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
open scoped ComplexConjugate
open Module End
variable {q : Coeff c} {η : Arguments c} {b : Bounds} {J : Set (Link c)}
  {ε rate T : ℝ} {U : Operators c} {z w : ℂ}

variable {u v : Row c → ℂ} {i : Row c} {s t : ℝ}

open Asymptotic
variable {Q : ℕ → Coeff c} {Z W : ℕ → ℂ}

theorem uniform_scale (A B : Row c → ℂ) (s : ℂ) (h₀ : B (first c) = 0) :
    finish (fun i => A i / s) (fun i => B i / s^2) = finish A B / s^c.m := by
  rw [scaled_finish (D := fun _ => s⁻¹) (A := A) (B := B)
    (fun i => by rw [div_eq_mul_inv,mul_comm]) (fun i => by
      rw [div_eq_mul_inv,← inv_pow,sq,mul_comm (B i)]) h₀]
  simp [Row,div_eq_mul_inv,mul_comm]

theorem constant_finish (c : Cycle) (a : ℂ) :
    finish (fun _ : Row c => a) 0 = a^c.m := by
  simp [finish_prod,Row]

theorem locB_first (q : Coeff c) (η : Arguments c) (z : ℂ) :
    locB q η z (first c) = 0 := by simp [locB,gain_zero]

theorem escape_diag {A : ℕ → ℂ} {a : ℂ} (h : Tendsto (fun n => ‖Z n‖) along atTop)
    (hA : Tendsto A along (𝓝 a)) :
    Tendsto (fun n => (Z n-A n)/Z n) along (𝓝 1) := by
  have he := (ratio_zero h hA).const_sub 1
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn
  rw [sub_div,div_self (norm_pos_iff.mp hn)]

theorem power_escape (h : Tendsto (fun n => ‖Z n‖) along atTop) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n => ‖Z n ^ k‖) along atTop := by
  simp only [norm_pow]
  apply tendsto_atTop_mono' along _ h
  filter_upwards [h.eventually (eventually_ge_atTop 1)] with n hn
  exact le_self_pow₀ hn hk.ne'

theorem Narrow.anchor_limit (h : Narrow η J) (hp : 0 < totalDelay η)
    (hv : VanishingGains b J Q) (hz : Deep η Q Z) :
    ∃ a : ℂ, Tendsto (fun n => anchor η (Z n)) along (𝓝 a) := by
  rcases escape_or_limit (fun n => anchor η (Z n)) with he|he
  · obtain ⟨A,_,hg⟩ := hv.full
    have ha (i) : Tendsto (fun n => locA (Q n) η (Z n) i / anchor η (Z n)) along (𝓝 1) :=
      escape_diag he (hz.shift_vanish hp hv i)
    have hb (i) : Tendsto (fun n => locB (Q n) η (Z n) i / anchor η (Z n)^2) along
        (𝓝 ((0 : Row c → ℂ) i)) :=
      ratio_zero (power_escape he (by decide : 0 < 2)) (h.locB_zero hp hv hz i)
    have hx := finish_limit ha hb
    rw [constant_finish,one_pow] at hx
    have hy := ratio_zero (power_escape he (mpos c)) hg.ofReal
    apply (one_ne_zero (α := ℂ) (tendsto_nhds_unique_of_eventuallyEq hx hy ?_)).elim
    filter_upwards [hz.strip_eq hv] with n hn
    rw [uniform_scale _ _ _ (locB_first _ _ _),hn]
  exact he

theorem Narrow.anchor_power (h : Narrow η J) (hp : 0 < totalDelay η)
    (hv : VanishingGains b J Q) (hz : Deep η Q Z)
    (he : Tendsto (fun n => anchor η (Z n)) along (𝓝 z))
    {a : ℝ} (ha : Tendsto (fun n => fullGain (Q n)) along (𝓝 a)) : z^c.m = (a:ℂ) := by
  have hg (i) : Tendsto (fun n => locA (Q n) η (Z n) i) along (𝓝 z) := by
    simpa only [locA,sub_zero] using he.sub (hz.shift_vanish hp hv i)
  have hb (i) : Tendsto (fun n => locB (Q n) η (Z n) i) along (𝓝 ((0:Row c → ℂ) i)) :=
    h.locB_zero hp hv hz i
  have hx := finish_limit hg hb
  rw [constant_finish] at hx
  exact tendsto_nhds_unique_of_eventuallyEq hx ha.ofReal (hz.strip_eq hv)

end Auto

end CyclicDelay
