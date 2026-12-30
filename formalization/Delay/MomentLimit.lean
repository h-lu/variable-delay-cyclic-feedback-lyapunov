module

public import Delay.RowsAt

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation Asymptotic

variable {f : ℕ → Arguments c} {η : Arguments c} {t : ℕ → ℝ} {s : ℝ}
  {φ : ℕ → History c} {ψ : History c} {n : ℕ}

theorem Asymptotic.unit_integral {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ}
    (hu : ∀ i, Continuous (u i)) (hv : Continuous v) (h : Vary u v) :
    Tendsto (fun i => ∫ z in (0:ℝ)..1, u i z) along (𝓝 (∫ z in (0:ℝ)..1, v z)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hp : ∀ᶠ i in along, ∀ z ∈ Icc (0:ℝ) 1, ‖u i z-v z‖ ≤ ε/2 := by
    apply compact_all isCompact_Icc
    intro z _ y hy _
    have hh := ((h hy).sub (hv.continuousAt.tendsto.comp hy)).norm
    rw [sub_self,norm_zero] at hh
    exact (hh.eventually_lt_const (half_pos he)).mono fun _ hh' => hh'.le
  filter_upwards [hp] with i hi
  rw [dist_eq_norm,← intervalIntegral.integral_sub ((hu i).intervalIntegrable _ _)
    (hv.intervalIntegrable _ _)]
  apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ε/2) (fun z hz => hi z (Ioc_subset_Icc_self (by
      rwa [uIoc_of_le zero_le_one] at hz))))
  simpa using half_lt_self he

namespace Moment

theorem term_cont (f : Rows c) (i : Row c) (k : ℕ) :
    Continuous (fun z => pos i z ^ k * f i z) :=
  ((continuous_const.add continuous_id).pow k).mul (f i).continuous

theorem power_limit (hc : ClockConvergence f η) (ht : Tendsto t along (𝓝 s))
    (hf : Tendsto φ along (𝓝 ψ)) (k : ℕ) :
    Tendsto (fun j => power (rows (f j) (t j) (φ j)) k) along (𝓝 (power (rows η s ψ) k)) := by
  unfold power
  refine tendsto_finsetSum _ fun i _ =>
    unit_integral (fun _ => term_cont _ _ _) (term_cont _ _ _) ?_
  intro z u hu
  have hd := ht.sub (hc i ht)
  have hw : Tendsto (fun j => window (f j) (t j) i (u j)) along (𝓝 (window η s i z)) :=
    continuous_projIcc.continuousAt.tendsto.comp ((hu.const_sub 1).neg.mul hd)
  exact ((hu.const_add (i.val:ℝ)).pow k).mul (tendsto_pi_nhds.mp (hf.eval hw) i)

theorem moments_limit (hc : Clocks η) (ht : Tendsto t along (𝓝 s))
    (hf : Tendsto φ along (𝓝 ψ)) (n : ℕ) :
    Tendsto (fun j => moments η n (t j) (φ j)) along (𝓝 (moments η n s ψ)) :=
  tendsto_pi_nhds.mpr fun k => power_limit (clock_constant hc) ht hf k.val

def map (η : Arguments c) (n : ℕ) (s : ℝ) : History c →ₗ[ℝ] (Fin (rankAt η n) → ℝ) where
  toFun := moments η n s
  map_add' φ ψ := by
    funext k
    change power (rows _ _ (φ+ψ)) k.val = power (rows η s φ) k.val + power (rows η s ψ) k.val
    unfold power
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← intervalIntegral.integral_add
      ((term_cont (rows η s φ) i k.val).intervalIntegrable _ _)
      ((term_cont (rows η s ψ) i k.val).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    exact fun z _ => mul_add _ _ _
  map_smul' a φ := by
    funext k
    change power (rows η s (a • φ)) k.val = a * power (rows η s φ) k.val
    unfold power
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    exact fun z _ => mul_left_comm _ _ _

theorem power_shift (η : Arguments c) (t h : ℝ) (φ : History c) (k : ℕ) :
    power (rows (η.shift h) t φ) k = power (rows η (t+h) φ) k := by
  simp [power,rows,window,lag_shift]

theorem power_smul (η : Arguments c) (t : ℝ) (φ : History c) (k : ℕ) (a : ℝ) :
    power (rows η t (a • φ)) k = a*power (rows η t φ) k := by
  unfold power
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  exact fun z _ => mul_left_comm _ _ _

end Moment


end CyclicDelay
