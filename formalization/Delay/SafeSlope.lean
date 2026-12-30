module

public import Delay.ChainDerivative

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Auto
open Asymptotic

variable {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {v : ℕ → ℂ} {d : ℝ}

theorem slope_limit (h : Vary F g) (hg : Differentiable ℂ g)
    (hf : ∀ n, Differentiable ℂ (F n)) (hv : Tendsto v along (𝓝 0)) :
    Tendsto (fun n => dslope (F n) 0 (v n)) along (𝓝 (deriv g 0)) := by
  have he : Tendsto (fun n => dslope g 0 (v n)) along (𝓝 (deriv g 0)) := by
    rw [← dslope_same]
    exact ((hg.analyticAt 0).dslope 0).continuousAt.tendsto.comp hv
  refine he.congr_dist (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  have hh : ∀ᶠ n in along, ∀ z ∈ Metric.sphere (0:ℂ) 1,
      ‖dslope g 0 z - dslope (F n) 0 z‖ ≤ ε/2 := by
    apply compact_all (isCompact_sphere _ _)
    intro z hz w hw hw'
    have hn : z ≠ 0 := by intro h';simp [h'] at hz
    have h₁ := (((hg.analyticAt z).dslope 0).continuousAt.tendsto.comp hw)
    have h₂ : Tendsto (fun n => dslope (F n) 0 (w n)) along (𝓝 (dslope g 0 z)) := by
      rw [dslope_of_ne g hn,slope_def_field,sub_zero]
      apply (((h hw).sub (h.at_point 0)).div hw hn).congr'
      filter_upwards [hw.eventually_ne hn] with n hn'
      rw [dslope_of_ne _ hn',slope_def_field,sub_zero];rfl
    have ht := (h₁.sub h₂).norm
    rw [sub_self,norm_zero] at ht
    exact (ht.eventually_lt_const (half_pos hε)).mono fun _ hx => le_of_lt hx
  filter_upwards [hh,hv.eventually (Metric.ball_mem_nhds _ one_pos)] with n hn hvn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_eq_norm]
  let G := dslope g 0 - dslope (F n) 0
  have hd : Differentiable ℂ G := fun z => ((hg.analyticAt z).dslope 0).differentiableAt.sub
    (((hf n).analyticAt z).dslope 0).differentiableAt
  apply lt_of_le_of_lt _ (half_lt_self hε)
  exact Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball 0 1)
    Metric.isBounded_ball hd.diffContOnCl (by rw [frontier_ball _ one_ne_zero];exact hn)
    (subset_closure hvn)

def localLimit (d : ℝ) (w : ℂ) := 1-Complex.exp (-w*d)

theorem derivative_limit (d : ℝ) : deriv (localLimit d) 0 = (d:ℂ) := by
  have he := (((hasDerivAt_id' (0:ℂ)).neg.mul_const (d:ℂ)).cexp).const_sub (1:ℂ)
  apply HasDerivAt.deriv
  apply he.congr_deriv
  simp

theorem separate_zero (h : Vary F (localLimit d)) (hd : 0 < d)
    (hf : ∀ n, Differentiable ℂ (F n)) (hv : Tendsto v along (𝓝 0))
    (h₀ : ∀ᶠ n in along, F n 0 = 0) (h₁ : ∀ᶠ n in along, F n (v n) = 0) :
    ∀ᶠ n in along, v n = 0 ∧ deriv (F n) 0 ≠ 0 := by
  have he := slope_limit h (by unfold localLimit;fun_prop) hf hv
  rw [derivative_limit] at he
  filter_upwards [h₀,h₁,he.eventually_ne (Complex.ofReal_ne_zero.mpr hd.ne')] with n h₀ h₁ hn
  by_cases hz : v n = 0
  · rw [hz,dslope_same] at hn;exact ⟨hz,hn⟩
  rw [dslope_of_ne _ hz,slope_def_field,h₀,h₁,sub_zero,zero_div] at hn
  exact (hn rfl).elim

end Auto

end CyclicDelay
