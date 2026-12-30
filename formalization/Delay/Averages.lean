module

public import Delay.FailureSequence

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Auto
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {s t h : ℝ} {x y u v : E} {z : ℂ}

/-- A continuous semigroup, constantly extended to negative times. -/
structure Flow (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  V : ℝ → E →L[ℂ] E
  at_zero : ∀ x, V 0 x = x
  add : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ x, V t (V s x) = V (s+t) x
  cont : ∀ x, Continuous fun t => V t x

namespace Flow
variable (f : Flow E)

def Speed (x y : E) := ∀ t, 0 < t → HasDerivAt (fun r => f.V r x) (f.V t y) t

def domain : Submodule ℂ E where
  carrier := {x | ∃ y, f.Speed x y}
  zero_mem' := ⟨0,fun t _ => by simp only [map_zero]; exact hasDerivAt_const _ _⟩
  add_mem' := by
    rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,fun t ht => by simpa only [map_add,Pi.add_def] using (hu t ht).add (hv t ht)⟩
  smul_mem' := by
    rintro a x ⟨u,hu⟩
    exact ⟨a • u,fun t ht => by
      simpa only [map_smul,Pi.smul_def] using (hu t ht).const_smul a⟩

def area (x : E) (t : ℝ) : E := ∫ r in (0:ℝ)..t, f.V r x

theorem area_derivative (x : E) (t : ℝ) :
    HasDerivAt (f.area x) (f.V t x) t := by
  have := FiniteDimensional.completeSpace ℂ E
  exact intervalIntegral.integral_hasDerivAt_right ((f.cont x).intervalIntegrable _ _)
    (f.cont x).stronglyMeasurable.stronglyMeasurableAtFilter (f.cont x).continuousAt

theorem shift_area (x : E) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    f.V t (f.area x h) = f.area x (h+t) - f.area x t := by
  have := FiniteDimensional.completeSpace ℂ E
  have hi := (f.cont x).intervalIntegrable (μ := volume)
  unfold area
  rw [← (f.V t).intervalIntegral_comp_comm (hi 0 h)]
  have ha : (∫ r in (0:ℝ)..h, f.V t (f.V r x)) = ∫ r in (0:ℝ)..h, f.V (r+t) x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hh]
    exact fun r hr => f.add r t hr.1 ht x
  rw [ha,intervalIntegral.integral_comp_add_right (fun r => f.V r x),zero_add,eq_sub_iff_add_eq,
    add_comm (∫ _ in _.._, _),intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

theorem area_domain (x : E) (hh : 0 ≤ h) : f.area x h ∈ f.domain := by
  refine ⟨f.V h x - x,fun t ht => ?_⟩
  rw [map_sub,f.add _ _ hh ht.le]
  have hs := (f.area_derivative x (h+t)).scomp t ((hasDerivAt_id' t).const_add h)
  rw [one_smul] at hs
  apply (hs.sub (f.area_derivative x t)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with r hr using f.shift_area x hh (le_of_lt hr)

theorem total (x : E) : ∃ y, f.Speed x y := by
  have ht := (f.area_derivative x 0).tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)
  rw [f.at_zero] at ht
  change x ∈ f.domain
  apply f.domain.isClosed_of_finiteDimensional.mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [slope_def_module]
  exact f.domain.smul_of_tower_mem _ (f.domain.sub_mem (f.area_domain _ (le_of_lt hr))
    (f.area_domain _ le_rfl))

end Flow
end Auto

end CyclicDelay
