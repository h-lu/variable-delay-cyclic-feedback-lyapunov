module

public import Delay.ResidualFeedback

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Splice

variable {a b B D K s t T p u ε : ℝ} {x y z : Curve c} {F : Law c}


def ramp (c : Cycle) (b t : ℝ) := min (max ((t-b)/c.r) 0) 1

theorem ramp_lip (c : Cycle) (b : ℝ) :
    LipschitzWith ⟨c.r⁻¹,inv_nonneg.mpr c.hr.le⟩ (ramp c b) := by
  have hl : LipschitzWith ⟨c.r⁻¹,inv_nonneg.mpr c.hr.le⟩ (fun t => (t-b)/c.r) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq,Real.dist_eq,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos c.hr,
      div_eq_inv_mul]
    exact le_rfl
  exact (hl.max_const _).min_const _

theorem ramp_bound (c : Cycle) (b t : ℝ) : |ramp c b t| ≤ 1 := by
  have h : 0 ≤ ramp c b t := le_min (le_max_right _ _) zero_le_one
  rw [abs_of_nonneg h]
  exact min_le_right _ _

def blend (x z : Curve c) (b : ℝ) : Curve c :=
  ⟨fun t => x t + ramp c b t • (z t - x t),
    x.continuous.add ((ramp_lip c b).continuous.smul (z.continuous.sub x.continuous))⟩

theorem before (x z : Curve c) (ht : t ≤ b) : blend x z b t = x t := by
  have h : ramp c b t = 0 := by
    rw [ramp,max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) c.hr.le),
      min_eq_left zero_le_one]
  simp [blend,h]

theorem after (x z : Curve c) (ht : b+c.r ≤ t) : blend x z b t = z t := by
  have h : ramp c b t = 1 :=
    min_eq_right (le_max_of_le_left ((one_le_div c.hr).mpr (by linarith)))
  simp [blend,h]

theorem before_seg (x z : Curve c) (ht : t ≤ b) : segment (blend x z b) t = segment x t := by
  ext1 θ
  exact before x z ((add_le_of_nonpos_right θ.property.2).trans ht)

theorem after_seg (x z : Curve c) (ht : b+2*c.r ≤ t) :
    segment (blend x z b) t = segment z t := by
  ext1 θ
  exact after x z (show b+c.r ≤ t+θ.val by linarith [θ.property.1])

theorem blend_close (x z : Curve c) (b t : ℝ) :
    ‖segment (blend x z b) t-segment x t‖ ≤ ‖segment z t-segment x t‖ := by
  rw [← segment_sub,← segment_sub]
  apply segment_le_of_bound (norm_nonneg _)
  intro u hu
  let θ : Window c := ⟨u-t,by constructor <;> linarith [hu.1,hu.2]⟩
  have he : segment (z-x) t θ = (z-x) u := by
    change (z-x) (t+(u-t)) = _
    rw [add_sub_cancel]
  change ‖(x u + ramp c b u • (z u - x u))-x u‖ ≤ _
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) (ramp_bound _ _ _)).trans ?_
  have h := (segment (z-x) t).norm_coe_le_norm θ
  rw [he] at h
  exact h

theorem blend_ac (hx : Solves F x a u) (hz : Solves F z a u) (b : ℝ) (i : Row c) :
    AbsolutelyContinuousOnInterval (fun t => blend x z b t i) a u :=
  (hx.2 i).1.add ((ramp_lip c b).lipschitzOnWith.absolutelyContinuousOnInterval.mul
    ((hz.2 i).1.sub (hx.2 i).1))

end Splice

end CyclicDelay
