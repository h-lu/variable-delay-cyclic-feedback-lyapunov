module

public import Delay.ResidualDual

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Splice

variable {a b B D K s t T p u ε : ℝ} {x y z : Curve c} {F : Law c}


def correction (ε : ℝ) (l : Dual c) (φ : History c) (e : ℝ) : Dual c :=
  (if |e/l φ| ≤ ε then e/l φ else (0:ℝ)) • l

theorem correction_small (he : 0 < ε) {l : Dual c} (hl : ‖l‖ ≤ 1)
    (φ : History c) (e : ℝ) : ‖correction ε l φ e‖ ≤ ε := by
  let A := if |e/l φ| ≤ ε then e/l φ else (0:ℝ)
  have ha : ‖A‖ ≤ ε := by
    rw [Real.norm_eq_abs]; unfold A; split
    · assumption
    rw [abs_zero]; exact he.le
  apply ContinuousLinearMap.opNorm_le_bound _ he.le
  intro w
  change ‖A*l w‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul ha ((l.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hl))
    (norm_nonneg _) he.le

theorem correction_recovers {l : Dual c} {φ : History c} {e : ℝ}
    (he : 0 < ε) (hd : 0 < D)
    (hh : e = 0 ∨ D < l φ ∧ |e| ≤ ε*D) : correction ε l φ e φ = e := by
  rw [correction,smul_apply,smul_eq_mul]
  rcases hh with h|⟨hl,hb⟩
  · simp [h]
  have hp := hd.trans hl
  rw [ite_eq_left,div_mul_cancel₀ _ hp.ne']
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact hb.trans (mul_le_mul_of_nonneg_left hl.le he.le)

def residual (F : Law c) (x : Curve c) (i : Row c) (u : ℝ) :=
  deriv (fun t => x t i) u - F u (segment x u) i

structure Approximate (F : Law c) (x : Curve c) (a b ε : ℝ) : Prop where
  ac : ∀ i, AbsolutelyContinuousOnInterval (fun u => x u i) a b
  small : ∃ L R D : ℝ, 0 < D ∧ (∀ t ∈ Icc L R, D < ‖segment x t‖) ∧
    ∀ i, ∀ᵐ t, t ∈ Ioo a b → residual F x i t = 0 ∨
      t ∈ Icc L R ∧ |residual F x i t| ≤ ε * D

abbrev altered (F : Law c) (ℓ : Feedback c) : Law c := fun u φ i => F u φ i + ℓ i u φ

theorem realize (h : LawBounds F K) (he : 0 < ε) (hp : 0 < p)
    (hx : Approximate F x a (a+p) ε) :
    ∃ ℓ : Feedback c, (∀ i, Function.Periodic (ℓ i) p) ∧ LinearError ℓ (fun _ => ε) ∧
      Solves (altered F ℓ) x a (a+p) := by
  obtain ⟨L,R,D,hd,hl,hr⟩ := hx.small
  obtain ⟨g,hg,hb,hh⟩ := duals hl hd
  have hm (i : Row c) : AEMeasurable (residual F x i) volume :=
    (measurable_deriv _).aemeasurable.sub (h.measurable _ _)
  let e (i : Row c) := (hm i).mk (residual F x i)
  let l (i : Row c) (u : ℝ) := correction ε (g u) (segment x u) (e i u)
  let ℓ : Feedback c := fun i t => l i (toIcoMod hp a t)
  have ha : a ≤ a+p := le_add_of_nonneg_right hp.le
  refine ⟨ℓ,fun i t => congrArg (l i) (toIcoMod_periodic hp a t),fun i => ⟨fun φ => ?_,?_⟩,
    ha, fun i => ⟨hx.ac i,?_⟩⟩
  · have h₁ : Measurable (fun t => e i t / g t (segment x t)) :=
      (hm i).measurable_mk.div (hg _ (continuous_segment x))
    have h₂ : Measurable (fun t => l i t φ) :=
      (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp h₁) measurable_const) h₁ measurable_const).mul
        (hg (fun _ => φ) continuous_const)
    exact (h₂.comp (mod_meas hp a)).aemeasurable
  · exact ae_of_all _ fun t => correction_small he (hb _) _ _
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(hm i).ae_eq_mk,hr i,(hx.ac i).ae_differentiableAt,volume.ae_ne a,
    volume.ae_ne (a+p)] with t ht hu hv h₁ h₂
  intro hst
  have hst' : t ∈ Ioo a (a+p) := ⟨hst.1.lt_of_ne h₁.symm,hst.2.lt_of_ne h₂⟩
  have hh' : ℓ i t (segment x t) = residual F x i t := by
    change l i (toIcoMod hp a t) _ = _
    rw [(toIcoMod_eq_self hp).mpr (Ioo_subset_Ico_self hst')]
    change correction ε (g t) _ (e i t) _ = _
    rw [show e i t = residual F x i t from ht.symm]
    exact correction_recovers he hd ((hu hst').imp_right fun ⟨h',h''⟩ => ⟨hh t h',h''⟩)
  rw [altered,hh',residual,add_sub_cancel]
  exact (hv (by rw [uIcc_of_le ha]; exact hst)).hasDerivAt

end Splice

end CyclicDelay
