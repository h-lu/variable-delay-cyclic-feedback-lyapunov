module

public import Delay.ResonantPairs
public import Delay.Obstruction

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


theorem pair_adjacent (hq : ConstantCase b J q) (hd : ∀ j, Static (lag η j))
    (hz : Kernel q η z u) (hw : Kernel q η w v) (hu : u (first c) = 1) (hv : v (first c) = 1)
    (he : z.re = w.re)
    (ha : Complex.exp (z*t) = (Real.exp (z.re*t):ℂ))
    (hb : Complex.exp (w*t) = (Real.exp (w.re*t):ℂ)) :
    Adjacent η t (segment (mode z u - mode w v) t) := by
  let i := first c
  have hx : wave z u t i = (Real.exp (w.re*t):ℂ) := by simp [wave,ha,i,hu,he]
  have hy : wave w v t i = (Real.exp (w.re*t):ℂ) := by simp [wave,hb,i,hv]
  have hr : (z * wave z u t i).re = (w * wave w v t i).re := by simp only [hx,hy,Complex.mul_re,Complex.ofReal_im,mul_zero,he]
  rw [hz.rates hq.1 hd,hw.rates hq.1 hd,reverse_at hq.1,
    show reverse q i = 0 from zero_reverse _,hx,hy] at hr
  simp only [Complex.ofReal_zero,zero_mul,add_zero,Complex.add_re,Complex.re_ofReal_mul,
    add_right_inj] at hr
  rw [(hq.1.1 i).2 t 0] at hr
  have hes := mul_left_cancel₀ (left_ne_zero_of_mul (forward_ne hq i))
    (mul_left_cancel₀ (hq.bpos i).ne' hr)
  refine ⟨i,Prod.ext ?_ ?_⟩
  · change segment _ _ _ _ = 0
    rw [segment_at]
    exact sub_eq_zero.mpr (congrArg Complex.re (hx.trans hy.symm))
  rw [segment_read]
  exact sub_eq_zero.mpr hes

theorem Resonance.witness (h : Resonance q η z w) (hq : ConstantCase b J q)
    (hd : ∀ j, Static (lag η j)) : DecayingWitness q η := by
  obtain ⟨u,hu,hz⟩ := normalized hq h.left
  obtain ⟨v,hv,hw⟩ := normalized hq h.right
  let x := mode z u - mode w v
  have hx : Entire (Solves (rhs q η)) x := by
    intro s t hst
    simpa only [neg_one_smul,sub_eq_add_neg,x] using
      (hz.flow hq.1 hd s t hst).add ((hw.flow hq.1 hd s t hst).smul (rhs_linear _ _) (-1))
        (rhs_linear _ _)
  have ha : AnalyticOnNhd ℝ (fun t => x t) univ := (analytic_mode z u).sub (analytic_mode w v)
  obtain ⟨s,hs⟩ := wave_not_same hu hv h.equal h.lower h.higher
  have hn : ∃ t, x t ≠ 0 := ⟨s,sub_ne_zero.mpr hs⟩
  obtain ⟨d,hp,he⟩ := h.periods.repeats (h.lower.trans_lt h.higher)
  refine decayingWitness_of_orbit hx ha ?_ (analytic_history_ne ha hn) hp
    fun n => pair_adjacent hq hd hz hw hu hv h.equal (he n).1 (he n).2
  refine ⟨‖u‖+‖v‖+1,-z.re,by positivity,neg_pos.mpr h.negative,fun t _ => ?_⟩
  rw [neg_neg,h.equal]
  have hm := mode_bound z u t
  rw [h.equal] at hm
  exact (norm_sub_le _ _).trans ((add_le_add hm (mode_bound w v t)).trans
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) (Real.exp_pos _).le))

theorem Resonance.failure (h : Resonance q η z w) (hq : ConstantCase b J q)
    (hd : ∀ j, Static (lag η j)) : MeanFailure η q z.re := by
  obtain ⟨U,hu⟩ := hq.2.1.operators (static_clocks hd).measurable
  have hw := h.witness hq hd
  exact ⟨⟨U,hu,fun _ ht => cluster_gaps hq.2.1 hq.1 hd hu ht h.cluster⟩,
    hw.not_full,h.cluster,hw⟩

end Auto

end CyclicDelay
