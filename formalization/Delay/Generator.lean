module

public import Delay.Averages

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

omit [FiniteDimensional ℂ E] in
theorem constant_future {g : ℝ → E} (hg : Continuous g)
    (hd : ∀ r, 0 < r → HasDerivAt g 0 r) (ht : 0 ≤ t) : g t = g 0 := by
  rcases ht.eq_or_lt with h|h
  · rw [h]
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[>] (0:ℝ)) tendsto_const_nhds
    (hg.continuousWithinAt (x := 0))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun _ ha => (hd _ ha).differentiableAt.differentiableWithinAt)
      (fun _ ha => (hd _ ha).deriv) h hr

namespace Flow
variable {f : Flow E}

omit [FiniteDimensional ℂ E] in
theorem Speed.unique (h : f.Speed x y) (h' : f.Speed x u) : y = u := by
  rw [← f.at_zero y,← f.at_zero u]
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[>] (0:ℝ))
    (f.cont y).continuousWithinAt (f.cont u).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with t ht using (h _ ht).unique (h' _ ht)

variable (f) in
def generator : Module.End ℂ E where
  toFun x := (f.total x).choose
  map_add' x y := (f.total _).choose_spec.unique fun t ht => by
    simpa only [map_add,Pi.add_def] using
      ((f.total x).choose_spec t ht).add ((f.total y).choose_spec t ht)
  map_smul' a x := (f.total _).choose_spec.unique fun t ht => by
    simpa only [map_smul,Pi.smul_def,RingHom.id_apply] using
      ((f.total x).choose_spec t ht).const_smul a

variable (f) in
theorem speed (x : E) : f.Speed x (f.generator x) := (f.total x).choose_spec

theorem weighted (hx : f.generator x = z • x + y) (ht : 0 < t) :
    HasDerivAt (fun r : ℝ => Complex.exp (-z*r) • f.V r x)
      (Complex.exp (-z*t) • f.V t y) t := by
  have hd := (((hasDerivAt_id' t).ofReal_comp.const_mul (-z)).cexp).smul (f.speed x t ht)
  apply hd.congr_deriv
  rw [hx,map_add,map_smul,Complex.ofReal_one,mul_one,smul_add,smul_smul,mul_neg,neg_smul]
  abel

omit [FiniteDimensional ℂ E] in
theorem unweight (z : ℂ) (t : ℝ) (x : E) :
    Complex.exp (z*t) • (Complex.exp (-z*t) • x) = x := by
  rw [smul_smul,← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero,one_smul]

theorem eigen (hx : f.generator x = z • x) (ht : 0 ≤ t) :
    f.V t x = Complex.exp (z*t) • x := by
  have hu : Continuous (fun r : ℝ => Complex.exp (-z*r) • f.V r x) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul (f.cont _)
  have he := constant_future hu (fun r hr => by
    simpa only [map_zero,smul_zero] using
      weighted (hx.trans (add_zero _).symm) hr) ht
  rw [Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_smul,f.at_zero] at he
  exact (unweight z t _).symm.trans (congrArg _ he)

theorem chain (hx : f.generator x = z • x + y) (hy : f.generator y = z • y)
    (ht : 0 ≤ t) : f.V t x = Complex.exp (z*t) • (x + (t:ℂ) • y) := by
  have hu : Continuous (fun r : ℝ => Complex.exp (-z*r) • f.V r x - (r:ℂ) • y) :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      (f.cont _)).sub (Complex.continuous_ofReal.smul continuous_const)
  have he := constant_future hu (fun r hr => by
    apply ((weighted hx hr).sub ((hasDerivAt_id' r).ofReal_comp.smul_const y)).congr_deriv
    rw [eigen hy hr.le,smul_smul,← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero,
      Complex.ofReal_one,sub_self]) ht
  rw [Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_smul,f.at_zero,zero_smul,sub_zero,
    sub_eq_iff_eq_add] at he
  exact (unweight z t _).symm.trans (congrArg _ he)

end Flow
end Auto

end CyclicDelay
