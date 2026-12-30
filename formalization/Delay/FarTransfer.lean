module

public import Delay.ModePlane

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Floquet
open Auto Sp Module End
open scoped ComplexConjugate
variable {f : Floquet c} {s t r : ℝ} {x y : ComplexHistory c} {z w : ℂ}

theorem embed_group (hr : 0 < r) {φ : History c}
    (hφ : φ ∈ modulusSpace .generalized f.baseM r) : embed c φ ∈ f.groupAt r := by
  have := (finite_circle (f.power 0) hr).fintype
  obtain ⟨v,hv,he⟩ := embed_sum (f.extM 0) hφ
  rw [← he]
  exact Submodule.sum_mem _ fun i _ =>
    in_part (a := fun t => r = t) ⟨norm_pos_iff.mp (hr.trans_eq i.property.2.symm),
      i.property.1⟩ i.property.2.symm (hv i)

namespace Stationary
variable (h : f.Stationary) {rate : ℝ} {J : Set (Link c)} {b : Bounds}
  {u : Row c → ℂ}
include h

theorem plane_le (hq : ConstantCase b J f.q) (hh : FarPairs f.q f.η rate)
    (hr : r ≤ Real.exp (-(rate+1)*f.T)) (he : Real.exp (z.re*f.T) = r)
    (hp : SimplePair f.q f.η z) (hz : Kernel f.q f.η z u) (hu : u (first c) = 1) :
    f.groupAt r ≤ modePlane z u := by
  have := ring_finite (f.power 0) ((Real.exp_pos _).trans_eq he)
  let L := (h.evolution r).generator
  intro x hx
  have hx' : (⟨x,hx⟩ : f.groupAt r) ∈ ⨆ w, L.maxGenEigenspace w := by
    rw [iSup_maxGenEigenspace_eq_top];exact Submodule.mem_top
  apply Submodule.iSup_induction _ (motive := fun v : f.groupAt r => v.val ∈ modePlane z u)
    hx' _ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
  intro w v hv
  by_cases hn : v.val = 0
  · rw [hn];exact Submodule.zero_mem _
  have hs := h.eigen_shape (h.semisimple hh hr hv)
  have hre : w.re = z.re := mul_right_cancel₀ f.Tpos.ne'
    (Real.exp_injective ((hs.radius hn v.property).trans he.symm))
  rw [hs.profile_eq]
  exact profile_member hq hu hz (hs.kernel h) (hp.alone _ (hs.char h hn) hre)

theorem pairs (hq : ConstantCase b J f.q) (hh : FarPairs f.q f.η rate) :
    f.PairsBeyond rate := by
  intro μ hm hr
  have hn := norm_pos_iff.mpr hm.1
  have := ring_finite (f.power 0) hn
  have := nontrivial_group hm
  obtain ⟨z,hz,he⟩ := h.realize (r := ‖μ‖)
  have ht := he.le.trans hr
  rw [Real.exp_le_exp,mul_le_mul_iff_left₀ f.Tpos] at ht
  have hp := hh _ (by linarith) hz
  obtain ⟨u,hu,hk⟩ := Auto.normalized hq hz
  have hs := h.plane_le hq hh hr he hp hk hu
  have hu' : u ≠ 0 := fun h => one_ne_zero (hu.symm.trans (congrFun h (first c)))
  constructor
  · have : FiniteDimensional ℂ (modePlane z u) := by
      unfold modePlane
      apply FiniteDimensional.span_of_finite
      exact (Set.finite_singleton _).insert _
    apply le_antisymm ((Submodule.finrank_mono hs).trans (size_modePlane z u))
    rw [groupAt,f.at_period,← he]
    exact two_modes f.bounded h.coeff h.delays f.rep f.Tpos hz hp.nonreal
  exact fun φ hφ => (hp.observe _ hk hu').plane (hs (embed_group hn hφ))

end Stationary
end Floquet

end CyclicDelay
