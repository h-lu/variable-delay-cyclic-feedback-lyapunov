module

public import Delay.RootChains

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

theorem nontrivial_group (hm : Multiplier f.baseM w) : Nontrivial (f.groupAt ‖w‖) := by
  obtain ⟨a,ha,hn⟩ := hm.2.exists_hasEigenvector
  exact ⟨⟨⟨a,in_part (a := fun r => ‖w‖ = r) hm rfl (eigenspace_le_maxGenEigenspace ha)⟩,0,
    fun h => hn (congrArg Subtype.val h)⟩⟩

namespace Stationary
variable (h : f.Stationary) [FiniteDimensional ℂ (f.groupAt r)] {X Y : f.groupAt r}

theorem chain_shape (hx : (h.evolution r).generator X = z • X + Y)
    (hy : (h.evolution r).generator Y = z • Y) : f.Shape z X.val Y.val := by
  intro t ht
  rw [← h.evolution_val ht X,Flow.chain hx hy ht]
  rfl

theorem eigen_shape (hx : (h.evolution r).generator X = z • X) : f.Shape z X.val 0 := by
  exact h.chain_shape (Y := 0) (hx.trans (add_zero _).symm)
    (by rw [map_zero,smul_zero])

include h

theorem realize [Nontrivial (f.groupAt r)] : ∃ z : ℂ, Characteristic f.q f.η z ∧
    Real.exp (z.re*f.T) = r := by
  obtain ⟨z,hz⟩ := (h.evolution r).generator.exists_eigenvalue
  obtain ⟨X,hx,hn⟩ := hz.exists_hasEigenvector
  have hv := h.eigen_shape (mem_eigenspace_iff.mp hx)
  have he : X.val ≠ 0 := fun h => hn (Subtype.ext h)
  exact ⟨z,hv.char h he,hv.radius he X.property⟩

variable {rate : ℝ}

omit [FiniteDimensional ℂ (f.groupAt r)] in
theorem far_shape (hh : FarPairs f.q f.η rate) (hr : r ≤ Real.exp (-(rate+1)*f.T))
    (hx : f.Shape z X.val 0) (hn : X.val ≠ 0) : SimplePair f.q f.η z := by
  rw [← hx.radius hn X.property,Real.exp_le_exp,mul_le_mul_iff_left₀ f.Tpos] at hr
  exact hh z (by linarith) (hx.char h hn)

theorem semisimple (hh : FarPairs f.q f.η rate) (hr : r ≤ Real.exp (-(rate+1)*f.T))
    (hx : X ∈ maxGenEigenspace (h.evolution r).generator z) :
    (h.evolution r).generator X = z • X := by
  let L := (h.evolution r).generator
  apply root_induct (A := LinearMap.toContinuousLinearMap L) hx
    (p := fun x => L x = z • x)
  · rw [map_zero,smul_zero]
  intro x hy
  let y := L x - z • x
  have he : L x = z • x + y := by unfold y;abel
  have hx' := h.chain_shape (X := x) (Y := y) he hy
  have hy' := h.eigen_shape (X := y) (z := z) hy
  by_contra hn
  have hn' : y.val ≠ 0 := fun h => hn (sub_eq_zero.mp (Subtype.ext h : y = 0))
  exact (h.far_shape hh hr hy' hn').simple _ _ (hy'.kernel h) (hy'.amplitude hn')
    (hx'.compat hy' h)

end Stationary
end Floquet

end CyclicDelay
