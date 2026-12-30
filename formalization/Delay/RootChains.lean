module

public import Delay.Shape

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


/-- First-order compatibility for the amplitude equations at a characteristic root.
Here u is the eigenvector and v is the constant part of the next vector. -/
def Tangent (q : Coeff c) (η : Arguments c) (z : ℂ) (u v : Row c → ℂ) :=
  ∀ i, (z-q.a i 0) * v i + u i = (reverse q i:ℂ) * v (previous i) +
    (forward q i:ℂ) * Complex.exp (-z * delay η (sender i)) *
      (v (sender i) - (delay η (sender i):ℂ) * u (sender i))

def Visible (q : Coeff c) (η : Arguments c) (z : ℂ) (u : Row c → ℂ) :=
  ∀ i, u i ≠ 0 ∧ ∃ r : ℂ, r.im ≠ 0 ∧
    (forward q i:ℂ)*Complex.exp (-z * delay η (sender i))*u (sender i) = r*u i

structure SimplePair (q : Coeff c) (η : Arguments c) (z : ℂ) : Prop where
  nonreal : z.im ≠ 0
  alone : ∀ w, Characteristic q η w → w.re = z.re → w = z ∨ w = conj z
  simple : ∀ u v, Kernel q η z u → u ≠ 0 → ¬ Tangent q η z u v
  observe : ∀ u, Kernel q η z u → u ≠ 0 → Visible q η z u

def FarPairs (q : Coeff c) (η : Arguments c) (rate : ℝ) :=
  ∀ z : ℂ, z.re ≤ -rate → Characteristic q η z → SimplePair q η z

theorem Kernel.prop (h : Kernel q η z u) (g : Kernel q η z v)
    (hq : ConstantCase b J q) (hu : u (first c) = 1) : v = (v (first c)) • u := by
  let a := v (first c)
  have hh : Kernel q η z (v - a • u) := by
    intro i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination g i - a * h i
  by_contra he
  exact hh.first_ne hq (sub_ne_zero.mpr he) (by simp [hu,a])

end Auto

namespace Floquet
open Auto Sp Module End
open scoped ComplexConjugate
variable {f : Floquet c} {s t r : ℝ} {x y : ComplexHistory c} {z w : ℂ}

namespace Shape

theorem compat (hx : Shape f z x y) (hy : Shape f z y 0) (h : f.Stationary) :
    Tangent f.q f.η z (y (origin c)) (x (origin c)) := by
  intro i
  have he := hx.row h i
  rw [hx.value hy (lagPoint _ _)] at he
  simp only [lagPoint,Complex.ofReal_neg,mul_neg,neg_mul] at he
  simp only [neg_mul]
  linear_combination he

theorem kernel (hx : Shape f z x 0) (h : f.Stationary) :
    Kernel f.q f.η z (x (origin c)) := by
  have hg : Shape f z 0 0 := by intro t _; ext θ i; simp
  intro i
  simpa [sub_eq_add_neg] using hx.compat hg h i

theorem amplitude (hx : Shape f z x 0) (hn : x ≠ 0) : x (origin c) ≠ 0 := by
  intro he
  apply hn
  rw [hx.profile_eq,he]
  ext θ i
  simp [profile,wave]

theorem char (hx : Shape f z x 0) (h : f.Stationary) (hn : x ≠ 0) :
    Characteristic f.q f.η z :=
  characteristic.mpr ⟨_,hx.amplitude hn,hx.kernel h⟩

theorem radius (hx : Shape f z x 0) (hn : x ≠ 0) (hg : x ∈ f.groupAt r) :
    Real.exp (z.re*f.T) = r := by
  have he : f.baseM x = Complex.exp (z*f.T) • x := by
    rw [at_period,hx f.T f.Tpos.le]
    ext θ i; simp
  have hv : Multiplier f.baseM (Complex.exp (z*f.T)) :=
    ⟨Complex.exp_ne_zero _,Sp.eigen he hn⟩
  have hh : x ∈ f.groupAt (Real.exp (z.re*f.T)) :=
    in_part (a := fun u => Real.exp (z.re*f.T) = u) hv (exp_norm _ _).symm
      (eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.mpr he))
  rcases lt_trichotomy (Real.exp (z.re*f.T)) r with hl|hl|hl
  · exact (hn (Submodule.disjoint_def.mp (disjoint_above _ _) x
      (part_le (a := fun u => r = u) (fun _ he => hl.trans_eq he) hg) hh)).elim
  · exact hl
  exact (hn (Submodule.disjoint_def.mp (disjoint_above _ _) x
    (part_le (a := fun u => Real.exp (z.re*f.T) = u) (fun _ he => hl.trans_eq he) hh) hg)).elim

end Shape
end Floquet

end CyclicDelay
