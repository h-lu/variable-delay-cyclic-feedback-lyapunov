module

public import Delay.PhaseReturn

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Sp

open Module End
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M A B K P Q : E →L[ℂ] E} {x y z : E} {μ : ℂ} {a b r : ℝ}


open Asymptotic

def peak (M : E →L[ℂ] E) (μ : ℂ) (z : E) (d : ℕ) :=
  (d.factorial : ℂ)⁻¹ • chain M μ z d

theorem pack_lim {t : ℕ → ℂ} (ht : Tendsto (fun n => ‖t n‖) along atTop)
    (M : E →L[ℂ] E) (μ : ℂ) (z : E) (d : ℕ) :
    Tendsto (fun n => (t n ^ d)⁻¹ • pack M μ z d (t n)) along (𝓝 (peak M μ z d)) := by
  let F (k n : ℕ) := ((bin k).eval (t n) / t n ^ d) • chain M μ z k
  have hu := tendsto_finsetSum (a := fun _ => (0 : E)) (f := F) (Finset.range d)
    (fun k hk => by
      simpa using (bin_lower ht (Finset.mem_range.mp hk)).smul
        (tendsto_const_nhds (x := chain M μ z k)))
  have hv : Tendsto (F d) along (𝓝 (peak M μ z d)) :=
    (bin_lim ht d).smul tendsto_const_nhds
  simp only [Finset.sum_const_zero] at hu
  have hw := hu.add hv
  rw [zero_add] at hw
  refine hw.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [pack,Finset.smul_sum,Finset.sum_range_succ]
  simp only [F,smul_smul,div_eq_mul_inv,mul_comm]

def geom (M : E →L[ℂ] E) (μ : ℂ) (z : E) (d : ℕ) (k : ℤ) :=
  μ^k • pack M μ z d k

def scaleAt (ρ : ℝ) (d : ℕ) (k : ℤ) := (k:ℝ)^d * ρ^k

theorem scale_ne (h : 0 < r) (d : ℕ) {k : ℤ} (hk : k ≠ 0) : scaleAt r d k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr hk)) (zpow_ne_zero _ h.ne')

theorem geom_step {d : ℕ} (hμ : μ ≠ 0) (he : chain M μ z (d+1) = 0) (k : ℤ) :
    M (geom M μ z d k) = geom M μ z d (k+1) := by
  rw [geom,map_smul,pack_next hμ he,smul_smul,geom,zpow_add₀ hμ,zpow_one,Int.cast_add,Int.cast_one]

theorem geom_lim {t : ℕ → ℤ} (ht : Tendsto (fun n => ‖(t n:ℂ)‖) along atTop)
    (hs : Tendsto (fun n => (μ / (r:ℂ))^(t n)) along (𝓝 1))
    (M : E →L[ℂ] E) (z : E) (d : ℕ) :
    Tendsto (fun n => ((scaleAt r d (t n))⁻¹:ℂ) • geom M μ z d (t n)) along
      (𝓝 (peak M μ z d)) := by
  have h := hs.smul (pack_lim ht M μ z d)
  rw [one_smul] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [geom,smul_smul,smul_smul,scaleAt,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_zpow,Complex.ofReal_intCast,div_zpow,mul_inv_rev,div_eq_mul_inv]
  congr 1
  ring

theorem geom_real_lim {t : ℕ → ℤ} (ht : Tendsto (fun n => ‖(t n:ℂ)‖) along atTop)
    (hs : Tendsto (fun n => (μ / (r:ℂ))^(t n)) along (𝓝 1))
    (M : ComplexOperator c) (z : ComplexHistory c) (d : ℕ) :
    Tendsto (fun n => (scaleAt r d (t n))⁻¹ • geom M μ z d (t n)) along
      (𝓝 (peak M μ z d)) := by
  refine (geom_lim ht hs M z d).congr' (Eventually.of_forall fun n => ?_)
  rw [← Complex.ofReal_inv]
  ext1 θ
  funext i
  exact Complex.real_smul.symm

end Sp

end CyclicDelay
