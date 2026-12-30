module

public import Delay.MovingPolynomial
public import Mathlib.Analysis.Normed.Module.HahnBanach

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


open Polynomial Asymptotic

def coordPoly (M : E →L[ℂ] E) (μ : ℂ) (z : E) (d : ℕ) (L : E →L[ℂ] ℂ) :=
  ∑ k ∈ Finset.range (d+1), bin k*C (L (chain M μ z k))

theorem coord_degree (M : E →L[ℂ] E) (μ : ℂ) (z : E) (d : ℕ) (L : E →L[ℂ] ℂ) :
    (coordPoly M μ z d L).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_mul_C_le _ _).trans ((bin_degree i).trans
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

theorem coord_eval {d : ℕ} (hμ : μ ≠ 0) (he : chain M μ z (d+1) = 0) (L : E →L[ℂ] ℂ)
    (n : ℕ) :
    L ((M^n) z) = μ^n * (coordPoly M μ z d L).eval (n:ℂ) := by
  rw [pack_pow hμ he]
  simp only [pack,coordPoly,map_smul,map_sum,smul_eq_mul,eval_finsetSum,eval_mul,eval_C]

/-- Arbitrary normalization is allowed. Along widely spaced indices the second
limit of vectors from a fixed root space is an ordinary eigenvector or zero. -/
theorem eigen_limit {d : ℕ} {x : ℕ → E} {y : ℕ → E} {z : E}
    {t : ℕ → ℕ → ℕ} {a : ℕ → ℕ → ℂ}
    (hμ : μ ≠ 0) (he : ∀ n, chain M μ (x n) (d+1) = 0)
    (ht : Spaced (fun i n => (t i n : ℂ)))
    (hy : ∀ i, Tendsto (fun n => a i n • (M^t i n) (x n)) along (𝓝 (y i)))
    (hz : Tendsto y along (𝓝 z)) : M z = μ • z := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  let p (n : ℕ) := coordPoly M μ (x n) d L
  have hh : ∀ᶠ i in along, L (M (y i)) = L (μ • y i) := by
    filter_upwards [ht.regular (d := d) (p := p) (Eventually.of_forall
      fun n => coord_degree M μ (x n) d L)] with i hi
    obtain ⟨b,hb,hr⟩ := hi
    have h₁ := (L.continuous.comp M.continuous).continuousAt.tendsto.comp (hy i)
    have h₂ := hb.mul ((L.continuous.comp (continuous_const.smul continuous_id :
      Continuous (fun v : E => μ • v))).continuousAt.tendsto.comp (hy i))
    rw [one_mul] at h₂
    apply tendsto_nhds_unique h₁
    apply h₂.congr'
    filter_upwards [hr] with n hn
    change b n * L (μ • a i n • (M^t i n) (x n)) = L (M (a i n • (M^t i n) (x n)))
    rw [map_smul M,← mul_apply_eq_comp,← pow_succ',map_smul L,map_smul L,map_smul L,
      coord_eval hμ (he n),coord_eval hμ (he n),Nat.cast_succ,pow_succ]
    unfold p at hn
    rw [hn,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    ring
  have h₁ := (L.continuous.comp M.continuous).continuousAt.tendsto.comp hz
  have h₂ := (L.continuous.comp (continuous_const.smul continuous_id :
    Continuous (fun v : E => μ • v))).continuousAt.tendsto.comp hz
  exact tendsto_nhds_unique h₁ (h₂.congr' (hh.mono fun _ h => h.symm))

end Sp


end CyclicDelay
