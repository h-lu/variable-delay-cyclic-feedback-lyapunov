module

public import Delay.RootSum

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


open Polynomial

def bin : ℕ → ℂ[X]
  | 0 => 1
  | k+1 => bin k * (X-C (k:ℂ)) * C ((k:ℂ)+1)⁻¹

theorem bin_degree (k : ℕ) : (bin k).natDegree ≤ k := by
  induction k with
  | zero => simp [bin]
  | succ k ih =>
    rw [bin]
    exact (natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans
      (by rw [natDegree_X_sub_C]; omega))

theorem bin_succ (k : ℕ) (t : ℂ) :
    (bin (k+1)).eval t = (bin k).eval t * (t-k) / (k+1:ℂ) := by
  rw [bin,eval_mul,eval_mul,eval_sub,eval_X,eval_C,eval_C,div_eq_mul_inv]

theorem bin_zero (k : ℕ) : (bin (k+1)).eval 0 = 0 := by
  induction k with
  | zero => simp [bin_succ]
  | succ k ih => rw [bin_succ,ih,zero_mul,zero_div]

theorem pascal (k : ℕ) (t : ℂ) :
    (bin (k+1)).eval (t+1) = (bin (k+1)).eval t + (bin k).eval t := by
  induction k with
  | zero => simp [bin]
  | succ k ih =>
    have h0 : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    have h1 : (k:ℂ)+1+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (k+1))
    rw [bin_succ (k+1),ih,bin_succ (k+1),bin_succ k,Nat.cast_succ]
    field_simp
    ring

/-- Rescaled nilpotent chain for M = μ(I+N). -/
def chain (M : E →L[ℂ] E) (μ : ℂ) (z : E) (k : ℕ) :=
  μ⁻¹^k • ((M.toLinearMap-μ • 1)^k) z

@[simp] theorem chain_zero (M : E →L[ℂ] E) (μ : ℂ) (z : E) :
    chain M μ z 0 = z := by simp [chain]

theorem chain_step (hμ : μ ≠ 0) (M : E →L[ℂ] E) (z : E) (k : ℕ) :
    M (chain M μ z k) = μ • (chain M μ z k + chain M μ z (k+1)) := by
  let y := ((M.toLinearMap-μ • 1)^k) z
  unfold chain
  rw [pow_succ' (M.toLinearMap - μ • 1),mul_apply_eq_comp,pow_succ',map_smul]
  change μ⁻¹^k • M y = μ • (μ⁻¹^k • y + (μ⁻¹*μ⁻¹^k) • (M y-μ • y))
  rw [smul_add,mul_smul,smul_inv_smul₀ hμ,smul_sub,smul_comm μ (μ⁻¹^k),add_sub_cancel]

theorem chain_end {d : ℕ} (h : chain M μ z d = 0) {n : ℕ} (hn : d ≤ n) :
    chain M μ z n = 0 := by
  induction n,hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    have he : chain M μ z (n+1) =
        μ⁻¹ • (M.toLinearMap-μ • 1) (chain M μ z n) := by
      unfold chain
      rw [pow_succ' (M.toLinearMap-μ • 1),mul_apply_eq_comp,pow_succ',map_smul,smul_smul]
    rw [he,ih,map_zero,smul_zero]

def pack (M : E →L[ℂ] E) (μ : ℂ) (z : E) (d : ℕ) (t : ℂ) :=
  ∑ k ∈ Finset.range (d+1), (bin k).eval t • chain M μ z k

theorem pack_zero (M : E →L[ℂ] E) (μ : ℂ) (z : E) (d : ℕ) :
    pack M μ z d 0 = z := by
  rw [pack,Finset.sum_range_succ']
  simp [bin_zero,show bin 0 = 1 from rfl]

theorem pack_step (hμ : μ ≠ 0) (M : E →L[ℂ] E) (z : E)
    (d : ℕ) (t : ℂ) :
    M (pack M μ z d t) =
      μ • (pack M μ z d (t+1) + (bin d).eval t • chain M μ z (d+1)) := by
  induction d with
  | zero =>
    simpa [pack,bin] using chain_step hμ M z 0
  | succ d ih =>
    have hs (t : ℂ) : pack M μ z (d+1) t =
        pack M μ z d t + (bin (d+1)).eval t • chain M μ z (d+1) :=
      Finset.sum_range_succ _ _
    rw [hs,hs,map_add,map_smul,ih,chain_step hμ,smul_comm ((bin (d+1)).eval t) μ,← smul_add,
      pascal,add_smul,smul_add ((bin (d+1)).eval t)]
    congr 1
    abel

theorem pack_next {d : ℕ} (hμ : μ ≠ 0) (he : chain M μ z (d+1) = 0) (t : ℂ) :
    M (pack M μ z d t) = μ • pack M μ z d (t+1) := by
  rw [pack_step hμ,he,smul_zero,add_zero]

theorem pack_pow {d : ℕ} (hμ : μ ≠ 0) (he : chain M μ z (d+1) = 0) (n : ℕ) :
    (M^n) z = μ^n • pack M μ z d n := by
  induction n with
  | zero => simp [pack_zero]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_smul,pack_next hμ he,smul_smul,← pow_succ,Nat.cast_succ]

end Sp


end CyclicDelay
