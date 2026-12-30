module

public import Delay.MomentReach

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation

/-- A finite family of disjoint positive histories in list order. Every
member attains one at a point of the active part. -/
structure Axes (η : Arguments c) (t : ℝ) (N : ℕ) (L : ℝ) where
  v : ℕ → History c
  peak : ∀ k < N, ∃ (i : Row c) (θ : Window c), η.read i t ≤ t+θ.val ∧ v k θ i = 1
  bound : ∀ k < N, ∀ θ i, v k θ i ∈ Icc (0:ℝ) 1
  ordered : ∀ k < N, ∀ j < N, ∀ i θ u ζ,
    v k θ i ≠ 0 → v j ζ u ≠ 0 → i < u ∨ i = u ∧ θ.val ≤ ζ.val → k ≤ j
  lip : ∀ k < N, ∀ θ ζ i, |v k θ i-v k ζ i| ≤ L*|θ.val-ζ.val|

variable {η : Arguments c} {t L : ℝ} {N m n : ℕ}

namespace Axes

variable (A : Axes η t N L)

def sum (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] History c where
  toFun a := ∑ j, a j • A.v j.val
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.smul_sum,smul_smul]

def plane (m : ℕ) : Space c := LinearMap.range (A.sum m)

theorem axis (k : ℕ) (h : k < m) : A.v k ∈ A.plane m := by
  let j : Fin m := ⟨k,h⟩
  refine ⟨fun i => if i = j then 1 else 0,?_⟩
  change ∑ i : Fin m, (if i = j then (1:ℝ) else 0) • A.v i.val = A.v k
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [j]
  · intro i _ hi; simp [hi]

theorem nested (hm : m ≤ n) : A.plane m ≤ A.plane n := by
  rintro _ ⟨a,rfl⟩
  exact (A.plane n).sum_mem (t := Finset.univ) fun i _ => (A.plane n).smul_mem (a i)
    (A.axis _ (i.isLt.trans_le hm))

theorem value (a : Fin m → ℝ) (θ : Window c) (i : Row c) :
    A.sum m a θ i = ∑ j, a j * A.v j.val θ i := by
  simp [sum,ContinuousMap.sum_apply,Finset.sum_apply]

theorem single (hm : m ≤ N) (a : Fin m → ℝ) {j : Fin m} {θ : Window c} {i : Row c}
    (hj : A.v j.val θ i ≠ 0) : A.sum m a θ i = a j * A.v j.val θ i := by
  rw [A.value]
  apply Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
  intro k _ hk
  have he : A.v k.val θ i = 0 := by
    by_contra hn
    have hj' := j.isLt.trans_le hm
    have hk' := k.isLt.trans_le hm
    exact hk (Fin.ext (le_antisymm
      (A.ordered _ hk' _ hj' _ _ _ _ hn hj (Or.inr ⟨rfl,le_rfl⟩))
      (A.ordered _ hj' _ hk' _ _ _ _ hj hn (Or.inr ⟨rfl,le_rfl⟩))))
  rw [he,mul_zero]

theorem member (hm : m ≤ N) (a : Fin m → ℝ) {θ : Window c} {i : Row c}
    (hh : A.sum m a θ i ≠ 0) :
    ∃ j : Fin m, 0 < A.v j.val θ i ∧ A.sum m a θ i = a j * A.v j.val θ i := by
  rw [A.value] at hh
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  have he := right_ne_zero_of_mul hj
  exact ⟨j,lt_of_le_of_ne (A.bound _ (j.isLt.trans_le hm) θ i).1 he.symm,A.single hm a he⟩

theorem peak_value (hm : m ≤ N) (j : Fin m) :
    ∃ (i : Row c) (θ : Window c), η.read i t ≤ t+θ.val ∧ ∀ a, A.sum m a θ i = a j := by
  obtain ⟨i,θ,hi,hθ⟩ := A.peak _ (j.isLt.trans_le hm)
  exact ⟨i,θ,hi,fun a => by rw [A.single hm a (hθ.trans_ne one_ne_zero),hθ,mul_one]⟩

theorem dimension (hm : m ≤ N) : Dim (A.plane m) m := by
  have hi : Function.Injective (A.sum m) := by
    intro a b he
    funext j
    obtain ⟨i,θ,_,hh⟩ := A.peak_value hm j
    rw [← hh a,he,hh]
  unfold plane
  exact ⟨inferInstance,by rw [LinearMap.finrank_range_of_inj hi,Module.finrank_pi,Fintype.card_fin]⟩

theorem coefficient (hm : m ≤ N) (a : Fin m → ℝ) (j : Fin m) :
    |a j| ≤ ‖A.sum m a‖ := by
  obtain ⟨i,θ,_,hh⟩ := A.peak_value hm j
  rw [← hh a,← Real.norm_eq_abs]
  exact norm_coord_le _ _ _

end Axes


end CyclicDelay
