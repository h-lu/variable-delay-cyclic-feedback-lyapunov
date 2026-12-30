module

public import Delay.Axes

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation

variable {η : Arguments c} {t L K ρ : ℝ} {N m n : ℕ}

namespace Axes

variable (A : Axes η t N L)

theorem visible (hm : m ≤ N) (hp : 0 < m) (a : Fin m → ℝ) :
    Visible η t (A.sum m a) ‖A.sum m a‖ := by
  have : Nonempty (Fin m) := ⟨⟨0,hp⟩⟩
  obtain ⟨j,_,hh⟩ := Finset.univ.exists_max_image (fun k => |a k|) Finset.univ_nonempty
  have hb : ‖A.sum m a‖ ≤ |a j| := by
    apply (ContinuousMap.norm_le _ (abs_nonneg _)).mpr
    intro θ
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs]
    by_cases he : A.sum m a θ i = 0
    · rw [he,abs_zero]; exact abs_nonneg _
    obtain ⟨k,hk,hk'⟩ := A.member hm a he
    rw [hk',abs_mul,abs_of_pos hk]
    exact (mul_le_of_le_one_right (abs_nonneg _) (A.bound _ (k.isLt.trans_le hm) θ i).2).trans
      (hh k (Finset.mem_univ _))
  obtain ⟨i,θ,hi,hθ⟩ := A.peak_value hm j
  refine ⟨i,t+θ.val,⟨hi,add_le_of_nonpos_right θ.2.2⟩,?_⟩
  change ‖A.sum m a‖ ≤ |segment (extendHistory t (A.sum m a)) t θ i|
  rwa [extendHistory_at,hθ]

theorem regular (hm : m ≤ N) (hL : 0 ≤ L) (hk : m*L ≤ K) (hρ : 0 ≤ ρ)
    (a : Fin m → ℝ) : Relaxed (A.sum m a) K ρ := by
  intro θ ζ
  have hK := (mul_nonneg (Nat.cast_nonneg m) hL).trans hk
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Pi.sub_apply,A.value,A.value,← Finset.sum_sub_distrib]
  have hh (j : Fin m) :
      ‖a j * A.v j.val θ i - a j * A.v j.val ζ i‖ ≤ ‖A.sum m a‖ * (L*|θ.val-ζ.val|) := by
    rw [Real.norm_eq_abs,← mul_sub,abs_mul]
    exact mul_le_mul (A.coefficient hm a j) (A.lip _ (j.isLt.trans_le hm) θ ζ i)
      (abs_nonneg _) (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun j _ => hh j)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ = m * L * |θ.val-ζ.val| * ‖A.sum m a‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hk
      (abs_nonneg _)).trans (le_add_of_nonneg_right hρ)) (norm_nonneg _)

def offset (t : ℝ) (p : Sample c) : Window c :=
  projIcc _ _ (neg_nonpos.mpr c.hr.le) (p.time-t)

theorem offset_eq {p : Sample c} (hp : Valid η (commonTime c t) p) :
    (offset t p).val = p.time-t := by
  have h : p.time ∈ Icc (η.read p.row t) t := hp
  have hh : p.time-t ∈ Icc (-c.r) 0 :=
    ⟨by linarith [(η.band p.row t).1,h.1],sub_nonpos.mpr h.2⟩
  rw [offset,projIcc_of_mem _ hh]

theorem colored (hm : m ≤ N) (hn : m ≤ n+1) (a : Fin m → ℝ) :
    Colorable n (historySamples η 0 t (A.sum m a)) := by
  let R (p : Sample c) (j : Fin m) :=
    0 < A.v j.val (offset t p) p.row ∧ p.value = a j * A.v j.val (offset t p) p.row
  have he (p : Sample c) (hp : p ∈ historySamples η 0 t (A.sum m a)) : p.value ≠ 0 := by
    have hh := hp.2
    rw [zero_mul] at hh; exact abs_pos.mp hh
  refine slot_of_exists he R ?_ Fin.val (fun j => by have := j.isLt; omega) ?_
  · intro p hp
    have hh : p.value = A.sum m a (offset t p) p.row := hp.1.2
    obtain ⟨j,hj,hv⟩ := A.member hm a (hh.symm.trans_ne (he p hp))
    exact ⟨j,hj,hh.trans hv⟩
  · rintro p hp q hq j k ⟨hj,hj'⟩ ⟨hk,hk'⟩ hl hneg
    have ho : j.val ≤ k.val := by
      refine A.ordered _ (j.isLt.trans_le hm) _ (k.isLt.trans_le hm) _ _ _ _ hj.ne' hk.ne' ?_
      rw [offset_eq hp.1.1,offset_eq hq.1.1]
      exact (loc_le.mp hl).imp_right fun h => ⟨h.1,sub_le_sub h.2 le_rfl⟩
    refine lt_of_le_of_ne ho fun hjk => ?_
    have hke : k = j := Fin.ext hjk.symm
    subst k
    rw [hj',hk',mul_mul_mul_comm] at hneg
    exact hneg.not_ge (mul_nonneg (mul_self_nonneg _) (mul_pos hj hk).le)

theorem test (hm : m ≤ N) (hp : 0 < m) (hn : m ≤ n+1) (hpar : parity c n)
    (hL : 0 ≤ L) (hK : 1 ≤ K) (hk : m*L ≤ K) (hρ : 0 ≤ ρ) {φ : History c}
    (hφ : φ ∈ A.plane m) : Test η K ρ n t φ := by
  obtain ⟨a,rfl⟩ := hφ
  exact ⟨Reaches.mono (A.visible hm hp a) (div_le_self (norm_nonneg _) hK),
    A.regular hm hL hk hρ a,(trimmed_mono _ _ _ hρ).trans
      (count_le (A.colored hm hn a) hpar)⟩

end Axes


end CyclicDelay
