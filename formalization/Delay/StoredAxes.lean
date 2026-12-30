module

public import Delay.LagPiece

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Tent
variable {η : Arguments c} {t h L : ℝ} {N : ℕ} {i : Row c}

def constantAxes (η : Arguments c) (t : ℝ) (hN : N ≤ c.m) (hL : 0 ≤ L) : Axes η t N L where
  v k := ⟨fun _ j => if j.val = k then 1 else 0,continuous_const⟩
  peak k hk := ⟨⟨k,hk.trans_le hN⟩,origin c,by
    change η.read _ t ≤ t+0; rw [add_zero]; exact sub_nonpos.mp (η.band _ _).2,
    by simp⟩
  bound k _ θ j := by simp only [ContinuousMap.coe_mk]; split <;> simp
  ordered k _ j _ i θ u ζ hi hu h := by
    have hk : i.val = k := by simpa using hi
    have hj : u.val = j := by simpa using hu
    rw [← hk,← hj]
    exact (h.elim (fun hh => hh.le) (fun hh => hh.1.le) : i ≤ u)
  lip k _ θ ζ i := by
    simp only [ContinuousMap.coe_mk,sub_self,abs_zero]; positivity

def Tent.axes (hh : 0 < h) (hn : 0 < N) (he : h ≤ lag η i t) :
    Axes η t N (radius h N)⁻¹ where
  v k := ⟨fun θ j => if j = i then shape (radius h N) (center h (radius h N) k) θ.val else 0,
    continuous_pi fun j => by
      by_cases hj : j = i
      · simp only [ite_eq_left hj,shape]; fun_prop
      · simp only [ite_eq_right hj]; exact continuous_const⟩
  peak k hk := by
    have hv := center_interval hh hk
    have hb := he.trans (lag_range _ _ _).2
    refine ⟨i,⟨_,(neg_le_neg hb).trans hv.1,hv.2⟩,?_,?_⟩
    · change η.read i t ≤ t+center h (radius h N) k
      unfold lag at he; linarith [hv.1]
    · simp [shape]
  bound k _ θ j := by
    simp only [ContinuousMap.coe_mk]
    split
    · exact bounds (rad_pos hh hn) _ _
    · simp
  ordered k _ j _ a θ u ζ ha hu hle := by
    have ha' : a = i := by by_contra hh; simp [hh] at ha
    have hu' : u = i := by by_contra hh; simp [hh] at hu
    subst a u
    simp only [ContinuousMap.coe_mk,ite_true] at ha hu
    exact ordered (rad_pos hh hn) ha hu ((hle.resolve_left (lt_irrefl _)).2)
  lip k _ θ ζ j := by
    simp only [ContinuousMap.coe_mk]
    split
    · exact lip (rad_pos hh hn) _ _ _
    · simp only [sub_self,abs_zero]
      exact mul_nonneg (inv_nonneg.mpr (rad_pos hh hn).le) (abs_nonneg _)

theorem rank_le (η : Arguments c) (n : ℕ) : rankAt η n ≤ n+1 := by
  unfold rankAt; split <;> omega

def axesScale (h : ℝ) (P : ℕ) := ((P:ℝ)+1) * (radius h (P+1))⁻¹

variable {p : Parameters} {w : Design c p} {d : Data c} {r : Tolerances w}

theorem HasStorage.axes (hh : 0 < h) (hs : HasStorage c p h) (hr : Regular p η)
    (P : ℕ) (t : ℝ) :
    Nonempty (Axes η t (rankAt η P) (radius h (P+1))⁻¹) := by
  by_cases hi : IdentityClocks η
  · exact ⟨constantAxes η t (by rw [rankAt,ite_eq_left hi]; exact min_le_right _ _)
      (inv_nonneg.mpr (rad_pos hh (Nat.succ_pos P)).le)⟩
  obtain ⟨i,he⟩ := hs _ hr hi t
  rw [rankAt,ite_eq_right hi]
  exact ⟨Tent.axes hh (Nat.succ_pos P) he⟩

theorem Tolerances.planes (hh : 0 < h) (hs : HasStorage c p h) (hd : Admissible p r.ν d)
    (hk : axesScale h w.P ≤ w.K) :
    ∃ Y : Planes c, ∀ k, Level c w.P k → ∀ t,
      Dim (Y k t) (rankAt d.η k) ∧ (∀ φ ∈ Y k t, Inside (r.index d) k t φ) ∧
      ∀ j, Level c w.P j → j ≤ k → Y j t ≤ Y k t := by
  let A (t : ℝ) := Classical.choice (hs.axes hh hd.regular w.P t)
  refine ⟨fun k t => (A t).plane (rankAt d.η k),fun k hlev t => ?_⟩
  have hn := rank_mono d.η hlev.2
  have hl := (inv_pos.mpr (rad_pos hh (Nat.succ_pos w.P))).le
  have hg : (rankAt d.η k:ℝ) * (Tent.radius h (w.P+1))⁻¹ ≤ w.K := by
    unfold axesScale at hk
    apply le_trans _ hk
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn.trans (rank_le _ _)) hl
  have hK : 1 ≤ w.K := by linarith [w.Kbig,w.inverse.one]
  exact ⟨(A t).dimension hn,fun φ hφ => (of_wide hd ((A t).test hn (rank_positive _ _)
    (rank_le _ _) hlev.1 hl hK hg r.wide.le hφ)).inside hlev,
    fun j _ hj => (A t).nested (rank_mono _ hj)⟩


end CyclicDelay
