module

public import Delay.OrbitLimits

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


variable {F : Law c} {U : Operators c} {K T s t : ℝ} {x : Curve c}

theorem retreat (s : ℝ) (hp : 0 < T) :
    Tendsto (fun n : ℕ => s+((-(n:ℤ):ℤ):ℝ)*T) atTop atBot := by
  apply tendsto_atBot.mpr
  intro t
  filter_upwards [((tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually
    (eventually_ge_atTop (s-t)))] with n hn
  rw [Int.cast_neg,Int.cast_natCast]
  linarith

theorem Represents.lattice (h : Represents (Solves F) U) (hb : LawBounds F K)
    (hp : Function.Periodic F T) (ht : 0 < T) (H : ℤ → History c)
    (hh : ∀ k, U (s+T) s (H k) = H (k+1)) :
    ∃ x, Entire (Solves F) x ∧ ∀ k : ℤ, segment x (s+k*T) = H k := by
  let a (k : ℤ) : ℝ := s+k*T
  have ha (k : ℤ) : a (k+1) = a k + T := by simp [a]; ring
  have hac (k : ℤ) : a k ≤ a (k+1) := by rw [ha]; exact le_add_of_nonneg_right ht.le
  have hu (k : ℤ) : U (a (k+1)) (a k) (H k) = H (k+1) := by
    rw [ha,show a k + T = s+T+k*T by unfold a; ring]
    rw [show a k = s+k*T from rfl,h.periodic hb (hp.int_mul k) (le_add_of_nonneg_right ht.le),hh]
  have he (n : ℕ) : -((↑(n+1)):ℤ)+1 = -(n:ℤ) := by omega
  obtain ⟨x,hx,hy⟩ := h.from_past (fun n => a (-n)) (fun n => H (-n)) (retreat s ht)
    (fun n => by simpa only [he] using hac (-(↑(n+1):ℤ)))
    (fun n => by simpa only [he] using hu (-(↑(n+1):ℤ)))
  refine ⟨x,hx,fun k => ?_⟩
  change segment x (a k) = _
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg k
  · induction n with
    | zero => simpa using hy 0
    | succ n ih =>
      rw [Nat.cast_succ,← hu,← ih,h.2 _ _ _ (hx _ _ (hac _))]
  exact hy n

theorem lattice_past (h : LawBounds F K) (hx : Entire (Solves F) x)
    (ht : 0 < T) {C : ℝ}
    (hb : ∀ n : ℕ, ‖segment x (s+((-(n:ℤ):ℤ):ℝ)*T)‖ ≤ C) : BackwardBounded x := by
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := s) (b := 0)).bddAbove_image x.continuous.norm.continuousOn
  refine ⟨max L (grow K T*C),fun t ht' => ?_⟩
  rcases le_total s t with hs|hs
  · exact le_max_of_le_left (hL (mem_image_of_mem _ ⟨hs,ht'⟩))
  let a (n : ℕ) := s+((-(n:ℤ):ℤ):ℝ)*T
  have he : ∃ n, a n ≤ t := ((retreat s ht).eventually (eventually_le_atBot t)).exists
  have hn : a (Nat.find he) ≤ t := Nat.find_spec he
  have hl : t-a (Nat.find he) ≤ T := by
    cases hk : Nat.find he with
    | zero => simpa [a] using sub_le_iff_le_add.mpr (hs.trans (le_add_of_nonneg_left ht.le))
    | succ n =>
      have hh : t < a n := lt_of_not_ge (Nat.find_min he (by omega))
      have hi : a (n+1) = a n - T := by simp [a]; ring
      rw [hi]
      linarith
  exact le_max_of_le_right ((norm_now_le x _).trans ((h.grow (hx _ _ hn) hl).trans
    (mul_le_mul_of_nonneg_left (hb _) (grow_pos _ _).le)))

end CyclicDelay
