module

public import Delay.Intrinsic

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


variable {p : Parameters} {k : Constants} {w : RankBounds} {s t : ℝ}
  {x y : History c} {n j P : ℕ}

theorem Level.prior (hn : Level c P n) (h : 2 ≤ n) : Level c P (n-2) :=
  ⟨parity_minus_two hn.1 h,(Nat.sub_le _ _).trans hn.2⟩

theorem Level.distance (hn : Level c P n) (hj : parity c j) (h : j < n) : j+2 ≤ n := by
  by_contra! hh
  have he : n = j+1 := by omega
  have hv := hn.1
  unfold parity at hj hv
  rw [he,pow_succ,hj] at hv
  rcases c.hδ with h|h <;> linarith

theorem step_bound (η : Arguments c) (n : ℕ) : rankStep η n ≤ 2 := by
  unfold rankStep rankAt
  split_ifs <;> omega

namespace System
variable (H : System c p k w)

abbrev layer (n : ℕ) (s : ℝ) := block H.lead H.slow n s

def prior (n : ℕ) (s : ℝ) := if n < 2 then (⊥ : Space c) else H.lead (n-2) s

theorem prior_le (hn : Level c k.P n) (s : ℝ) : H.prior n s ≤ H.lead n s := by
  unfold prior; split
  · exact bot_le
  next h => exact (H.nested hn (hn.prior (le_of_not_gt h)) (Nat.sub_le _ _) s).1

theorem layer_le (n : ℕ) (s : ℝ) : H.layer n s ≤ H.lead n s := inf_le_left

theorem layer_disjoint (hn : Level c k.P n) (s : ℝ) :
    Disjoint (H.prior n s) (H.layer n s) := by
  unfold prior layer block; split
  · exact disjoint_bot_left
  next h => exact (H.lead_compl (hn.prior (le_of_not_gt h)) s).disjoint.mono_right inf_le_right

theorem layer_sup (hn : Level c k.P n) (s : ℝ) :
    H.prior n s ⊔ H.layer n s = H.lead n s := by
  apply le_antisymm (sup_le (H.prior_le hn s) (H.layer_le n s))
  unfold prior layer block
  split
  · simp
  next h =>
    intro x hx
    obtain ⟨z,hz,hh⟩ := H.lead_decomp (hn.prior (le_of_not_gt h)) s x
    have hz' := (H.nested hn (hn.prior (le_of_not_gt h)) (Nat.sub_le _ _) s).1 hz
    exact Submodule.mem_sup.mpr ⟨z,hz,x-z,⟨(H.lead n s).sub_mem hx hz',hh⟩,add_sub_cancel _ _⟩

theorem layer_dim (hn : Level c k.P n) (s : ℝ) :
    Dim (H.layer n s) (rankStep H.d.η n) := by
  have := (H.lead_dim hn s).1
  have hf := Submodule.finiteDimensional_of_le (H.layer_le n s)
  have := Submodule.finiteDimensional_of_le (H.prior_le hn s)
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (H.prior n s) (H.layer n s)
  rw [H.layer_sup hn s,(H.layer_disjoint hn s).eq_bot,finrank_bot,add_zero,
    (H.lead_dim hn s).2] at hh
  refine ⟨hf,?_⟩
  unfold rankStep
  rw [hh]
  have hp : Module.finrank ℝ (H.prior n s) =
      if n < 2 then 0 else rankAt H.d.η (n-2) := by
    by_cases h : n < 2
    · rw [show H.prior n s = ⊥ from ite_eq_left h,finrank_bot,ite_eq_left h]
    · rw [show H.prior n s = H.lead (n-2) s from ite_eq_right h,ite_eq_right h,
        (H.lead_dim (hn.prior (le_of_not_gt h)) s).2]
  rw [← hp,Nat.add_sub_cancel_left]

theorem layer_bij (hn : Level c k.P n) (ht : s ≤ t) :
    BijOn (H.U t s) (H.layer n s) (H.layer n t) := by
  apply H.bijective ht (fun _ hx => H.lead_in hn ((H.layer_le n s) hx))
    (H.layer_dim hn s) (H.layer_dim hn t)
  intro x hx
  refine ⟨H.lead_map hn ht hx.1,?_⟩
  have he := hx.2
  split
  · exact Submodule.mem_top
  next h =>
    rw [ite_eq_right h] at he
    exact H.slow_map (hn.prior (le_of_not_gt h)) ht he

end System


end CyclicDelay
