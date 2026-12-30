module

public import Delay.PickTime

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation Asymptotic

def HasCap (c : Cycle) (p : Parameters) (P : ℕ) (L : ℝ) :=
  ∀ {η : Arguments c} {q : Coeff c} {x : Curve c}, Regular p η →
    ExactEntire η q p.bounds x → PastRecord (p.rate+1) x → ‖x 0‖ = 1 →
    count (atTime η x L) ≤ (P:ℕ∞)

theorem nat_limit : Tendsto (fun n : ℕ => (n:ℝ)) along atTop :=
  tendsto_atTop.mpr fun z => (along_large z).mono fun _ h => h.le

theorem rate_plus_pos (p : Parameters) : 0 < p.rate+1 := by linarith [p.rate_pos]

theorem has_cap (c : Cycle) (p : Parameters) :
    ∃ P, parity c P ∧ p.target ≤ P ∧ ∃ L > (0:ℝ), HasCap c p P L := by
  by_contra! hn
  have bad (n : ℕ) :
      ∃ (η : Arguments c) (q : Coeff c) (x : Curve c), Regular p η ∧ ExactEntire η q p.bounds x ∧
        PastRecord (p.rate+1) x ∧ ‖x 0‖ = 1 ∧ (n:ℕ∞) < count (atTime η x (n+1)) := by
    obtain ⟨P,hP,hp⟩ := parity_above c (max n p.target)
    have h' := hn P hp ((le_max_right _ _).trans hP) (n+1) (by positivity)
    unfold HasCap at h'
    push Not at h'
    obtain ⟨η,q,x,hη,he,hr,hx,hh⟩ := h'
    exact ⟨η,q,x,hη,he,hr,hx,
      (ENat.natCast_le_natCast.mpr ((le_max_left _ _).trans hP)).trans_lt hh⟩
  choose f q x hf he hr hx hh using bad
  let d (n) := Trial.ofExact (hf n) (he n).bounds (he n).gate
  have he' (n : ℕ) : Entire (d n).run (x n) := by
    rw [Trial.run,show (d n).law = _ from Trial.exact_law _ _ _]
    exact (he n).sol
  have hf' (n : ℕ) : Forward (d n).run (x n) (-(n:ℝ)) := he' n _
  have hν : Tendsto (fun n => (d n).ν) along (𝓝 0) := tendsto_const_nhds
  have hμ := (rate_plus_pos p).le
  obtain ⟨η,y,hl,hy,hy'⟩ := record_limit hμ nat_limit hf' (fun n => (hr n).size _) hx hν
  have hfin := hy'.count_finite hμ ⟨_,hy.2⟩ 0
  obtain ⟨k,hk,_,_⟩ := count_spec hfin
  obtain ⟨t,ht,_,ht'⟩ := hl.pick (starts_of_past nat_limit hf' 0)
    (active_now (norm_pos_iff.mp hy.1) η) hk.le le_rfl
  obtain ⟨n,h1,h2,h3⟩ := (ht'.and ((along_large t).and (along_large k))).exists
  have hcost : cost (d n) = 0 := Real.sqrt_zero
  rw [hcost,untrimmed_eq] at h1
  have hle : count (atTime (f n) (x n) (n+1)) ≤ (k:ℕ∞) :=
    (move_common ((he n).on_interval (show t ≤ n+1 by linarith))).le.trans h1
  exact (hh n).not_ge (hle.trans (ENat.natCast_le_natCast.mpr (by exact_mod_cast h3.le)))

end CyclicDelay
