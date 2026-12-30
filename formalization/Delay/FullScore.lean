module

public import Delay.FullPlan

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Floquet

open Asymptotic Module End Sp
variable (f : Floquet c) {s t a ρ b r R : ℝ} {φ ψ : History c} {z : ℂ} {k : VectorKind}
variable {δ ε B D : ℝ} {n j : ℕ} {x : Curve c}

namespace FullPlan
variable {f} (p : f.FullPlan) {m : ℕ}


theorem closed (m : ℕ) : IsClosed {φ | p.score φ ≤ m} := by
  apply isClosed_of_closure_subset
  intro φ h
  obtain ⟨u,hu,ht⟩ := of_closure h
  have hh : ∀ᶠ i in along, f.evalTime f.T (u i) = 0 ∨
      ∃ J : Fin (m+1) × Fin (m+1), p.offset J.1.val + J.2.val ≤ m ∧
        f.Tube (p.R J.1.val) (p.δ J.1.val) (f.stage J.2.val (u i)) := by
    filter_upwards with i
    have hle : p.score (u i) ≤ m := hu i
    rcases p.spec (u i) with h|⟨j,n,he,hj⟩
    · exact Or.inl h.2
    have := p.grows j
    exact Or.inr ⟨(⟨j,by omega⟩,⟨n,by omega⟩),he.symm.trans_le hle,hj⟩
  rcases along_or.mp hh with hz|hb
  · have he := tendsto_nhds_unique ((f.evalTime f.T).continuous.continuousAt.tendsto.comp ht)
      (tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm))
    exact (p.le (Or.inl ⟨rfl,he⟩)).trans (Nat.zero_le _)
  obtain ⟨J,hJ⟩ := along_exists.mp hb
  obtain ⟨_,hle,_⟩ := hJ.exists
  exact (p.stage_le ((Tube.closed f _ _).mem_of_tendsto
    ((f.stage J.2.val).continuous.continuousAt.tendsto.comp ht)
    (hJ.mono fun _ hi => hi.2))).trans hle

theorem shifted (ht : 0 ≤ t) (φ : History c) : p.score (f.evalTime t φ) ≤ p.score φ := by
  rcases p.spec φ with ⟨he,hz⟩|⟨j,n,he,hh⟩
  · apply p.le
    exact Or.inl ⟨he,by rw [p.fixed.commute ht f.Tpos.le,hz,map_zero]⟩
  rw [he]
  apply p.stage_le
  rw [stage,p.fixed.commute ht (f.stage_pos n)]
  exact hh.shift p.fixed (p.pos j) ht

theorem scale (φ : History c) (a : ℝ) : p.score (a • φ) ≤ p.score φ := by
  rcases p.spec φ with ⟨he,hz⟩|⟨j,n,he,hh⟩
  · exact p.le (Or.inl ⟨he,by rw [map_smul,hz,smul_zero]⟩)
  rw [he]
  exact p.stage_le (by rw [map_smul]; exact hh.scale _)

theorem stuck (hn : f.evalTime f.T φ ≠ 0)
    (he : p.score φ = p.score (f.evalTime f.T φ)) :
    ∃ j, j ≤ p.score φ ∧ p.score φ = p.offset j ∧ f.Tube (p.R j) (p.δ j) φ ∧
      f.Last p.R j (p.δ j) (f.evalTime f.T φ) := by
  rcases p.spec φ with hx|⟨j,n,hj,hh⟩
  · exact (hn hx.2).elim
  cases n with
  | succ n =>
    have hx := p.stage_le (j := j) (n := n) (φ := f.evalTime f.T φ)
      (by rw [p.fixed.suc]; exact hh)
    omega
  | zero =>
    rw [Nat.add_zero] at hj
    rw [f.stage_zero] at hh
    refine ⟨j,(p.grows j).trans_eq hj.symm,hj,hh,hh.shift p.fixed (p.pos j) f.Tpos.le,?_⟩
    rintro i rfl
    by_contra! h
    have hx := p.stage_le (p.next i _ h.le)
    rw [offset] at hj
    omega

def bottom (c : Cycle) : ℕ := if c.δ = 1 then 0 else 1
def value (φ : History c) : ℕ := bottom c + 2*p.score φ
def index : Index c := fun _ φ => (p.value φ : ℕ∞)

theorem value_parity (φ : History c) : parity c (p.value φ) := by
  have hh : parity c (bottom c) := by
    rcases c.hδ with h|h <;> norm_num [bottom,parity,h]
  unfold value
  generalize p.score φ = m
  induction m with
  | zero => simpa using hh
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact parity_plus_two ih

theorem compare : p.index s φ ≤ p.index t ψ ↔ p.score φ ≤ p.score ψ := by
  rw [index,index,ENat.natCast_le_natCast,value,value]
  omega

theorem closed_values : ClosedSublevels p.index := by
  intro m
  have he : {z : ℝ × History c | p.index z.1 z.2 ≤ (m : ℕ∞)} =
      ⋃ j ∈ {i : ℕ | bottom c + 2*i ≤ m},
        {z : ℝ × History c | p.score z.2 ≤ j} := by
    ext z
    simp only [mem_iUnion,mem_ofPred_eq,index,value,ENat.natCast_le_natCast]
    exact ⟨fun h => ⟨_,h,le_rfl⟩,fun ⟨i,hi,hle⟩ => by omega⟩
  rw [he]
  have hf : {i : ℕ | bottom c + 2*i ≤ m}.Finite :=
    (finite_Iic m).subset fun i hi => by
      change bottom c + 2*i ≤ m at hi
      change i ≤ m
      omega
  exact hf.isClosed_biUnion fun j _ => (p.closed j).preimage continuous_snd

end FullPlan
end Floquet

end CyclicDelay
