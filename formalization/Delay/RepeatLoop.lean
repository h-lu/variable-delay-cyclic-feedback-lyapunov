module

public import Delay.JoinScale

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Splice

variable {a b B D K s t T p u ε : ℝ} {x y z : Curve c} {F : Law c}


/-- A segment of length p, with matching histories up to a real factor.
An adjacent zero is marked inside that segment. -/
def Loop (S : Evolution c) (η : Arguments c) (p : ℝ) : Prop :=
  ∃ (x : Curve c) (a A : ℝ), 1 ≤ |A| ∧ S x a (a+p) ∧
    segment x (a+p) = A • segment x a ∧
    ∃ s ∈ Icc a (a+p), segment x s ≠ 0 ∧ Adjacent η s (segment x s)

theorem repeats {U : Operators c} {A : ℝ}
    (h : Represents (Solves F) U) (hb : LawBounds F K) (hp : 0 < p)
    (hper : Function.Periodic F p) (ha : 1 ≤ |A|)
    (hx : Solves F x a (a+p)) (he : segment x (a+p) = A • segment x a) :
    ∃ y, Entire (Solves F) y ∧ BackwardBounded y ∧ ∀ s ∈ Icc a (a+p), ∀ n : ℕ,
      segment y (s+n*p) = A^n • segment x s := by
  have hn : A ≠ 0 := abs_pos.mp (one_pos.trans_le ha)
  let H (j : ℤ) := A^j • segment x a
  have hu (j : ℤ) : U (a+p) a (H j) = H (j+1) := by
    unfold H
    rw [map_smul,h.2 _ _ _ hx,he,smul_smul,zpow_add₀ hn,zpow_one]
  obtain ⟨y,hy,hY⟩ := h.lattice hb hper hp H hu
  refine ⟨y,hy,lattice_past hb hy hp (s := a) (C := ‖segment x a‖) (fun n => ?_),?_⟩
  · rw [hY]
    unfold H
    rw [norm_smul,Real.norm_eq_abs,abs_zpow]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (zpow_le_one_of_nonpos₀ ha (neg_nonpos.mpr (Int.natCast_nonneg _)))
  intro s hs n
  have hu' := h.periodic hb (hper.nat_mul n) hs.1
  have hh := hY n
  unfold H at hh
  rw [Int.cast_natCast,zpow_natCast] at hh
  rw [← h.2 _ _ _ (hy _ _ (add_le_add_left hs.1 ((n:ℝ)*p))),hh,hu',map_smul,
    h.2 _ _ _ (hx.restrict le_rfl hs.1 hs.2)]

theorem excludes {η : Arguments c}
    (hb : LawBounds F K) (hl : LawLinear F) (hp : 0 < p)
    (hper : Function.Periodic F p)
    (ho : ∀ i φ, Function.Periodic (fun t => observe η t φ i) p)
    (hh : Loop (Solves F) η p) : ¬ ∃ V, Basic (Solves F) η V := by
  obtain ⟨U,hU,_⟩ := hb.operators hl
  obtain ⟨x,a,A,ha,hx,he,s,hs,hn,i,hi⟩ := hh
  obtain ⟨y,hy,hb',hn'⟩ := repeats hU hb hp hper ha hx he
  apply lateZeros_no_basic hy hb'
  intro L
  obtain ⟨n,hn''⟩ := exists_nat_gt ((L-s)/p)
  refine ⟨s+n*p,by linarith [(div_lt_iff₀ hp).mp hn''],?_,i,?_⟩
  · rw [hn' s hs]
    exact smul_ne_zero (pow_ne_zero _ (abs_pos.mp (one_pos.trans_le ha))) hn
  rw [hn' s hs,observe_smul,show observe η (s+n*p) (segment x s) i = _
    from (ho i _).nat_mul n s,hi,smul_zero]

theorem realize_loop {η : Arguments c} (h : LawBounds F K)
    (he : 0 < ε) (hp : 0 < p) (hh : Loop (fun x s t => Approximate F x s t ε) η p) :
    ∃ ℓ : Feedback c, (∀ i, Function.Periodic (ℓ i) p) ∧ LinearError ℓ (fun _ => ε) ∧
      Loop (Solves (altered F ℓ)) η p := by
  obtain ⟨x,a,A,ha,hx,h'⟩ := hh
  obtain ⟨ℓ,hp',he',hy⟩ := realize h he hp hx
  exact ⟨ℓ,hp',he',x,a,A,ha,hy,h'⟩

end Splice

end CyclicDelay
