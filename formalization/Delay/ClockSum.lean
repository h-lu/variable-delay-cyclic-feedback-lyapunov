module

public import Delay.ClockRate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


/-- Common time for the integration argument, with physical time in
row zero. No change to the actual history space is involved. -/
def clockSum (η : Arguments c) (s : ℝ) : ℝ := ∑ i, aligned η s i

variable {η : Arguments c} {u v s t a z L : ℝ}

theorem Clocks.clockSum_cont (hη : Clocks η) : Continuous (clockSum η) :=
  continuous_finsetSum _ fun i _ => hη.aligned_cont i

theorem Clocks.clockSum_le (hη : Clocks η) (hs : s ≤ t) (i : Row c) :
    aligned η t i - aligned η s i ≤ clockSum η t - clockSum η s := by
  rw [clockSum,clockSum,← Finset.sum_sub_distrib]
  exact Finset.single_le_sum (f := fun j => aligned η t j - aligned η s j)
    (fun j _ => sub_nonneg.mpr (hη.aligned_mono hs j)) (Finset.mem_univ i)

theorem Clocks.clockSum_strict (hη : Clocks η) : StrictMono (clockSum η) := by
  intro u v h
  exact sub_pos.mp ((sub_pos.mpr h).trans_le (hη.clockSum_le h.le (first c)))

theorem Clocks.clockSum_onto (hη : Clocks η) : Function.Surjective (clockSum η) := by
  intro w
  let L := |w-clockSum η 0|
  have hp : 0 ≤ L := abs_nonneg _
  have h₁ : 0 - -L ≤ clockSum η 0 - clockSum η (-L) :=
    hη.clockSum_le (neg_nonpos.mpr hp) (first c)
  have h₂ : L - 0 ≤ clockSum η L - clockSum η 0 := hη.clockSum_le hp (first c)
  have h₃ : -L ≤ w-clockSum η 0 ∧ w-clockSum η 0 ≤ L := abs_le.mp le_rfl
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc ((neg_nonpos.mpr hp).trans hp)
    hη.clockSum_cont.continuousOn (show w ∈ Icc (clockSum η (-L)) (clockSum η L)
      from ⟨by linarith,by linarith⟩)
  exact ⟨t,ht⟩

def Clocks.total (hη : Clocks η) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ hη.clockSum_strict hη.clockSum_onto

def Clocks.physical (hη : Clocks η) (i : Row c) (w : ℝ) :=
  aligned η (hη.total.symm w) i

theorem Clocks.physical_at (hη : Clocks η) (i : Row c) (t : ℝ) :
    hη.physical i (clockSum η t) = aligned η t i :=
  congrArg (fun v => aligned η v i) (hη.total.symm_apply_apply t)

theorem Clocks.slow (hη : Clocks η) (i : Row c) : Slow (hη.physical i) := by
  have hm : StrictMono (hη.physical i) := (hη.aligned_strict i).comp hη.total.symm.strictMono
  refine ⟨hm,LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  rw [NNReal.coe_one,one_mul]
  wlog h : v ≤ u generalizing u v
  · rw [dist_comm,dist_comm u v]
    exact this v u (le_of_not_ge h)
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hm.monotone h)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  have hh := hη.clockSum_le (hη.total.symm.monotone h) i
  change _ ≤ hη.total (hη.total.symm u) - hη.total (hη.total.symm v) at hh
  rwa [hη.total.apply_symm_apply,hη.total.apply_symm_apply] at hh

theorem clockSum_span (η : Arguments c) (ht : t-s ≤ L) :
    clockSum η t - clockSum η s ≤ c.m*(L+breadth c) := by
  rw [clockSum,clockSum,← Finset.sum_sub_distrib]
  have he : (∑ _ : Row c, (L+breadth c)) = c.m*(L+breadth c) := by simp [Row,mul_add]
  rw [← he]
  apply Finset.sum_le_sum
  intro i _
  linarith [(aligned_band η t i).2,(aligned_band η s i).1,(circuit_band η s).1]

theorem Clocks.physical_mem (hη : Clocks η) (i : Row c) (ha : a ≤ circuit η s)
    (hz : t ≤ z) (hu : u ∈ Icc (clockSum η s) (clockSum η t)) :
    hη.physical i u ∈ Icc a z := by
  have hm := (hη.slow i).strict.monotone
  have he := hm hu.1
  have he' := hm hu.2
  rw [hη.physical_at] at he he'
  exact ⟨ha.trans ((aligned_band _ _ _).1.trans he),he'.trans ((aligned_band _ _ _).2.trans hz)⟩

theorem Clocks.physical_inside (hη : Clocks η) (i : Row c) (ha : a ≤ circuit η s)
    (hz : t ≤ z) (hu : u ∈ Ioo (clockSum η s) (clockSum η t)) :
    hη.physical i u ∈ Ioo a z := by
  have he := (hη.slow i).strict hu.1
  have he' := (hη.slow i).strict hu.2
  rw [hη.physical_at] at he he'
  exact ⟨(ha.trans (aligned_band _ _ _).1).trans_lt he,he'.trans_le ((aligned_band _ _ _).2.trans hz)⟩

end CyclicDelay
