module

public import Delay.Newton

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Sp
open Polynomial Asymptotic

/-- Unbounded separation in the inner limiting argument. -/
def Spaced (t : ℕ → ℕ → ℂ) :=
  ∀ i j, i < j → Tendsto (fun n => ‖t j n-t i n‖) along atTop

variable {t : ℕ → ℕ → ℂ} {p : ℕ → ℂ[X]} {d : ℕ}

theorem Spaced.far (h : Spaced t) (z : ℕ → ℂ) :
    ∀ᶠ i in along, Tendsto (fun n => ‖t i n-z n‖) along atTop := by
  by_cases hh : ∀ i, Tendsto (fun n => ‖t i n-z n‖) along atTop
  · exact Eventually.of_forall hh
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  rw [tendsto_atTop] at hi
  obtain ⟨B,hB⟩ := not_forall.mp hi
  filter_upwards [(eventually_gt_atTop i).filter_mono along_le] with j hj
  apply tendsto_atTop.mpr
  intro C
  filter_upwards [(h i j hj).eventually (eventually_ge_atTop (C+B)),along_not.mp hB] with n hn hn'
  have hl := norm_sub_le_norm_sub_add_norm_sub (t j n) (z n) (t i n)
  rw [norm_sub_rev (z n)] at hl
  linarith

def RegularStep (p : ℕ → ℂ[X]) (x : ℕ → ℂ) :=
  ∃ a : ℕ → ℂ, Tendsto a along (𝓝 1) ∧
    ∀ᶠ n in along, (p n).eval (x n+1) = a n * (p n).eval (x n)

theorem constant_step (hp : ∀ᶠ n in along, (p n).natDegree = 0) (x : ℕ → ℂ) :
    RegularStep p x := by
  refine ⟨fun _ => 1,tendsto_const_nhds,?_⟩
  filter_upwards [hp] with n hn
  obtain ⟨c,hc⟩ := natDegree_eq_zero.mp hn
  rw [← hc,one_mul,eval_C,eval_C]

theorem factor (f : ℂ[X]) (hp : 0 < f.natDegree) (hd : f.natDegree ≤ d+1) :
    ∃ z : ℂ, ∃ q : ℂ[X], f = (X-C z)*q ∧ q.natDegree ≤ d := by
  have hn : f.degree ≠ 0 := by
    intro he
    rw [natDegree,he] at hp
    exact (lt_irrefl _ hp)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root f hn
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hz
  refine ⟨z,q,hq,?_⟩
  have hne : q ≠ 0 := by intro he; simp [hq,he] at hp
  rw [hq,natDegree_mul (X_sub_C_ne_zero _) hne,natDegree_X_sub_C] at hd
  omega

/-- For bounded-degree polynomials depending on n, a root can stay close to
at most one of the widely spaced observation sequences. -/
theorem Spaced.regular (h : Spaced t) (hp : ∀ᶠ n in along, (p n).natDegree ≤ d) :
    ∀ᶠ i in along, RegularStep p (t i) := by
  induction d generalizing p with
  | zero =>
    exact Eventually.of_forall fun _ => constant_step
      (hp.mono fun _ hn => Nat.eq_zero_of_le_zero hn) _
  | succ d ih =>
    by_cases hc : ∀ᶠ n in along, (p n).natDegree = 0
    · exact Eventually.of_forall fun _ => constant_step hc _
    have hf : ∀ᶠ n in along, ∃ z : ℂ, ∃ q : ℂ[X],
        p n = (X-C z)*q ∧ q.natDegree ≤ d :=
      (hp.and (along_not.mp hc)).mono fun n hn => factor _ (Nat.pos_of_ne_zero hn.2) hn.1
    obtain ⟨z,hz⟩ := along_choice hf
    obtain ⟨q,hq⟩ := along_choice hz
    filter_upwards [ih (p := q) (hq.mono fun _ hn => hn.2),h.far z] with i hi he
    obtain ⟨a,ha,hh⟩ := hi
    have hb : Tendsto (fun n => (t i n-z n)⁻¹) along (𝓝 0) :=
      tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp he)
    refine ⟨fun n => (1+(t i n-z n)⁻¹)*a n,by simpa using (hb.const_add 1).mul ha,?_⟩
    filter_upwards [hh,hq,he.eventually (eventually_gt_atTop 0)] with n hn hn' hne
    have hu := norm_pos_iff.mp hne
    rw [hn'.1,eval_mul,eval_mul,eval_sub,eval_sub,eval_X,eval_X,eval_C,eval_C,hn]
    field_simp
    ring

end Sp


end CyclicDelay
