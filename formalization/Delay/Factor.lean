module

public import Delay.Reference

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Chain

/-- Bounds for positive continuous changes of scale. -/
structure Factor (V : ℝ) (g : ℝ → ℝ) : Prop where
  one : 1 ≤ V
  cont : Continuous g
  bounds : ∀ r, g r ∈ Icc V⁻¹ V

/-- A positive mass on every interval, with a quantitative lower bound. -/
structure Flux (K : ℝ) (φ : ℝ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  one : 1 ≤ K
  range : InRange f 0 K
  lower : ∀ a b, a < b → φ a b ≤ K * ∫ u in a..b, f u

variable {A : Tri} {n i : ℕ} {φ : ℝ → ℝ → ℝ} {K a z V W L s t : ℝ}
  {x v : Vec} {f g : ℝ → ℝ}

theorem Factor.size (h : Factor V f) : 0 < V := zero_lt_one.trans_le h.one

theorem Factor.pos (h : Factor V f) (t) : 0 < f t := (inv_pos.mpr h.size).trans_le (h.bounds t).1

theorem Factor.mul (h : Factor V f) (h' : Factor W g) :
    Factor (V*W) (fun t => f t*g t) := by
  refine ⟨one_le_mul_of_one_le_of_one_le h.one h'.one,h.cont.mul h'.cont,fun r => ⟨?_,?_⟩⟩
  · rw [mul_inv]
    exact mul_le_mul (h.bounds r).1 (h'.bounds r).1 (inv_nonneg.mpr h'.size.le) (h.pos r).le
  · exact mul_le_mul (h.bounds r).2 (h'.bounds r).2 (h'.pos r).le h.size.le

theorem Factor.inv (h : Factor V f) : Factor V (fun t => (f t)⁻¹) := by
  refine ⟨h.one,h.cont.inv₀ (fun t => (h.pos t).ne'),fun t => ⟨?_,?_⟩⟩
  · exact inv_anti₀ (h.pos _) (h.bounds t).2
  · simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr h.size) (h.bounds t).1

theorem Factor.weaken (h : Factor V f) (he : V ≤ W) : Factor W f := by
  refine ⟨h.one.trans he,h.cont,fun t => ⟨?_,(h.bounds _).2.trans he⟩⟩
  exact (inv_anti₀ h.size he).trans (h.bounds t).1

theorem Factor.div (h : Factor V f) (h' : Factor W g) :
    Factor (V*W) (fun t => f t/g t) := by
  simp only [div_eq_mul_inv]; exact h.mul h'.inv

theorem Factor.bound_mul (h : Factor V f) (s y : ℝ) : |f s*y| ≤ V*|y| := by
  rw [abs_mul,abs_of_pos (h.pos _)]
  exact mul_le_mul_of_nonneg_right (h.bounds s).2 (abs_nonneg _)

theorem Factor.one_le (h : Factor V f) (s : ℝ) : 1 ≤ V*f s := by
  rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ h.size).mp (h.bounds _).1

theorem nonnegative_scale (hf : InRange f 0 K) (hg : Factor V g) :
    InRange (fun t => f t*g t) 0 (K*V) := by
  refine ⟨hf.1.mul hg.cont.aemeasurable,?_⟩
  filter_upwards [hf.2] with t ht
  exact ⟨mul_nonneg ht.1 (hg.pos t).le,
    mul_le_mul ht.2 (hg.bounds t).2 (hg.pos _).le (ht.1.trans ht.2)⟩

theorem Band.flux (hb : Band A n K φ) (hi : i < n) : Flux K φ (A.up i) :=
  ⟨hb.one,hb.up _ hi,hb.lower _ hi⟩

theorem Flux.pos (h : Flux K φ f) : 0 < K := zero_lt_one.trans_le h.one

theorem Flux.mul (h : Flux K φ f) (hg : Factor V g) :
    Flux (K*V) φ (fun t => f t*g t) := by
  have hi := nonnegative_scale h.range hg
  refine ⟨one_le_mul_of_one_le_of_one_le h.one hg.one,hi,?_⟩
  intro s t hst
  rw [mul_assoc,← intervalIntegral.integral_const_mul]
  apply (h.lower _ _ hst).trans
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  apply intervalIntegral.integral_mono_ae hst.le (h.range.integrable _ _)
    ((hi.integrable _ _).const_mul _)
  filter_upwards [h.range.2] with r hr
  rw [mul_left_comm V]
  exact le_mul_of_one_le_right hr.1 (hg.one_le _)

theorem Flux.weaken (h : Flux K φ f) (hk : K ≤ L) : Flux L φ f := by
  refine ⟨h.one.trans hk,⟨h.range.1,?_⟩,?_⟩
  · filter_upwards [h.range.2] with r hr using ⟨hr.1,hr.2.trans hk⟩
  intro a b hab
  exact (h.lower _ _ hab).trans (mul_le_mul_of_nonneg_right hk
    (intervalIntegral.integral_nonneg_of_ae hab.le (h.range.2.mono fun _ hu => hu.1)))

def scale (n : ℕ) (v : Vec) (i : ℕ) (r : ℝ) := if i < n then v i r else 1

theorem Reference.factor (h : Reference A n a z V v) (i : ℕ) : Factor V (scale n v i) := by
  by_cases hi : i < n
  · rw [show scale n v i = v i from funext fun _ => ite_eq_left hi]
    exact ⟨h.one,h.cont _ hi.le,h.bounds _ hi⟩
  · have he : scale n v i = fun _ => 1 := funext fun _ => ite_eq_right hi
    rw [he]
    exact ⟨h.one,continuous_const,fun _ => ⟨inv_le_one_of_one_le₀ h.one,h.one⟩⟩

end Chain

end CyclicDelay
