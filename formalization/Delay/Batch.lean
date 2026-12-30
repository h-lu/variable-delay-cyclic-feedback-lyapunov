module

public import Delay.Flanks

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Asymptotic
open Chain

/-- A uniformly reduced family in the proof of the inverse estimate. -/
structure Batch (c : Cycle) (b : Bounds) (L T P : ℝ) where
  η : ℕ → Arguments c
  θ : Arguments c
  hη : ∀ n, Clocks (η n)
  hθ : Clocks θ
  limit : ClockConvergence η θ
  x : ℕ → Curve c
  y : ℕ → Vec
  hy : ∀ n, Ladder c.m (clockSum (η n) L) (clockSum (η n) T) P
    (massFloor (hη n) b) (vector (hη n) (x n)) (y n)

variable {b : Bounds} {L T P : ℝ} {u v s t C D a : ℝ} {i n : ℕ}

namespace Batch

variable (d : Batch c b L T P)

def Y (i n : ℕ) (t : ℝ) := d.y n i (clockSum (d.η n) t)

include d in
theorem pos : 0 < P := zero_lt_one.trans_le (d.hy 0).one
include d in
theorem ordered : L ≤ T := (d.hη 0).clockSum_strict.le_iff_le.mp (d.hy 0).time

theorem head (n : ℕ) (t : ℝ) :
    ∃ g ∈ Icc P⁻¹ P, d.Y 0 n t = g*coord₀ (d.x n) t := by
  obtain ⟨g,hg,hg'⟩ := (d.hy n).start
  exact ⟨_,hg.bounds _,by rw [Y,hg',vector_head]⟩

theorem loop (n : ℕ) (t : ℝ) :
    ∃ g ∈ Icc P⁻¹ P, d.Y 0 n (circuit (d.η n) t) = g*(c.δ*d.Y c.m n t) := by
  obtain ⟨g,hg,he⟩ := d.head n (circuit (d.η n) t)
  refine ⟨g,hg,he.trans ?_⟩
  rw [Y,(d.hy n).stop,vector_end,← mul_assoc c.δ]
  rcases c.hδ with h|h <;> simp [h,coord₀]

theorem between (hi : i < c.m) (hs : L ≤ s) (hst : s < t) (ht : t ≤ T)
    (hd : 0 < D) (hm : D ≤ massFloor (d.hη n) b (clockSum (d.η n) s) (clockSum (d.η n) t))
    (hc : 0 ≤ C) (hl : |d.Y i n s| ≤ C) (hr : |d.Y i n t| ≤ C) :
    ∃ w ∈ Icc s t, |d.Y (i+1) n w| ≤ (C+C+1)*P/D := by
  obtain ⟨f,hf,he⟩ := (d.hy n).step i hi
  have h := (d.hη n).clockSum_strict
  obtain ⟨w,hw,hg⟩ := hf.between ((d.hy n).cont _ hi) he (h.monotone hs) (h hst)
    (h.monotone ht) hd hm hc hl hr
  obtain ⟨r,rfl⟩ := (d.hη n).clockSum_onto w
  exact ⟨r,⟨h.le_iff_le.mp hw.1,h.le_iff_le.mp hw.2⟩,hg⟩

end Batch

/-- Every fixed open subinterval has a sample bounded along the ultrafilter. -/
def Samples (F : ℕ → ℝ → ℝ) (L T : ℝ) :=
  ∀ u v, L ≤ u → u < v → v ≤ T → ∃ C ≥ (0:ℝ), ∀ᶠ n in along, ∃ w ∈ Ioo u v, |F n w| ≤ C

theorem Samples.join {F : ℕ → ℝ → ℝ} (h : Samples F L a) (h' : Samples F a T) :
    Samples F L T := by
  intro u v hu hv ht
  rcases le_or_gt a u with he|he
  · exact h' u v he hv ht
  obtain ⟨C,hc,hb⟩ := h u (min v a) hu (lt_min hv he) (min_le_right _ _)
  refine ⟨C,hc,?_⟩
  filter_upwards [hb] with n hn
  obtain ⟨r,hr,hh⟩ := hn
  exact ⟨r,⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩,hh⟩

namespace Batch

variable {d : Batch c b L T P}

theorem samples_step (h : Samples (d.Y i) s T) (hs : L ≤ s) (hi : i < c.m) :
    Samples (d.Y (i+1)) s T := by
  intro u v hu hv ht
  obtain ⟨u',h₁,h₂⟩ := exists_between hv
  obtain ⟨v',h₃,h₄⟩ := exists_between h₂
  obtain ⟨A,hA,hA'⟩ := h u u' hu h₁ (h₂.le.trans ht)
  obtain ⟨B,hB,hB'⟩ := h v' v (hu.trans (h₁.trans h₃).le) h₄ ht
  obtain ⟨D,hD,hD'⟩ := d.limit.mass d.hη d.hθ b h₃
  let C := max A B
  have hc : 0 ≤ C := le_max_of_le_left hA
  have hp := d.pos
  refine ⟨(C+C+1)*P/D,by positivity,?_⟩
  filter_upwards [hA',hB',hD'] with n hl hr hm
  obtain ⟨l,hl,hl'⟩ := hl
  obtain ⟨r,hr,hr'⟩ := hr
  obtain ⟨w,hw,hw'⟩ := d.between hi (hs.trans (hu.trans hl.1.le))
    ((hl.2.trans h₃).trans hr.1) (hr.2.le.trans ht)
    hD (hm l r hl.2.le hr.1.le) hc (le_max_of_le_left hl') (le_max_of_le_right hr')
  exact ⟨w,⟨hl.1.trans_le hw.1,hw.2.trans_lt hr.2⟩,hw'⟩

theorem samples_rows (h : Samples (d.Y 0) s T) (hs : L ≤ s) (hi : i ≤ c.m) :
    Samples (d.Y i) s T := by
  induction i with
  | zero => exact h
  | succ i ih => exact samples_step (ih (by omega)) hs hi

theorem samples_loop (h : Samples (d.Y 0) s T) (hs : L ≤ s)
    (he : circuit d.θ s ≤ s-a) (ht : s ≤ circuit d.θ T) :
    Samples (d.Y 0) (s-a) T := by
  apply Samples.join _ h
  intro u v hu hv hv'
  obtain ⟨u',h₁,h₂⟩ := exists_between hv
  obtain ⟨v',h₃,h₄⟩ := exists_between h₂
  obtain ⟨l,hl⟩ := d.hθ.circuitIso.surjective u'
  obtain ⟨r,hr⟩ := d.hθ.circuitIso.surjective v'
  change circuit d.θ l = u' at hl
  change circuit d.θ r = v' at hr
  subst u' v'
  have hm := d.hθ.circuit_strict
  obtain ⟨A,hA,hA'⟩ := samples_rows h hs le_rfl l r
    (hm.le_iff_le.mp (he.trans (hu.trans h₁.le))) (hm.lt_iff_lt.mp h₃)
    (hm.le_iff_le.mp (h₄.le.trans (hv'.trans ht)))
  refine ⟨P*A,mul_nonneg d.pos.le hA,?_⟩
  filter_upwards [hA',(d.limit.loop.at_point l).eventually_const_lt h₁,
    (d.limit.loop.at_point r).eventually_lt_const h₄] with n hn hn' hn''
  obtain ⟨w,hw,hw'⟩ := hn
  have h' := (d.hη n).circuit_strict
  refine ⟨_,⟨hn'.trans (h' hw.1),(h' hw.2).trans hn''⟩,?_⟩
  obtain ⟨g,hg,he'⟩ := d.loop n w
  rw [he',abs_mul,abs_mul,delta_modulus,one_mul,abs_of_pos ((inv_pos.mpr d.pos).trans_le hg.1)]
  exact mul_le_mul hg.2 hw' (abs_nonneg _) d.pos.le

theorem samples_all {J : ℕ} (h : Samples (d.Y 0) 0 T) (ha : 0 < a)
    (he : ∀ t, a ≤ t - circuit d.θ t) (ht : 0 ≤ circuit d.θ T)
    (hj : L ≤ -(J:ℝ)*a) (hi : i ≤ c.m) : Samples (d.Y i) (-(J:ℝ)*a) T := by
  apply samples_rows _ hj hi
  induction J with
  | zero => simpa using h
  | succ j ih =>
    rw [Nat.cast_succ,show -((j:ℝ)+1)*a = -(j:ℝ)*a-a by ring] at hj ⊢
    have hl : L ≤ -(j:ℝ)*a := by linarith
    exact samples_loop (ih hl) hl (by linarith [he (-(j:ℝ)*a)])
      ((mul_nonpos_of_nonpos_of_nonneg (by simp) ha.le).trans ht)

end Batch
end Asymptotic

end CyclicDelay
