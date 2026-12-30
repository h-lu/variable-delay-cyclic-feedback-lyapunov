module

public import Delay.NoArray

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

variable {γ D d : ℝ} {n : ℕ}

def Bad (γ t : ℝ) (φ : History c) :=
  ∃ i, ‖observe f.η t φ i‖ < γ*‖φ‖

def Visits (γ D s : ℝ) (φ : History c) (n : ℕ) : Prop :=
  ∃ v : ℕ → ℝ, (∀ i < n, s+D < v i ∧ f.Bad γ (v i) (f.U (v i) s φ)) ∧
    ∀ i j, i < j → j < n → v i + D ≤ v j

theorem no_bad_zero (γ t : ℝ) : ¬ f.Bad γ t 0 := by
  rintro ⟨i,h⟩
  rw [norm_zero,mul_zero] at h
  exact (norm_nonneg _).not_gt h

theorem bad_sym (hp : PeriodicData f.q f.η d) :
    f.Bad γ (t+d) φ ↔ f.Bad γ t φ := by
  simp only [Bad,hp.observe]

theorem Bad.scale {f : Floquet c} (h : f.Bad γ t φ) {a : ℝ} (ha : a ≠ 0) :
    f.Bad γ t (a • φ) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩
  rw [observe_smul,norm_smul,norm_smul,mul_left_comm γ]
  exact mul_lt_mul_of_pos_left hi (norm_pos_iff.mpr ha)

theorem visits_mono (h : f.Visits γ D s (f.U s t φ) n) (ht : t ≤ s) (hd : 0 < D) :
    f.Visits γ D t φ n := by
  obtain ⟨v,hv,hi⟩ := h
  refine ⟨v,fun i h => ?_,hi⟩
  obtain ⟨h₁,h₂⟩ := hv i h
  rw [f.rep.compose ht (by linarith : s ≤ v i)] at h₂
  exact ⟨by linarith,h₂⟩

theorem Visits.scale {f : Floquet c} (h : f.Visits γ D s φ n) {a : ℝ} (ha : a ≠ 0) :
    f.Visits γ D s (a • φ) n := by
  obtain ⟨v,hv,hi⟩ := h
  refine ⟨v,fun i h => ⟨(hv i h).1,?_⟩,hi⟩
  rw [map_smul]
  exact (hv i h).2.scale ha

theorem Visits.shift {f : Floquet c} (h : f.Visits γ D s φ n)
    (hp : PeriodicData f.q f.η d) (hd : 0 < D) : f.Visits γ D (s+d) φ n := by
  obtain ⟨v,hv,hi⟩ := h
  refine ⟨fun i => v i+d,fun i h => ?_,fun i j h h' => by linarith [hi i j h h']⟩
  obtain ⟨hl,hb⟩ := hv i h
  rw [hp.operator f.bounded f.rep (show s ≤ v i by linarith),f.bad_sym hp]
  exact ⟨by linarith,hb⟩

theorem Visits.prepend {f : Floquet c} (h : f.Visits γ D t (f.U t s φ) n)
    (hd : 0 < D) (hs : s+D < t) (hb : f.Bad γ t (f.U t s φ)) :
    f.Visits γ D s φ (n+1) := by
  obtain ⟨v,hv,hi⟩ := h
  let w : ℕ → ℝ := fun i => Nat.casesOn i t v
  refine ⟨w,?_,?_⟩
  · rintro (_|i) he
    · exact ⟨hs,hb⟩
    obtain ⟨hl,hw⟩ := hv i (Nat.lt_of_succ_lt_succ he)
    rw [f.rep.compose (by linarith : s ≤ t) (by linarith : t ≤ v i)] at hw
    exact ⟨show s+D < v i by linarith,hw⟩
  rintro (i|i) (j|j) hij hj
  · omega
  · exact (hv j (by omega)).1.le
  · omega
  · exact hi i j (by omega) (by omega)

theorem Visits.persist {f : Floquet c} (h : f.Visits γ D s φ n) (hd : 0 < D)
    {z : ℕ → ℝ × History c} (hz : Tendsto z along (𝓝 (s,φ))) :
    ∀ᶠ j in along, f.Visits γ D (z j).1 (z j).2 n := by
  obtain ⟨v,hv,hi⟩ := h
  have hh : ∀ᶠ j in along, ∀ i ∈ Iio n, (z j).1+D < v i ∧
      f.Bad γ (v i) (f.U (v i) (z j).1 (z j).2) := by
    apply (eventually_all_finite (finite_Iio _)).mpr
    intro i h
    obtain ⟨hl,k,hk⟩ := hv i h
    have hu := f.fixed_end hz.fst_nhds hz.snd_nhds (show s < v i by linarith)
    have ho := f.clock.observe_at (tendsto_const_nhds (x := v i)) hu k
    filter_upwards [(hz.fst_nhds.add_const D).eventually_lt_const hl,
      ho.norm.eventually_lt (hu.norm.const_mul γ) hk] with j hj hj'
    exact ⟨hj,k,hj'⟩
  exact hh.mono fun _ hj => ⟨v,hj,hi⟩

end Floquet


end CyclicDelay
