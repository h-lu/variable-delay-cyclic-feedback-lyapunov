module

public import Delay.Enumerate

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


variable {R : ℕ → ℝ}


def Detects := ∀ r, 0 < r → ∀ φ ∈ modulusSpace .generalized f.baseM r,
  φ ≠ 0 → ¬ Adjacent f.η 0 φ

def Last (R : ℕ → ℝ) (j : ℕ) (δ : ℝ) (φ : History c) :=
  f.Tube (R j) δ φ ∧ ∀ i, i+1 = j → ‖f.cutAt (R i) φ‖ ≤ δ*‖φ‖

theorem Last.scale {f : Floquet c} (h : f.Last R j δ φ) (a : ℝ) : f.Last R j δ (a • φ) := by
  refine ⟨h.1.scale a, fun i hi => ?_⟩
  rw [map_smul,norm_smul,norm_smul,mul_left_comm δ]
  exact mul_le_mul_of_nonneg_left (h.2 i hi) (norm_nonneg _)

theorem band_one (h : Radii f.baseM R) (hh : f.cutAt (R j) φ = φ)
    (h0 : ∀ i, i+1 = j → f.cutAt (R i) φ = 0) :
    φ ∈ modulusSpace .generalized f.baseM (R j) := by
  have hle {μ : ℂ} (hm : HasEigenvalue (f.M 0).toLinearMap μ)
      (hr : R j ≤ ‖μ‖) : ∃ i ≤ j, R i = ‖μ‖ := by
    obtain ⟨i,hi⟩ := h.onto μ ⟨norm_pos_iff.mp ((h.pos j).trans_le hr),hm⟩
    exact ⟨i,le_of_not_gt (fun hji => (h.lt hji).not_ge (hr.trans_eq hi.symm)),hi⟩
  cases j with
  | zero =>
    apply (f.slice (h.pos 0) 0).induct hh (p := fun y =>
      y ∈ modulusSpace .generalized f.baseM (R 0)) (Submodule.zero_mem _)
      (fun _ _ => Submodule.add_mem _)
    rintro _ hr ⟨μ,hm,rfl⟩ y hy
    obtain ⟨i,hi,he⟩ := hle hm hr
    have : i = 0 := by omega
    rwa [← he,this] at hy
  | succ j =>
    have hg (μ : ℂ) (hm : HasEigenvalue (f.M 0).toLinearMap μ) (hr : R (j+1) ≤ ‖μ‖)
        (hl : ‖μ‖ < R j) : ‖μ‖ = R (j+1) := by
      obtain ⟨i,hi,he⟩ := hle hm hr
      have hj : j < i := lt_of_not_ge (fun hij => (he.trans_lt hl).not_ge (h.lt.antitone hij))
      rw [← he,show i = j+1 by omega]
    have he := (f.slice (h.pos _) 0).band (f.slice (h.pos _) 0) hg hh
    have hz : proj (f.M 0) (R j) φ = 0 := h0 _ rfl
    rwa [hz,sub_zero] at he

theorem band_limit (h : Radii f.baseM R) {u : ℕ → History c}
    (hu : ∀ᶠ n in along, ‖u n‖ = 1 ∧ f.Last R j (small n) (u n)) :
    ∃ φ ∈ modulusSpace .generalized f.baseM (R j), φ ≠ 0 ∧ Tendsto u along (𝓝 φ) := by
  obtain ⟨C,_,hc⟩ := f.proj_bound (h.pos j)
  let y (n : ℕ) := f.cutAt (R j) (u n)
  have hy : ∀ᶠ n in along, f.P (R j) 0 (y n) = y n ∧ ‖y n‖ ≤ C := hu.mono
    fun n hn => ⟨f.idem (h.pos j) _ _,by simpa only [hn.1,mul_one] using hc 0 (u n)⟩
  obtain ⟨φ,hφ,ht⟩ := f.high_limit (h.pos j) (s := 0) tendsto_const_nhds
    (Eventually.of_forall fun _ => ⟨le_rfl,f.Tpos.le⟩) hy
  have hv : Tendsto u along (𝓝 φ) := by
    apply ht.congr_dist
    have hd := (small_zero.mul_const (1+Real.exp (-0))).mul ht.norm
    rw [zero_mul,zero_mul] at hd
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hd
    filter_upwards [hu] with n hn
    rw [dist_comm,dist_eq_norm]
    simpa only [f.eval_zero] using hn.2.1 0 le_rfl
  have he : ‖φ‖ = 1 := tendsto_nhds_unique hv.norm
    (tendsto_const_nhds.congr' (hu.mono fun _ hn => hn.1.symm))
  refine ⟨φ,f.band_one h hφ ?_,norm_ne_zero_iff.mp (he ▸ one_ne_zero),hv⟩
  intro i hi
  apply norm_le_zero_iff.mp
  have hd := small_zero.mul hv.norm
  rw [zero_mul] at hd
  exact le_of_tendsto_of_tendsto
    ((f.cutAt (R i)).continuous.continuousAt.tendsto.comp hv).norm hd
    (hu.mono fun _ hn => hn.2.2 _ hi)

theorem margin_band (h : Radii f.baseM R) (hd : f.Detects) (j : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ, φ ≠ 0 → f.Last R j δ φ → Separated f.η f.η δ 0 φ := by
  have hu : ∀ᶠ n in along, ∀ φ, ‖φ‖ = 1 → f.Last R j (small n) φ →
      Separated f.η f.η (small n) 0 φ := by
    apply along_all
    intro x
    by_cases he : ∀ᶠ n in along, ‖x n‖ = 1 ∧ f.Last R j (small n) (x n)
    · obtain ⟨φ,hφ,hn,ht⟩ := f.band_limit h he
      have ha (n : ℕ) : Actual f.η f.η (small n) :=
        fun i => ⟨f.per.measurable i,fun t => by simpa using (small_pos n).le⟩
      exact (separated_limit f.clock tendsto_const_nhds ht small_zero small_zero
        (hd _ (h.pos _) _ hφ hn)).mono fun n hi _ _ => hi _ (ha n)
    exact (along_not.mp he).mono fun _ hn ha hb => (hn ⟨ha,hb⟩).elim
  obtain ⟨n,hn⟩ := hu.exists
  exact ⟨_,small_pos n,fun φ hφ hh => Separated.unscale (inv_ne_zero (norm_ne_zero_iff.mpr hφ))
    (hn _ (norm_unit hφ) (hh.scale _))⟩

end Floquet

end CyclicDelay
