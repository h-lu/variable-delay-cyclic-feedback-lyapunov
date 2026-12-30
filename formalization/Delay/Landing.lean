module

public import Delay.ObserveLimit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation Asymptotic

variable {p : Parameters} {η : Arguments c} {w : Design c p} {ρ s : ℝ}
  {k : ℕ} {d : ℕ → Trial c p} {x : ℕ → Curve c} {y : Curve c}
  {t δ : ℕ → ℝ}

theorem Asymptotic.FromStart.landing (h : FromStart w k d x η y)
    (hρ : 0 < ρ) (hk : k ≤ w.P)
    (ht : Tendsto t along (𝓝 s)) (hs : w.waitEnd ≤ s) (hd : Tendsto δ along (𝓝 0)) :
    ∀ᶠ n in along, Landing w (d n).η ρ (d n).ν (δ n) k (t n) (segment (x n) (t n)) := by
  have hs' := w.wait_pos.trans_le hs
  have he := h.limit.equation (h.starts 0 s le_rfl hs'.le)
  have ht' := h.history ht ((ht.eventually_const_lt hs').mono fun _ hn => hn.le)
  have hm := (move_common he).le.trans h.count0
  have hne := h.nonzero hs'.le
  have hh {j : ℕ} (hj : count (atTime η y s) ≤ (j:ℕ∞)) :
      Test η (w.K/4) 0 j s (segment y s) :=
    w.slack h.limit.reg he (h.count0.trans (ENat.natCast_le_natCast.mpr hk))
      (by unfold Design.waitEnd at hs; linarith [breadth_pos c]) hne hj
  have hn : ∀ᶠ n in along, ∀ ψ : History c,
      ‖ψ-segment (x n) (t n)‖ ≤ δ n*‖segment (x n) (t n)‖ → w.Strict (d n).η ρ k (t n) ψ := by
    apply along_all
    intro ψ
    by_cases hb : ∀ᶠ n in along, ‖ψ n-segment (x n) (t n)‖ ≤ δ n*‖segment (x n) (t n)‖
    · have hz := hd.mul ht'.norm
      rw [zero_mul] at hz
      have hψ := ht'.congr_dist (f₂ := ψ) (squeeze_zero'
        (Eventually.of_forall fun _ => dist_nonneg)
        (hb.mono fun _ hh => by rw [dist_comm,dist_eq_norm]; exact hh) hz)
      exact ((hh hm).persist h.limit.clocks ht hψ hne (by linarith [w.Kpos])
        (by linarith [w.Kpos] : w.K/4 < w.K/2) le_rfl (half_pos hρ)).mono fun _ h' _ => h'
    · exact (along_not.mp hb).mono fun _ h' hv => (h' hv).elim
  rcases hm.lt_or_eq with hl|hl
  · obtain ⟨j,hj,hpj,_⟩ := count_spec (hl.trans (ENat.natCast_lt_top _))
    rw [hj,ENat.natCast_lt_natCast] at hl
    have hp := (hh hj.le).persist h.limit.clocks ht ht' hne (by linarith [w.Kpos])
      (by linarith [w.Kpos] : w.K/4 < w.K/2) le_rfl (half_pos hρ)
    filter_upwards [hn,hp] with n h₁ h₂
    exact ⟨h₁,Or.inl ⟨j,hl,hpj,h₂⟩⟩
  · have flat : Flat η (Envelope.chooseCoeff p.bounds η y) p.bounds y 0 s :=
      ⟨he,h.limit.later h.starts h.active hs'.le,hl.trans_lt (ENat.natCast_lt_top _),
        le_antisymm (h.count0.trans_eq hl.symm) (move_common he).le⟩
    have hsep := separated_limit h.limit.clocks ht ht' h.limit.small hd
      (flat.no_adjacent (by unfold Design.waitEnd at hs; linarith [w.Bpos,breadth_pos c]) le_rfl)
    filter_upwards [hn,hsep] with n h₁ h₂
    exact ⟨h₁,Or.inr h₂⟩

namespace Design
variable (w)

def Lands (ρ : ℝ) (k : ℕ) (ε : ℝ) :=
  ∀ (d : Trial c p) (x : Curve c) (t : ℝ), d.ν ≤ ε → NormalStart w (cost d) k d x →
    t ∈ Icc w.waitEnd w.D → Landing w d.η ρ d.ν ε k t (segment x t)

theorem lands_level (hρ : 0 < ρ) (hk : k ≤ w.P) : ∃ ε > (0:ℝ), w.Lands ρ k ε := by
  by_contra! hn
  have bad (n : ℕ) : ∃ (d : Trial c p) (x : Curve c) (t : ℝ),
      d.ν ≤ small n ∧ NormalStart w (cost d) k d x ∧ t ∈ Icc w.waitEnd w.D ∧
      ¬ Landing w d.η ρ d.ν (small n) k t (segment x t) := by
    simpa only [Lands,not_forall,not_imp,exists_prop] using hn _ (small_pos n)
  choose d x t hν hx ht hb using bad
  have he := tends_small (fun n => (d n).budget) hν
  obtain ⟨η,y,h⟩ := from_start hx (fun n => cost_bound _) (cost_limit he) he
  obtain ⟨s,hs,hs'⟩ := compact_limit (u := t) isCompact_Icc (Eventually.of_forall ht)
  obtain ⟨n,hn⟩ := (h.landing hρ hk hs' hs.1 small_zero).exists
  exact hb n hn

theorem lands (hρ : 0 < ρ) : ∃ ε > (0:ℝ), ∀ k ≤ w.P, w.Lands ρ k ε := by
  apply small_levels _ (fun _ hk => w.lands_level hρ hk)
  intro k _ ε δ _ hd h d x t hn hx ht
  exact (h d x t (hn.trans hd) hx ht).mono hd

end Design

end CyclicDelay
