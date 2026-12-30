module

public import Delay.NormalStart

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation Asymptotic

theorem small_levels {P : ℕ} {T : ℕ → ℝ → Prop}
    (mono : ∀ k ≤ P, ∀ ε δ : ℝ, 0 < δ → δ ≤ ε → T k ε → T k δ)
    (h : ∀ k ≤ P, ∃ ε > (0:ℝ), T k ε) :
    ∃ ε > (0:ℝ), ∀ k ≤ P, T k ε := by
  have hh (k : ℕ) (hk : k ∈ Finset.range (P+1)) :
      ∀ᶠ n in along, T k (small n) := by
    have hp : k ≤ P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    obtain ⟨ε,he,ht⟩ := h k hp
    exact (small_zero.eventually_lt_const he).mono fun n hn => mono k hp _ _ (small_pos n) hn.le ht
  obtain ⟨n,hn⟩ := ((Finset.finite_toSet (Finset.range (P+1))).eventually_all.mpr hh).exists
  exact ⟨_,small_pos n,fun k hk => hn k (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk))⟩

theorem tends_small {δ : ℕ → ℝ} (hd : ∀ n, 0 ≤ δ n) (hle : ∀ n, δ n ≤ small n) :
    Tendsto δ along (𝓝 0) := squeeze_zero hd hle small_zero

namespace Design
variable {p : Parameters} (w : Design c p) {k : ℕ}

def Returns (d : Trial c p) (x : Curve c) (k : ℕ) (a : ℝ) :=
  ∃ s ∈ Icc (a+w.B) (a+w.L), segment x s ≠ 0 ∧ w.Tight d.η (cost d) k s (segment x s)

def Restarts (k : ℕ) (ε : ℝ) :=
  ∀ (d : Trial c p) (δ : ℝ) (x : Curve c), d.ν ≤ ε → 0 ≤ δ → δ ≤ ε →
    NormalStart w δ k d x →
    (∀ s ∈ Icc 0 w.L, ε ≤ ‖segment x s‖) ∧ w.Returns d x k 0

theorem restart_level (hk : k ≤ w.P) : ∃ ε > (0:ℝ), w.Restarts k ε := by
  by_contra! hn
  have hh (n : ℕ) : ∃ (d : Trial c p) (δ : ℝ) (x : Curve c), d.ν ≤ small n ∧
      0 ≤ δ ∧ δ ≤ small n ∧ NormalStart w δ k d x ∧
      ¬((∀ s ∈ Icc 0 w.L, small n ≤ ‖segment x s‖) ∧ w.Returns d x k 0) := by
    simpa only [Restarts,not_forall,not_imp,exists_prop] using hn _ (small_pos n)
  choose d δ x hν hd he hx hbad using hh
  obtain ⟨η,y,hl⟩ := from_start hx hd (tends_small hd he)
    (tends_small (fun n => (d n).budget) hν)
  obtain ⟨s,hs,hh'⟩ := hl.returns hk
  obtain ⟨n,h₁,h₂⟩ := ((hl.bridge small_zero w.L).and hh').exists
  exact hbad n ⟨h₁,s,by rwa [zero_add,zero_add],h₂⟩

theorem restart : ∃ ε > (0:ℝ), ∀ k ≤ w.P, w.Restarts k ε := by
  apply small_levels _ (fun _ hk => w.restart_level hk)
  intro k _ ε δ _ hd h d ρ x hν hρ hρ' hx
  obtain ⟨he,hr⟩ := h d ρ x (hν.trans hd) hρ (hρ'.trans hd) hx
  exact ⟨fun s hs => hd.trans (he s hs),hr⟩

def FromRecord (l ε : ℝ) :=
  ∀ (d : Trial c p) (x : Curve c), d.ν ≤ ε → Forward d.run x (-l) →
    Record (p.rate+1) x 0 l → ‖x 0‖ = 1 → w.Returns d x w.P w.L₀

theorem record_entry : ∃ l > (0:ℝ), ∃ ε > (0:ℝ), w.FromRecord l ε := by
  by_contra! hn
  let l (n : ℕ) := (n:ℝ)+1
  have hl (n) : 0 < l n := by unfold l; positivity
  have ht : Tendsto l along atTop := tendsto_atTop.mpr fun z =>
    (along_large z).mono fun n he => he.le.trans (lt_add_one _).le
  have hh (n : ℕ) : ∃ (d : Trial c p) (x : Curve c), d.ν ≤ small n ∧
      Forward d.run x (-(l n)) ∧ Record (p.rate+1) x 0 (l n) ∧ ‖x 0‖ = 1 ∧
      ¬ w.Returns d x w.P w.L₀ := by
    simpa only [FromRecord,not_forall,not_imp,exists_prop] using hn _ (hl n) _ (small_pos n)
  choose d x hν hf hr he hh' using hh
  obtain ⟨η,y,hlim,hy,hex⟩ := record_limit (rate_plus_pos p).le ht hf hr he
    (tends_small (fun n => (d n).budget) hν)
  have h₀ : ‖y 0‖ = 1 := tendsto_nhds_unique (hlim.path.at_point 0).norm
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he n).symm))
  have hk := w.cap hlim.reg hex hy h₀
  have hs := starts_of_past ht hf 0
  have ha := hlim.later hs (active_now (norm_pos_iff.mp hy.1) _) w.delay.le
  obtain ⟨s,h₁,h₂⟩ := hlim.returns w (hs.after w.delay.le) ha hk le_rfl
  obtain ⟨n,hn⟩ := h₂.exists
  exact hh' n ⟨s,h₁,hn⟩

end Design

end CyclicDelay
