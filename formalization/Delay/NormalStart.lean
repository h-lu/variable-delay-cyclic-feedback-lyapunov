module

public import Delay.ReturnLimit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation

structure NormalStart {p : Parameters} (w : Design c p) (δ : ℝ) (k : ℕ)
    (d : Trial c p) (x : Curve c) : Prop where
  go : Forward d.run x 0
  unit : ‖segment x 0‖ = 1
  wide : w.Wide d.η δ k 0 (segment x 0)

namespace Asymptotic

variable {p : Parameters} {w : Design c p} {δ : ℕ → ℝ} {k : ℕ}
  {d : ℕ → Trial c p} {x : ℕ → Curve c} {η : Arguments c} {y : Curve c}

abbrev held (x : ℕ → Curve c) (n : ℕ) := holdPast (x n) 0

structure FromStart (w : Design c p) (k : ℕ) (d : ℕ → Trial c p) (x : ℕ → Curve c)
    (η : Arguments c) (y : Curve c) : Prop where
  limit : Limit d (held x) η y
  starts : Starts d (held x) 0
  unit : ‖segment y 0‖ = 1
  wide : w.Wide η 0 k 0 (segment y 0)

theorem from_start (h : ∀ n, NormalStart w (δ n) k (d n) (x n))
    (hδ : ∀ n, 0 ≤ δ n) (ht : Tendsto δ along (𝓝 0))
    (hν : Tendsto (fun n => (d n).ν) along (𝓝 0)) :
    ∃ η y, FromStart w k d x η y := by
  obtain ⟨η,y,hl⟩ := start_limit w.Kpos.le hδ ht (fun n => (h n).go)
    (fun n => (h n).wide.regular) (fun n => (h n).unit) hν
  have hh := hl.path.history.at_point 0
  simp only [holdPast_history _ le_rfl] at hh
  refine ⟨η,y,hl,starts_of_forward (fun n => holdPast_forward (h n).go),
    tendsto_nhds_unique hh.norm (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (h n).unit.symm)),?_⟩
  exact Test.limit hl.clocks tendsto_const_nhds hh ht le_rfl
    (Eventually.of_forall fun n => (h n).wide)

namespace FromStart

variable (h : FromStart w k d x η y)
include h

theorem active : Active η y 0 :=
  Test.live h.wide w.Kpos (norm_pos_iff.mp (by rw [h.unit]; exact one_pos))

theorem count0 : count (atTime η y 0) ≤ (k:ℕ∞) :=
  (untrimmed_eq η y 0).symm.trans_le h.wide.count

theorem history {t : ℕ → ℝ} {s : ℝ} (ht : Tendsto t along (𝓝 s))
    (h₀ : ∀ᶠ n in along, 0 ≤ t n) :
    Tendsto (fun n => segment (x n) (t n)) along (𝓝 (segment y s)) :=
  (h.limit.path.history ht).congr' (h₀.mono fun _ hn => holdPast_history _ hn)

theorem nonzero {s : ℝ} (hs : 0 ≤ s) : segment y s ≠ 0 :=
  (h.limit.later h.starts h.active hs).ne

theorem returns (hp : k ≤ w.P) :
    ∃ s ∈ Icc w.B w.L,
      ∀ᶠ n in along, segment (x n) s ≠ 0 ∧ w.Tight (d n).η (cost (d n)) k s (segment (x n) s) := by
  obtain ⟨s,hs,he⟩ := h.limit.returns w h.starts h.active h.count0 hp
  rw [zero_add,zero_add] at hs
  exact ⟨s,hs,by simpa only [held,holdPast_history _ (w.Bpos.le.trans hs.1)] using he⟩

theorem bridge (ht : Tendsto δ along (𝓝 0)) (L : ℝ) :
    ∀ᶠ n in along, ∀ s ∈ Icc 0 L, δ n ≤ ‖segment (x n) s‖ := by
  apply compact_all isCompact_Icc
  intro s hs t he ht'
  have hh := h.history he (ht'.mono fun _ hn => hn.1)
  exact (ht.eventually_lt hh.norm (norm_pos_iff.mpr (h.nonzero hs.1))).mono fun _ hv => hv.le

end FromStart
end Asymptotic

end CyclicDelay
