module

public import Delay.DirectSum

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Separation
variable {p : Parameters} {k : Constants} {w : RankBounds}

theorem System.splits (H : System c p k w) :
    Splits p k w H.d H.V H.run H.ξ (L p k w) (rate p k w) := by
  refine ⟨H.U,H.lead,H.slow,H.rep,fun s t ht y hy =>
    H.fast ht ((H.mem_slow H.topLevel).mp hy),?_⟩
  intro n hn s
  exact ⟨H.complement hn (H.lead_full hn s),H.lead_dim hn s,
    fun j hj hle => H.nested hn hj hle s,H.intrinsic hn s,
    fun _ ht => H.transport hn ht,
    H.layer_dim hn s,step_bound _ _,H.independent hn s,H.layer_span hn s,
    fun _ ht => H.layer_bij hn ht,fun _ hx he => ⟨H.layer_value hn hx he,
      H.layer_separation hn hx he⟩⟩

/-- Theorem C. Existence and the assertion for all such choices. -/
theorem splitting (c : Cycle) (p : Parameters) :
    (∃ k w, RankChoices c p k w) ∧
    ∀ k w, RankChoices c p k w → ∃ L α : ℝ, 0 < L ∧ 0 < α ∧
      ∀ d : Data c, Admissible p k.ν₀ d → ∀ V, Ranked p k w d V →
      ∀ q ξ, Permitted p d q ξ → ∀ ℓ, LinearError ℓ d.error →
        Splits p k w d V (LinearSolutions q ξ ℓ) ξ L α := by
  refine ⟨rank_choices c p,fun k w hk =>
    ⟨L p k w,rate p k w,(hk.1.rates w).Lpos,(hk.1.rates w).rate_pos,?_⟩⟩
  intro d hd V hv q ξ hq ℓ he
  obtain ⟨U,hU,_⟩ := hq.linear_operators hd he
  exact (System.mk hk.1 d V q ξ ℓ U hd hv hq he hU).splits


end CyclicDelay
