module

public import Delay.SplitRadius

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Sp
open Module End
variable {M : ComplexOperator c} {r s : ℝ} {μ z : ℂ} {l : ℕ → ℂ} {p i : ℕ}

variable {X Y : Space c} {A : History c →L[ℝ] History c} {x : History c} {v : ComplexHistory c}


namespace Linked

variable (h : Linked M X Y p r)
include h

theorem high (hm : Complexifies A M) (hc : PowerCompact M)
    (hr : r ≤ s) (hx : x ∈ modulusSpace .generalized M s) : x ∈ X :=
  (h.lead x).mpr ((show Slice A M r from ⟨hm,hc,h.pos⟩).modulus_high hr hx)

theorem low (hm : Complexifies A M) (hc : PowerCompact M)
    (hr : s < r) (hx : x ∈ modulusSpace .generalized M s) : x ∈ Y :=
  (h.slow x).mpr ((show Slice A M r from ⟨hm,hc,h.pos⟩).modulus_low hr hx)

theorem lower (hc : PowerCompact M) (hl : Listing M l)
    (hz : Multiplier M z) (hk : p+1 ≤ finrank ℂ (above M ‖z‖)) : ‖z‖ < r := by
  obtain ⟨j,hj⟩ := (hl.2.2 _ hz).1
  have hh := (above_at hc hl (norm_pos_iff.mpr hz.1) p).mp hk
  have hlt : p < j := lt_of_not_ge fun ht => by
    have : ‖l p‖ ≤ ‖l j‖ := hl.1 ht
    rw [hj] at this
    exact hh.not_ge this
  have hb := (band_at hc hl h.pos j).mpr.mt (by rw [h.rank];omega)
  rwa [hj,not_le] at hb

theorem tail (hm : Complexifies A M) (hc : PowerCompact M)
    {a C : ℝ} (ha : 0 < a)
    (hy : ∀ y ∈ Y, ∀ n : ℕ, ‖(A^n) y‖ ≤ a^n*C*‖y‖)
    (hz : Multiplier M z) (hl : ‖z‖ < r) : ‖z‖ ≤ a := by
  by_contra! ht
  obtain ⟨v,hv⟩ := hz.2.exists_hasEigenvector
  have hh : v ∈ root M z := eigenspace_le_maxGenEigenspace hv.1
  have he : Slice A M ‖z‖ := ⟨hm,hc,norm_pos_iff.mpr hz.1⟩
  have kill (φ : History c) (hφ : φ ∈ modulusSpace .generalized M ‖z‖) : φ = 0 := by
    rw [← he.modulus_high le_rfl hφ]
    exact he.kills ha ht (C := C*‖φ‖) fun n =>
      by rw [← mul_assoc]; exact hy _ (h.low hm hc hl hφ) _
  exact hv.2 (complexHistory_ext (kill _ (modulus_real rfl hh)) (kill _ (modulus_imag rfl hh)))

end Linked

end Sp

end CyclicDelay
