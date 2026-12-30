module

public import Delay.SpectralInverse

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Sp

open Module End
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {A B K P Q : E →L[ℂ] E} {x y : E} {μ z : ℂ} {a b r : ℝ}


theorem force_zero (ha : 0 < a) (hb : a < b) {C t : ℝ}
    (h : ∀ n : ℕ, b^n*t ≤ a^n*C) : t ≤ 0 := by
  have hp := ha.trans hb
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha.le hp.le)
    ((div_lt_one hp).mpr hb)).mul_const C
  rw [zero_mul] at hh
  apply ge_of_tendsto hh
  filter_upwards with n
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos hp n),mul_comm t]
  exact h n

theorem Cut.map_slow [CompleteSpace E] (h : Cut A r Q) (k : Cut B r P)
    (hc : PowerCompact A) (L : E → E) {D : ℝ} (hd : 0 ≤ D)
    (hl : ∀ x, ‖L x‖ ≤ D*‖x‖) (he : ∀ x, L (A x) = B (L x))
    (hx : Q x = x) : P (L x) = L x := by
  obtain ⟨a,ha,C,hC,hh⟩ := h.slow hc
  obtain ⟨b,hb,hb'⟩ := exists_between ha.2
  obtain ⟨F,hF,hf⟩ := k.fast (b := b) ⟨ha.1.trans hb,hb'⟩
  let V : E →L[ℂ] E := 1-P
  have hv : P (V (L x)) = 0 := by
    change P (L x - P (L x)) = 0
    rw [map_sub,Sp.idem k.idem,sub_self]
  have hh' (n : ℕ) : L ((A^n) x) = (B^n) (L x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_succ' B,mul_apply_eq_comp,mul_apply_eq_comp,he,ih]
  have hc' : Commute V B := (Commute.one_left _).sub_left k.commute
  have hz : ‖V (L x)‖ ≤ 0 := by
    apply force_zero ha.1 hb (C := F*‖V‖*D*C*‖x‖)
    intro n
    apply (hf n _ hv).trans
    rw [← comm (hc'.pow_right n),← hh']
    have := zero_le_one.trans hF
    calc
      _ ≤ F*(‖V‖*(D*(C*a^n*‖x‖))) := by
        gcongr
        exact (V.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((hl _).trans (mul_le_mul_of_nonneg_left (hh n _ hx) hd)) (norm_nonneg _))
      _ = _ := by ring
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hz)).symm

theorem Cut.map_fast [CompleteSpace E] (h : Cut A r Q) (k : Cut B r P)
    (hc : PowerCompact B) (L : E → E) {D : ℝ} (hd : 0 ≤ D)
    (hl : ∀ x, ‖L x‖ ≤ D*‖x‖) (he : ∀ x, L (A x) = B (L x))
    (hx : Q x = 0) : P (L x) = 0 := by
  obtain ⟨a,ha,C,hC,hh⟩ := k.slow hc
  obtain ⟨b,hb,hb'⟩ := exists_between ha.2
  obtain ⟨F,hF,hf⟩ := h.fast (b := b) ⟨ha.1.trans hb,hb'⟩
  have hh' (n : ℕ) (y : E) : L ((A^n) y) = (B^n) (L y) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_succ' B,mul_apply_eq_comp,mul_apply_eq_comp,he,ih]
  apply norm_le_zero_iff.mp
  apply force_zero ha.1 hb (C := C*‖P‖*D*F*‖x‖)
  intro n
  obtain ⟨y,hy,hy'⟩ := h.backward hx n
  have hi := hf n y hy
  rw [hy'] at hi
  have hg : ‖P (L x)‖ ≤ C*a^n*(‖P‖*(D*‖y‖)) := by
    rw [← hy',hh',comm (k.commute.pow_right n)]
    apply (hh n _ (Sp.idem k.idem _)).trans
    have := ha.1
    gcongr
    exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hl _) (norm_nonneg _))
  have := ha.1
  have := zero_le_one.trans hC
  have := ha.1.trans hb
  calc
    _ ≤ b^n*(C*a^n*(‖P‖*(D*‖y‖))) := by gcongr
    _ = C*a^n*‖P‖*D*(b^n*‖y‖) := by ring
    _ ≤ C*a^n*‖P‖*D*(F*‖x‖) := by gcongr
    _ = _ := by ring

theorem Cut.map [CompleteSpace E] (h : Cut A r Q) (k : Cut B r P)
    (hc : PowerCompact A) (hc' : PowerCompact B) (L : E → E) {D : ℝ} (hd : 0 ≤ D)
    (hl : ∀ x, ‖L x‖ ≤ D*‖x‖) (he : ∀ x, L (A x) = B (L x))
    (hs : ∀ x y, L (x-y) = L x-L y) (x : E) : P (L x) = L (Q x) := by
  have hq : Q (x-Q x) = 0 := by rw [map_sub,Sp.idem h.idem,sub_self]
  have hh := h.map_fast k hc' L hd hl he hq
  rw [hs,map_sub,h.map_slow k hc L hd hl he (Sp.idem h.idem _)] at hh
  exact sub_eq_zero.mp hh

end Sp


end CyclicDelay
