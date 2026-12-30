module

public import Delay.CountScale

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Variation

variable {p : Parameters} {k : ℕ} {a z s t C K L B : ℝ} {x y : Curve c}
  {η : Arguments c} {q : Coeff c} {b : Bounds} {F : Law c}

/-- Uniform inverse control by any upper bound on the active part. -/
structure InverseBound (c : Cycle) (p : Parameters) (k : ℕ) (B K : ℝ) : Prop where
  wait : 2*c.r ≤ B
  one : 1 ≤ K
  estimate : ∀ {η : Arguments c} {q : Coeff c} {x : Curve c} {a t C : ℝ},
    Regular p η → ExactOn η q p.bounds x a t → count (atTime η x a) ≤ (k:ℕ∞) →
    a+B ≤ t → ActiveBound η x t C → ∀ u ∈ Icc (t-2*c.r) t, ‖x u‖ ≤ K*C

theorem Regular.kind_strict (h : Regular p η) :
    IdentityClocks η ∨ ∀ t, circuit η t < t :=
  h.kind.imp_right fun hg t => sub_pos.mp (p.ha.trans_le (hg t))

theorem ActiveBound.congr (hh : ActiveBound η x t C) (he : segment y t = segment x t) :
    ActiveBound η y t C := by
  intro i r hr
  have ht : r ∈ Icc (t-c.r) t :=
    ⟨by linarith [(η.band i t).1,hr.1],hr.2⟩
  rw [← extendHistory_segment y t ht,he,extendHistory_segment x t ht]
  exact hh i r hr

theorem ActiveBound.translate (h : ℝ) (hh : ActiveBound η x (t+h) C) :
    ActiveBound (η.shift h) (shiftCurve x h) t C :=
  fun i r hr => hh i (r+h) ⟨sub_le_iff_le_add.mp hr.1,add_le_add_left hr.2 h⟩

theorem ActiveBound.normalize (hh : ActiveBound η x t C) (hp : 0 < C) :
    ActiveBound η (C⁻¹ • x) t 1 := by
  intro i r hr
  change |C⁻¹*x r i| ≤ 1
  rw [abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
  exact hh i r hr

theorem ExactOn.extend (h : ExactOn η q b x a t) (ht : t ≤ z) :
    ∃ y, ExactOn η q b y a z ∧ ∀ r ∈ Icc a t, segment y r = segment x r := by
  have hl := h.bounds.lawBounds h.clocks.measurable
  obtain ⟨y,he,hy⟩ := hl.exists_forward a (segment x a)
  exact ⟨y,⟨h.clocks,h.bounds,h.gate,hy z (h.sol.1.trans ht)⟩,
    fun r hr => hl.unique (hy r hr.1) (h.sol.restrict le_rfl hr.1 hr.2) he⟩

theorem inverse_bound (c : Cycle) (p : Parameters) (k : ℕ) :
    ∃ B K, InverseBound c p k B K := by
  let T := breadth c + 1
  have hT : breadth c < T := by unfold T; linarith
  obtain ⟨L,hL,K,hK,h⟩ := Asymptotic.unit_inverse c p k T hT
  have hB : 2*c.r ≤ breadth c-L := by linarith [breadth_pos c]
  refine ⟨_,_,hB,hK,?_⟩
  intro η q x a t C hr hx hk ha hh u hu
  have hu' : u ∈ Icc a t := ⟨by linarith [hu.1],hu.2⟩
  rcases ((norm_nonneg _).trans hh.now).eq_or_lt with rfl|hp
  · have he : x u = 0 := by
      by_contra hn
      have h₁ := (hx.restrict hu'.1 hu'.2 le_rfl).active_later hr.kind_strict (active_now hn _)
      exact (inactive_iff.mpr fun i r hr => abs_nonpos_iff.mp (hh i r hr)) h₁
    simp [he]
  obtain ⟨y,hy,he⟩ := hx.extend (le_add_of_nonneg_left ((breadth_pos c).trans hT).le)
  have hy' : ExactOn η q p.bounds y ((a-t)+t) (T+t) := by rwa [sub_add_cancel]
  have hh' : ActiveBound η y (0+t) C := by
    rw [zero_add]
    exact hh.congr (he _ (right_mem_Icc.mpr hx.sol.1))
  let d : Asymptotic.UnitCase c p k L T :=
    ⟨η.shift t,q.shift t,C⁻¹ • shiftCurve y t,a-t,hr.shift t,(hy'.translate t).scale _,
      by linarith,by
        rw [time_scale _ _ _ (inv_pos.mpr hp).ne',time_shift,sub_add_cancel,
          time_congr _ (he _ (left_mem_Icc.mpr hx.sol.1))]
        exact hk, (hh'.translate t).normalize hp⟩
  have hv := h d (u-t) ⟨by linarith [hu.1],by linarith [hu.2]⟩
  change ‖C⁻¹ • y (u-t+t)‖ ≤ K at hv
  rw [sub_add_cancel,← segment_at y u,he _ hu',segment_at,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_comm C] at hv
  exact hv

theorem segment_le_of_bound (hC : 0 ≤ C)
    (h : ∀ u ∈ Icc (t-c.r) t, ‖x u‖ ≤ C) : ‖segment x t‖ ≤ C := by
  apply (ContinuousMap.norm_le _ hC).mpr
  intro θ
  exact h (t+θ.val) ⟨by linarith [θ.property.1],by linarith [θ.property.2]⟩

theorem InverseBound.history (h : InverseBound c p k B K)
    (hr : Regular p η) (hx : ExactOn η q p.bounds x a t) (hk : count (atTime η x a) ≤ (k:ℕ∞))
    (ha : a+B ≤ t) (hh : ActiveBound η x t C) {s : ℝ} (hs : s ∈ Icc (t-c.r) t) :
    ‖segment x s‖ ≤ K*C := by
  apply segment_le_of_bound (mul_nonneg (zero_le_one.trans h.one) ((norm_nonneg _).trans hh.now))
  intro u hu
  exact h.estimate hr hx hk ha hh u ⟨by linarith [hu.1,hs.1],hu.2.trans hs.2⟩

theorem LawBounds.increment (h : LawBounds F K) (hx : Solves F x a z)
    (hb : ∀ s ∈ Icc a z, ‖segment x s‖ ≤ C)
    {u v : ℝ} (hu : u ∈ Icc a z) (hv : v ∈ Icc a z) :
    ‖x u - x v‖ ≤ K*C*|u-v| := by
  have hc := (norm_nonneg _).trans (hb _ hu)
  have hp := mul_nonneg h.pos.le hc
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hp (abs_nonneg _))).mpr
  intro i
  have hl := (hx.rateEq i).bounded_lip hp (by
    filter_upwards [h.growth i] with t ht
    exact fun hh => (ht _).trans (mul_le_mul_of_nonneg_left
      (hb t (Ioo_subset_Icc_self hh)) h.pos.le))
  have he := hl.dist_le_mul u hu v hv
  rw [dist_eq_norm,Real.dist_eq] at he
  exact he

def HistoryLip (φ : History c) (K : ℝ) :=
  ∀ θ ψ : Window c, ‖φ θ - φ ψ‖ ≤ K*|θ.val-ψ.val|

theorem InverseBound.lip (h : InverseBound c p k B K)
    (hr : Regular p η) (hx : ExactOn η q p.bounds x a t) (hk : count (atTime η x a) ≤ (k:ℕ∞))
    (ha : a+B ≤ t) (hh : ActiveBound η x t C) :
    HistoryLip (segment x t) (3*p.bounds.M*(K*C)) := by
  intro θ ψ
  have h₁ : a ≤ t-c.r := by linarith [h.wait,c.hr]
  have h₂ : t-c.r ≤ t := sub_le_self _ c.hr.le
  have hs (w : Window c) : t+w.val ∈ Icc (t-c.r) t :=
    ⟨by linarith [w.property.1],by linarith [w.property.2]⟩
  have he := (hx.bounds.lawBounds hx.clocks.measurable).increment (hx.sol.restrict h₁ h₂ le_rfl)
    (fun _ => h.history hr hx hk ha hh) (hs θ) (hs ψ)
  rw [add_sub_add_left_eq_sub] at he
  exact he

end CyclicDelay
