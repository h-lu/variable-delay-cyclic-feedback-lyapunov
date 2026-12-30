module

public import Delay.Alignment

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


def alignedVector (η : Arguments c) (x : Curve c) (t : ℝ) : Row c → ℝ :=
  fun i => x (aligned η t i) i

variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c}
  {a z u s t v K : ℝ} {i : Row c}

theorem Clocks.aligned_vector_cont (hη : Clocks η) (x : Curve c) :
    Continuous (alignedVector η x) :=
  continuous_pi fun i => (continuous_coord x i).comp (hη.aligned_cont i)

theorem Clocks.aligned_intermediate (hη : Clocks η) (hus : u ≤ s)
    (hv : v ∈ Ico (aligned η u i) (aligned η s i)) :
    ∃ w ∈ Ico u s, aligned η w i = v := by
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc hus (hη.aligned_cont i).continuousOn
    (Ico_subset_Icc_self hv)
  exact ⟨w,⟨hw.1,(hη.aligned_strict i).lt_iff_lt.mp (he.trans_lt hv.2)⟩,he⟩

theorem aligned_coord_le (i : Row c) (hk : ‖alignedVector η x t‖ ≤ K) :
    |x (aligned η t i) i| ≤ K := (norm_le_pi_norm (alignedVector η x t) i).trans hk

theorem aligned_drive_le (e : |x (circuit η t) (first c)| ≤ K)
    (hv : ‖alignedVector η x t‖ ≤ K) (i : Row c) :
    |drive η x i (aligned η t i)| ≤ K := by
  rw [drive,abs_mul,rowSign_abs,one_mul]
  by_cases hi : i = lastRow c
  · rw [hi,(successor_last c).1,aligned_last]
    exact e
  · rw [← aligned_succ _ _ hi]; exact aligned_coord_le _ hv

theorem ExactOn.aligned_terminal (h : ExactOn η q b x a z)
    (hau : a ≤ circuit η u) (hsz : s ≤ z)
    (hzero : alignedVector η x s = 0) (hk : 0 ≤ K)
    (hX : ∀ w ∈ Icc u s, ‖alignedVector η x w‖ ≤ K)
    (hU : ∀ w ∈ Ico u s, |x (circuit η w) (first c)| ≤ K)
    (ht : t ∈ Icc u s) (i : Row c) :
    |x (aligned η t i) i| ≤ (aligned η s i - aligned η u i)*(3*b.M*K) := by
  obtain ⟨σ,hσ,he⟩ := orient (x (aligned η t i) i)
  have ha := hau.trans (aligned_band η u i).1
  have hz := (aligned_band η s i).2.trans hsz
  have hm := (h.clocks.aligned_strict i).monotone
  have hp := b.pos
  rw [← he]
  apply h.terminal_zero ha hz (by positivity) (show x (aligned η s i) i = 0 from congrFun hzero i)
    _ ⟨hm ht.1,hm ht.2⟩
  filter_upwards [h.lower_slope (K := K) i σ hk hk] with r hr
  intro hv _
  obtain ⟨w,hw,rfl⟩ := h.clocks.aligned_intermediate (ht.1.trans ht.2) hv
  have hx := hX w (Ico_subset_Icc_self hw)
  have hprev (hi : i.val ≠ 0) (hl : lag η i (aligned η w i) = 0) :
      -K ≤ σ*x (aligned η w i) (previous i) := by
    rw [← ((aligned_feasible η w).singleton h.clocks hi hl).1]
    apply (abs_le.mp _).1
    rw [abs_mul,hσ,one_mul]
    exact aligned_coord_le _ hx
  have hd : -K ≤ σ*drive η x i (aligned η w i) := by
    apply (abs_le.mp _).1
    rw [abs_mul,hσ,one_mul]
    exact aligned_drive_le (hU w hw) hx _
  have hy := hr (by rw [abs_mul,hσ,one_mul]; exact aligned_coord_le _ hx) hprev hd
  linarith only [hy]

/-- A raw-time backward uniqueness estimate. Neither the clocks nor their
inverses need to be absolutely continuous. -/
theorem ExactOn.aligned_backward (h : ExactOn η q b x a z)
    (hau : a ≤ circuit η u) (hsz : s ≤ z)
    (hzero : alignedVector η x s = 0) (hk : 0 ≤ K)
    (hU : ∀ w ∈ Ico u s, |x (circuit η w) (first c)| ≤ K)
    (hlen : ∀ i, (aligned η s i - aligned η u i)*(3*b.M) < 1)
    (ht : t ∈ Icc u s) : ‖alignedVector η x t‖ ≤ K := by
  obtain ⟨v,hv,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩
    (h.clocks.aligned_vector_cont x).norm.continuousOn
  apply (hmax ht).trans
  by_contra! hK
  let C := ‖alignedVector η x v‖
  have hc : 0 < C := hk.trans_lt hK
  apply (lt_irrefl C)
  apply (pi_norm_lt_iff hc).mpr
  intro i
  have hh := h.aligned_terminal hau hsz hzero hc.le
    (fun _ hw => hmax hw) (fun w hw => (hU w hw).trans hK.le) hv i
  rw [← mul_assoc] at hh
  exact hh.trans_lt (mul_lt_of_lt_one_left hc (hlen i))

theorem ExactOn.aligned_excitation (h : ExactOn η q b x a z)
    (ha : a < circuit η s) (hs : s ≤ z)
    (hzero : alignedVector η x s = 0)
    (hn : ∃ᶠ t in 𝓝[<] s, alignedVector η x t ≠ 0) :
    ∃ᶠ t in 𝓝[<] s, x (circuit η t) (first c) ≠ 0 := by
  by_contra hf
  have hz : ∀ᶠ t in 𝓝[<] s, x (circuit η t) (first c) = 0 := by
    simpa only [not_frequently,not_not] using hf
  obtain ⟨w,hw,he⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hz
  have hlen (i : Row c) : ∀ᶠ u in 𝓝 s, (aligned η s i - aligned η u i)*(3*b.M) < 1 :=
    ((continuous_const.sub (h.clocks.aligned_cont i)).mul continuous_const).continuousAt.eventually_lt
      continuousAt_const (by simp)
  have hb := h.clocks.circuit_cont.continuousAt.eventually_const_lt ha
  obtain ⟨u,hu,hu',hb',hl⟩ := (hn.and_eventually
    ((show ∀ᶠ u in 𝓝[<] s, u ∈ Ioo w s from Ioo_mem_nhdsLT hw).and
      ((hb.and (eventually_all.mpr hlen)).filter_mono nhdsWithin_le_nhds))).exists
  apply hu
  apply norm_le_zero_iff.mp
  apply h.aligned_backward hb'.le hs hzero le_rfl _ hl ⟨le_rfl,hu'.2.le⟩
  intro t ht
  rw [he (show t ∈ Ico w s from ⟨hu'.1.le.trans ht.1,ht.2⟩),abs_zero]

end CyclicDelay
