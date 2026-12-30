module

public import Delay.FrameCount

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Envelope

variable {b : Bounds} {σ l r : ℝ}

theorem cap_negative (hσ : |σ| = 1) (hl : σ*l ≤ 0) (hr : σ*r < 0) :
    cap b σ 0 l r < 0 := by
  have he : |l| = -(σ*l) := by rw [← abs_of_nonpos hl,abs_mul,hσ,one_mul]
  have he' : |r| = -(σ*r) := by rw [← abs_of_neg hr,abs_mul,hσ,one_mul]
  rw [cap,width,center,abs_zero,he,he',mid,rad]
  linarith only [mul_neg_of_pos_of_neg b.hβ hr]

end Envelope

variable {p : Parameters} {η : Arguments c} {x : Curve c} {i : Row c}
  {q : Coeff c} {b : Bounds} {a z s t σ : ℝ}

theorem ExactOn.cap_ae (h : ExactOn η q b x a z) (drop : Prop) (i : Row c) (hσ : |σ| = 1) :
    ∀ᵐ v, (drop → backCoeff q i v = 0) →
      σ*rhs q η v (segment x v) i ≤ Envelope.cap b σ (x v i)
        (if drop then 0 else Envelope.left x i v) (drive η x i v) := by
  filter_upwards [(h.bounds.1 i).1.2,(h.bounds.1 i).2.2,(h.bounds.backCoeff i).2] with v ha hb hc
  intro he
  have hh := Envelope.velocity_bound (v := x v i) (l := if drop then 0 else Envelope.left x i v)
    (r := drive η x i v) hσ ha hc hb
  rw [rhs_segment]
  by_cases hd : drop
  · simpa only [he hd,zero_mul] using hh
  · by_cases hi : i.val = 0
    · simpa [backCoeff,hi] using hh
    · simpa [Envelope.left,hi,hd] using hh

/-- Strict crossing on a stored interval. At identity clocks the statement
with no truncation of the predecessor instead detects the predecessor sign. -/
theorem ExactOn.decreasing_near (h : ExactOn η q b x a z) (drop : Prop)
    (hx : x s i = 0) (hσ : |σ| = 1) (hd : σ*drive η x i s < 0)
    (hl : σ*(if drop then 0 else Envelope.left x i s) ≤ 0) :
    ∃ L R, s ∈ Ioo L R ∧ ∀ u v, L < u → u < v → v < R → a ≤ u → v ≤ z →
      (drop → η.read i v ≤ u) → σ*x v i < σ*x u i := by
  let f (r : ℝ) := Envelope.cap b σ (x r i)
    (if drop then 0 else Envelope.left x i r) (drive η x i r)
  have hh : Continuous (fun r => if drop then 0 else Envelope.left x i r) := by
    by_cases he : drop
    · simp only [ite_eq_left he]; exact continuous_const
    · simp only [ite_eq_right he]; exact Envelope.continuous_left x i
  have hv := continuous_coord x i
  have hr := h.clocks.continuous_drive x i
  have hc : Continuous f := by
    unfold f Envelope.cap Envelope.center Envelope.width
    fun_prop
  have hn : f s < 0 := by
    unfold f
    rw [hx]
    exact Envelope.cap_negative hσ hl hd
  obtain ⟨C,hC,hC'⟩ := exists_between hn
  obtain ⟨L,R,hs,hf⟩ :=
    (hc.continuousAt.eventually_lt continuousAt_const hC).exists_Ioo_subset
  refine ⟨L,R,hs,?_⟩
  intro u v hu huv hv ha hz hdrop
  have he := h.increment_le ha huv.le hz i (σ := σ) (C := C) (by
    filter_upwards [h.cap_ae drop i hσ,h.gate.backCoeff i,volume.ae_ne u] with w hw hg hn'
    intro hw'
    apply le_trans _ (show f w ≤ C from
      (show f w < C from hf ⟨hu.trans_le hw'.1,hw'.2.trans_lt hv⟩).le)
    apply hw
    intro h'
    rcases hg with ⟨_,he⟩|hz'
    · have hle := ((h.clocks i).2.monotone hw'.2).trans (hdrop h')
      exact False.elim (hn' (le_antisymm ((lag_zero_read he).symm.trans_le hle) hw'.1))
    · exact hz')
  exact sub_neg.mp (he.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr huv) hC'))

theorem ExactOn.stored_cross (h : ExactOn η q b x a z)
    (hs : s ∈ Icc (η.read i t) t) (ha : a ≤ η.read i t) (hz : t ≤ z)
    (hx : x s i = 0) (hσ : |σ| = 1) (hd : σ*drive η x i s < 0) :
    (η.read i t < s → ∀ᶠ u in 𝓝[<] s, 0 < σ*x u i) ∧
    (s < t → ∀ᶠ v in 𝓝[>] s, σ*x v i < 0) := by
  obtain ⟨L,R,hr,h'⟩ := h.decreasing_near True hx hσ hd (by simp)
  constructor
  · intro he
    filter_upwards [Ioo_mem_nhdsLT (max_lt hr.1 he)] with u hu
    have hl := max_lt_iff.mp hu.1
    have hh := h' u s hl.1 hu.2 hr.2 (ha.trans hl.2.le) (hs.2.trans hz)
      (fun _ => ((h.clocks i).2.monotone hs.2).trans hl.2.le)
    rwa [hx,mul_zero] at hh
  · intro he
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr.2 he)] with v hv
    have hu := lt_min_iff.mp hv.2
    have hh := h' s v hr.1 hv.1 hu.1 (ha.trans hs.1) (hu.2.le.trans hz)
      (fun _ => ((h.clocks i).2.monotone hu.2.le).trans hs.1)
    rwa [hx,mul_zero] at hh

theorem ExactOn.silent_left (h : ExactOn η q b x a z) (ha : a < s) (hz : s ≤ z)
    (hx : x s i = 0) (he : Silent x s i) (hσ : |σ| = 1) (hd : σ*drive η x i s < 0) :
    i.val ≠ 0 ∧ 0 < σ*x s (previous i) := by
  have hp : 0 < σ*Envelope.left x i s := by
    by_contra! hh
    obtain ⟨L,R,hr,h'⟩ := h.decreasing_near False hx hσ hd (by simpa using hh)
    obtain ⟨u,hu,ht⟩ := (he.and (Ioo_mem_nhdsLT (max_lt hr.1 ha))).exists
    have hl := max_lt_iff.mp ht.1
    have hlt := h' u s hl.1 ht.2 hr.2 hl.2.le hz (fun h => h.elim)
    rw [hu,hx] at hlt
    exact (lt_irrefl _) hlt
  by_cases hi : i.val = 0
  · simp [Envelope.left,hi] at hp
  · exact ⟨hi,by simpa only [Envelope.left,ite_eq_right hi] using hp⟩

end CyclicDelay
