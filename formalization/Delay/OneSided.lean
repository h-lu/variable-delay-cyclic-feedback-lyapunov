module

public import Delay.Index

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c}
  {a z u v s t C σ K L R : ℝ} {i : Row c}

theorem continuous_signed (x : Curve c) (σ : ℝ) (i : Row c) :
    Continuous (fun r => σ * x r i) :=
  continuous_const.mul (continuous_coord x _)

theorem ExactOn.row_ae (h : ExactOn η q b x a z) (i : Row c) :
    ∀ᵐ r, |q.a i r| ≤ b.M ∧ q.b i r ∈ Icc b.β b.M ∧ backCoeff q i r ∈ Icc 0 b.M ∧
      ((i.val ≠ 0 ∧ lag η i r = 0) ∨ backCoeff q i r = 0) := by
  filter_upwards [(h.bounds.1 i).1.2,(h.bounds.1 i).2.2,(h.bounds.backCoeff i).2,
    h.gate.backCoeff i] with r ha hb hd hg
  exact ⟨abs_le.mpr ha,hb,hd,hg⟩

theorem ExactOn.lower_slope (h : ExactOn η q b x a z) (i : Row c)
    (σ : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    ∀ᵐ r, |σ*x r i| ≤ K →
      (i.val ≠ 0 → lag η i r = 0 → -L ≤ σ*x r (previous i)) → -R ≤ σ*drive η x i r →
      -(b.M*(K+L+R)) ≤ σ*rhs q η r (segment x r) i := by
  filter_upwards [h.row_ae i] with r hr
  obtain ⟨ha,hb,hd,hg⟩ := hr
  intro hx hprev hdrive
  have h₁ : -(b.M*K) ≤ q.a i r * (σ*x r i) := by
    apply (abs_le.mp _).1
    rw [abs_mul]
    exact mul_le_mul ha hx (abs_nonneg _) b.pos.le
  have h₂ : -(b.M*L) ≤ backCoeff q i r * (σ*x r (previous i)) := by
    rcases hg with ⟨hi,hg⟩|hg
    · have := mul_bound_pos hd hL (neg_le.mp (hprev hi hg))
      linarith
    · rw [hg,zero_mul]
      exact neg_nonpos.mpr (mul_nonneg b.pos.le hL)
  have h₃ := mul_bound_pos (a := q.b i r) ⟨b.hβ.le.trans hb.1,hb.2⟩ hR (neg_le.mp hdrive)
  rw [rhs_segment]
  linarith only [h₁,h₂,h₃]

/-- A one-sided backward estimate, using the first subsequent nonpositive
point so that the differential bound is needed only on a strict sign region. -/
theorem ExactOn.terminal_zero (h : ExactOn η q b x a z)
    (hau : a ≤ u) (htz : t ≤ z) (hC : 0 ≤ C) (ht : x t i = 0)
    (hd : ∀ᵐ r, r ∈ Ico u t → 0 < σ*x r i → -C ≤ σ*rhs q η r (segment x r) i)
    (hs : s ∈ Icc u t) : σ*x s i ≤ (t-u)*C := by
  rcases le_or_gt (σ*x s i) 0 with hlo|hpos
  · exact hlo.trans (mul_nonneg (sub_nonneg.mpr (hs.1.trans hs.2)) hC)
  have hc := isCompact_Icc (a := s) (b := t) |>.inter_right
    (isClosed_le (continuous_signed x σ i) (continuous_const (y := (0:ℝ))))
  have he : (Icc s t ∩ {r | σ*x r i ≤ 0}).Nonempty :=
    ⟨t,⟨hs.2,le_rfl⟩,by simp [ht]⟩
  obtain ⟨v,⟨hv,hv'⟩,hmin⟩ := hc.exists_isMinOn he continuous_id.continuousOn
  have hinc := h.increment_ge (hau.trans hs.1) hv.1 (hv.2.trans htz) i
    (σ := σ) (C := -C) (by
      filter_upwards [hd,volume.ae_ne v] with r hr hr'
      intro hsr
      have hlt := hsr.2.lt_of_ne hr'
      apply hr ⟨hs.1.trans hsr.1,hlt.trans_le hv.2⟩
      exact lt_of_not_ge fun hle => hlt.not_ge (hmin (a := r)
        ⟨⟨hsr.1,hsr.2.trans hv.2⟩,hle⟩))
  change σ*x v i ≤ 0 at hv'
  have hb := mul_le_mul_of_nonneg_right (sub_le_sub hv.2 hs.1) hC
  linarith

theorem ExactOn.zero_forces (h : ExactOn η q b x a z)
    (hau : a ≤ u) (htz : t ≤ z) (i : Row c) (σ : ℝ)
    (hx : ∀ r ∈ Ioo u t, x r i = 0)
    (hp : ∀ r ∈ Ioo u t, i.val ≠ 0 → lag η i r = 0 → 0 ≤ σ*x r (previous i))
    (hd : ∃ r ∈ Ioo u t, 0 < σ*drive η x i r) : False := by
  have ho := isOpen_Ioo (a := u) (b := t) |>.inter
    (isOpen_lt (continuous_const (y := (0:ℝ))) (continuous_const.mul (h.clocks.continuous_drive x i)
      : Continuous (fun r => σ*drive η x i r)))
  obtain ⟨r,hr,hr'⟩ := hd
  apply (ho.measure_pos volume ⟨r,hr,hr'⟩).ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [h.row_ae i,(ae_restrict_iff' measurableSet_Icc).mp (h.sol.2 i).2] with v hv he
  rintro ⟨hv',hv''⟩
  obtain ⟨_,hb,hc,hg⟩ := hv
  have hder : HasDerivAt (fun r => x r i) 0 v := by
    apply (hasDerivAt_const v (0:ℝ)).congr_of_eventuallyEq
    exact isOpen_Ioo.eventually_mem hv' |>.mono (fun s hs => hx s hs)
  have hh := (he ⟨hau.trans hv'.1.le,hv'.2.le.trans htz⟩).unique hder
  rw [rhs_segment,hx v hv',mul_zero,zero_add] at hh
  have hpred : 0 ≤ backCoeff q i v * (σ*x v (previous i)) := by
    rcases hg with ⟨hi,hg⟩|hg
    · exact mul_nonneg hc.1 (hp v hv' hi hg)
    · rw [hg,zero_mul]
  have hdrive := mul_pos (b.hβ.trans_le hb.1) (show 0 < σ*drive η x i v from hv'')
  linarith only [hdrive,hpred,congrArg (σ * ·) hh]

theorem ExactOn.zero_persists (h : ExactOn η q b x a z) (hau : a ≤ u) (hut : u ≤ t)
    (htz : t ≤ z) (hshort : (t-u)*b.M < 1) (hu : x u i = 0)
    (hn : ∀ v ∈ Icc u t, σ*x v i ≤ 0)
    (hp : ∀ v ∈ Ico u t, i.val ≠ 0 → lag η i v = 0 → 0 ≤ σ*x v (previous i))
    (hd : ∀ v ∈ Ico u t, 0 ≤ σ*drive η x i v) :
    ∀ r ∈ Icc u t, σ*x r i = 0 := by
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hut)
    (continuous_signed x σ i).continuousOn
  let K := -(σ*x v i)
  have hk : 0 ≤ K := neg_nonneg.mpr (hn _ hv)
  have hinc := h.increment_ge hau hv.1 (hv.2.trans htz) i (σ := σ) (C := -(b.M*(K+0+0)))
    (by
      filter_upwards [h.lower_slope (K := K) i σ le_rfl le_rfl,volume.ae_ne t] with r hr hrt
      intro hv'
      have ht : r ∈ Icc u t := ⟨hv'.1,hv'.2.trans hv.2⟩
      have ht' : r ∈ Ico u t := ⟨ht.1,ht.2.lt_of_ne hrt⟩
      apply hr
      · rw [abs_of_nonpos (hn r ht)]
        exact neg_le_neg (hm ht)
      · rw [neg_zero]; exact hp r ht'
      · rw [neg_zero]; exact hd r ht')
  have he : K ≤ 0 := by
    by_contra! hk'
    have hh := mul_lt_mul_of_pos_right
      ((mul_le_mul_of_nonneg_right (sub_le_sub hv.2 le_rfl) b.pos.le).trans_lt hshort) hk'
    rw [hu,mul_zero] at hinc
    unfold K at *
    linarith
  intro r hr
  exact le_antisymm (hn _ hr) ((neg_nonpos.mp he).trans (hm hr))

end CyclicDelay
