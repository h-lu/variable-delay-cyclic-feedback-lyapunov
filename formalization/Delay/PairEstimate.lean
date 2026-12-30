module

public import Delay.OneSided

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c}
  {a z u v s t σ τ K : ℝ} {i : Row c}

theorem active_sender (i : Row c) (hi : (sender i).val ≠ 0) :
    previous (sender i) = i ∧ rowSign i = 1 := by
  have he := receiver_sender i
  rw [receiver,ite_eq_right hi] at he
  have hne : i ≠ lastRow c := by
    rintro rfl
    rw [(successor_last _).1] at hi
    exact hi rfl
  exact ⟨he,(successor_nonlast i hne).2⟩

theorem Clocks.read_mem (hη : Clocks η) (i : Row c) (ht : t ∈ Icc u s) :
    η.read i t ∈ Icc (η.read i u) (η.read i s) :=
  ⟨(hη i).2.monotone ht.1,(hη i).2.monotone ht.2⟩

theorem Clocks.read_mem_open (hη : Clocks η) (i : Row c) (ht : t ∈ Ico u s) :
    η.read i t ∈ Ico (η.read i u) (η.read i s) :=
  ⟨(hη i).2.monotone ht.1,(hη i).2 ht.2⟩

/-- If the delayed row uses a reverse term, its own clock fixes this time.
It therefore reads the leading row inside the first comparison interval. -/
theorem active_time (hη : Clocks η) {k : Row c} (ht : t ∈ Ico (η.read k u) (η.read k s))
    (hg : lag η k t = 0) : t ∈ Ico u s := by
  have he := lag_zero_read hg
  exact ⟨(hη k).2.le_iff_le.mp (ht.1.trans_eq he.symm),
    (hη k).2.lt_iff_lt.mp (he.trans_lt ht.2)⟩

/-- These signs will follow from the absence of alternating triples on a plateau. -/
structure OrderedPair (η : Arguments c) (x : Curve c) (i : Row c) (σ τ t : ℝ) : Prop where
  first : 0 < τ*x (η.read (sender i) t) (sender i) → 0 ≤ σ*x t i
  prior : 0 < σ*x t i ∨ 0 < τ*x (η.read (sender i) t) (sender i) →
    i.val ≠ 0 → lag η i t = 0 → 0 ≤ σ*x t (previous i)

structure PairInterval (η : Arguments c) (q : Coeff c) (b : Bounds) (x : Curve c)
    (i : Row c) (a z u s σ τ : ℝ) : Prop where
  law : ExactOn η q b x a z
  begin : a ≤ η.read (sender i) u
  finish : s ≤ z
  before : u < s
  short : (s-u)*(2*b.M) < 1
  short' : (η.read (sender i) s-η.read (sender i) u)*(2*b.M) < 1
  sign : |σ| = 1
  inputSign : τ = σ*rowSign i
  zero₁ : x s i = 0
  zero₂ : x (η.read (sender i) s) (sender i) = 0
  order : ∀ r ∈ Ico u s, OrderedPair η x i σ τ r
  tail : ∀ v ∈ Ico (η.read (sender i) u) (η.read (sender i) s), τ*drive η x (sender i) v ≤ 0

namespace PairInterval

variable (H : PairInterval η q b x i a z u s σ τ)

include H

theorem start : a ≤ u := H.begin.trans (sub_nonpos.mp (η.band _ _).2)

theorem stop : η.read (sender i) s ≤ z := (sub_nonpos.mp (η.band _ _).2).trans H.finish

theorem first_estimate (hK : 0 ≤ K) (hY : ∀ r ∈ Icc u s, σ*x r i ≤ K)
    (hZ : ∀ r ∈ Icc (η.read (sender i) u) (η.read (sender i) s), -τ*x r (sender i) ≤ K)
    (ht : t ∈ Icc u s) : σ*x t i ≤ (s-u)*(2*b.M*K) := by
  have hp := b.pos
  apply H.law.terminal_zero H.start H.finish (by positivity) H.zero₁ _ ht
  filter_upwards [H.law.lower_slope (K := K) i σ (L := 0) le_rfl hK] with r hr
  intro hu hy
  have he := hZ _ (H.law.clocks.read_mem (sender i) (Ico_subset_Icc_self hu))
  have hdrive : -K ≤ σ*drive η x i r := by
    unfold drive
    rw [H.inputSign] at he
    linarith
  have hprev := (H.order _ hu).prior (.inl hy)
  have hh := hr (by rw [abs_of_pos hy]; exact hY _ (Ico_subset_Icc_self hu))
    (by rw [neg_zero]; exact hprev) hdrive
  linarith only [hh]

theorem second_estimate (hK : 0 ≤ K) (hY : ∀ r ∈ Icc u s, σ*x r i ≤ K)
    (hZ : ∀ r ∈ Icc (η.read (sender i) u) (η.read (sender i) s), -τ*x r (sender i) ≤ K)
    (ht : t ∈ Icc (η.read (sender i) u) (η.read (sender i) s)) :
    -τ*x t (sender i) ≤ (η.read (sender i) s-η.read (sender i) u)*(2*b.M*K) := by
  have hp := b.pos
  apply H.law.terminal_zero H.begin H.stop (by positivity) H.zero₂ _ ht
  filter_upwards [H.law.lower_slope (K := K) (sender i) (-τ) hK (R := 0) le_rfl] with r hr
  intro hu hy
  have hprev (h : (sender i).val ≠ 0) (hg : lag η (sender i) r = 0) :
      -K ≤ -τ * x r (previous (sender i)) := by
    have hv := active_time H.law.clocks hu hg
    obtain ⟨h₁,h₂⟩ := active_sender i h
    rw [h₁,H.inputSign,h₂,mul_one,neg_mul]
    exact neg_le_neg (hY _ (Ico_subset_Icc_self hv))
  have hh := hr (by rw [abs_of_pos hy]; exact hZ _ (Ico_subset_Icc_self hu))
    hprev (by rw [neg_zero,neg_mul]; exact neg_nonneg.mpr (H.tail _ hu))
  linarith only [hh]

theorem weak_signs :
    (∀ r ∈ Icc u s, σ*x r i ≤ 0) ∧
    (∀ r ∈ Icc (η.read (sender i) u) (η.read (sender i) s), 0 ≤ τ*x r (sender i)) := by
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr H.before.le)
    (continuous_signed x σ i).continuousOn
  obtain ⟨v,hv,hmax'⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr ((H.law.clocks _).2 H.before).le)
    (continuous_signed x (-τ) (sender i)).continuousOn
  let K := max (σ*x r i) (-τ*x v (sender i))
  have hy (t) (ht : t ∈ Icc u s) : σ*x t i ≤ K := (hmax ht).trans (le_max_left _ _)
  have hz (t) (ht : t ∈ Icc (η.read (sender i) u) (η.read (sender i) s)) :
      -τ*x t (sender i) ≤ K := (hmax' ht).trans (le_max_right _ _)
  have hK : K ≤ 0 := by
    by_contra! hK'
    have h₁ := H.first_estimate hK'.le hy hz hr
    have h₂ := H.second_estimate hK'.le hy hz hv
    have hy' := mul_lt_mul_of_pos_right H.short hK'
    have hz' := mul_lt_mul_of_pos_right H.short' hK'
    exact (lt_irrefl K) (max_lt (by linarith only [h₁,hy']) (by linarith only [h₂,hz']))
  exact ⟨fun t ht => (hy _ ht).trans hK,fun t ht =>
    neg_nonpos.mp (by rw [← neg_mul]; exact (hz _ ht).trans hK)⟩

theorem predecessor (hr : v ∈ Ico (η.read (sender i) u) (η.read (sender i) s))
    (h : (sender i).val ≠ 0) (hg : lag η (sender i) v = 0) :
    0 ≤ -τ * x v (previous (sender i)) := by
  have hv := active_time H.law.clocks hr hg
  obtain ⟨h₁,h₂⟩ := active_sender i h
  rw [h₁,H.inputSign,h₂,mul_one,neg_mul]
  exact neg_nonneg.mpr (H.weak_signs.1 _ (Ico_subset_Icc_self hv))

theorem strong_second
    (hfreq : ∃ᶠ r in 𝓝[<] (η.read (sender i) s), τ*drive η x (sender i) r < 0)
    (ht : t ∈ Ico (η.read (sender i) u) (η.read (sender i) s)) :
    0 < τ*x t (sender i) := by
  have ht' := Ico_subset_Icc_self ht
  apply (H.weak_signs.2 _ ht').lt_of_ne
  intro he
  have hτ : τ ≠ 0 := abs_pos.mp (by rw [H.inputSign,abs_mul,H.sign,rowSign_abs]; norm_num)
  have ht₀ := (mul_eq_zero.mp he.symm).resolve_left hτ
  have hr (r) (hs : r ∈ Ico t (η.read (sender i) s)) :
      r ∈ Ico (η.read (sender i) u) (η.read (sender i) s) := ⟨ht.1.trans hs.1,hs.2⟩
  have hzero := H.law.zero_persists (H.begin.trans ht.1) ht.2.le H.stop
    (σ := -τ) (by
      have := mul_le_mul_of_nonneg_right (sub_le_sub (le_refl (η.read (sender i) s)) ht.1) b.pos.le
      have := mul_nonneg (sub_nonneg.mpr ht.2.le) b.pos.le
      linarith [H.short']) ht₀
    (fun r hs => by
      rw [neg_mul]
      exact neg_nonpos.mpr (H.weak_signs.2 _ ⟨ht.1.trans hs.1,hs.2⟩))
    (fun _ hs => H.predecessor (hr _ hs))
    (fun _ hs => by rw [neg_mul]; exact neg_nonneg.mpr (H.tail _ (hr _ hs)))
  apply H.law.zero_forces (H.begin.trans ht.1) H.stop (sender i) (-τ)
  · exact fun r hs => (mul_eq_zero.mp (hzero r (Ioo_subset_Icc_self hs))).resolve_left
      (neg_ne_zero.mpr hτ)
  · exact fun r hs => H.predecessor (hr _ (Ioo_subset_Ico_self hs))
  · obtain ⟨r,hv,hs⟩ := (hfreq.and_eventually (Ioo_mem_nhdsLT ht.2)).exists
    exact ⟨r,hs,by rw [neg_mul]; exact neg_pos.mpr hv⟩

theorem impossible
    (hfreq : ∃ᶠ r in 𝓝[<] (η.read (sender i) s), τ*drive η x (sender i) r < 0) : False := by
  have hz (r) (hr : r ∈ Ico u s) := H.strong_second hfreq
    (H.law.clocks.read_mem_open (sender i) hr)
  apply H.law.zero_forces H.start H.finish i σ
  · intro r hr
    have he := Ioo_subset_Ico_self hr
    have hzero := le_antisymm (H.weak_signs.1 _ (Ioo_subset_Icc_self hr))
      ((H.order r he).first (hz _ he))
    exact (mul_eq_zero.mp hzero).resolve_left (abs_pos.mp (H.sign.symm ▸ one_pos))
  · exact fun r hr => (H.order r (Ioo_subset_Ico_self hr)).prior
      (.inr (hz _ (Ioo_subset_Ico_self hr)))
  · obtain ⟨r,h₁,h₂⟩ := exists_between H.before
    refine ⟨r,⟨h₁,h₂⟩,?_⟩
    rw [drive,← mul_assoc,← H.inputSign]
    exact hz _ ⟨h₁.le,h₂⟩

end PairInterval

theorem Clocks.left_limit (hη : Clocks η) (i : Row c) (s : ℝ) :
    Tendsto (η.read i) (𝓝[<] s) (𝓝[<] (η.read i s)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(hη i).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    Eventually.mono self_mem_nhdsWithin fun _ ht => (hη i).2 ht⟩

theorem ExactOn.pair_contradiction (h : ExactOn η q b x a z)
    (ha : a < η.read (sender i) s) (hz : s ≤ z) (hσ : |σ| = 1) (hτ : τ = σ*rowSign i)
    (h₁ : x s i = 0) (h₂ : x (η.read (sender i) s) (sender i) = 0)
    (ho : ∀ᶠ u in 𝓝[<] s, OrderedPair η x i σ τ u)
    (ht : ∀ᶠ r in 𝓝[<] (η.read (sender i) s), τ*drive η x (sender i) r ≤ 0)
    (hf : ∃ᶠ r in 𝓝[<] (η.read (sender i) s), τ*drive η x (sender i) r < 0) : False := by
  obtain ⟨u₀,hu₀,ho'⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp ho
  obtain ⟨v₀,hv₀,ht'⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp ht
  have hc : ∀ᶠ u in 𝓝 s, (s-u)*(2*b.M) < 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).continuousAt.eventually_lt
      continuousAt_const (by simp)
  have hd : ∀ᶠ u in 𝓝 s, (η.read (sender i) s-η.read (sender i) u)*(2*b.M) < 1 :=
    ((continuous_const.sub (h.clocks _).1).mul continuous_const).continuousAt.eventually_lt
      continuousAt_const (by simp)
  have hl := (h.clocks (sender i)).1.continuousAt (x := s) |>.tendsto
  obtain ⟨u,husu,hc',hd',hu,hv,hu'⟩ := (hc.and (hd.and ((hl.eventually_const_lt ha).and
    ((hl.eventually_const_lt hv₀).and (eventually_gt_nhds hu₀))))).exists_lt
  have H : PairInterval η q b x i a z u s σ τ :=
    ⟨h,hu.le,hz,husu,hc',hd',hσ,hτ,h₁,h₂,
      fun _ hr => ho' (Ico_subset_Ico hu'.le le_rfl hr),
      fun _ hr => ht' (Ico_subset_Ico hv.le le_rfl hr)⟩
  exact H.impossible hf

end CyclicDelay
