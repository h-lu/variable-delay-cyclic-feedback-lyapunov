module

public import Delay.Clusters

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Variation

/-- A witness for at least k strict changes, in the ordered sample list. -/
structure Zigzag (S : Set (Sample c)) (k : ℕ) (f : ℕ → Sample c) : Prop where
  mem : ∀ i ≤ k, f i ∈ S
  order : ∀ i < k, (f i).loc ≤ (f (i+1)).loc
  opp : ∀ i < k, (f i).value*(f (i+1)).value < 0

theorem Zigzag.le {S : Set (Sample c)} {k p : ℕ} {f : ℕ → Sample c}
    (h : Zigzag S k f) (hc : Colorable p S) : k ≤ p := by
  obtain ⟨ℓ,hℓ⟩ := hc
  have hh (i : ℕ) (hi : i ≤ k) : ℓ (f 0) + i ≤ ℓ (f i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h₁ := h.mem i (by omega)
      have h₂ := h.mem (i+1) hi
      have h₃ := (hℓ.order _ h₁ _ h₂ (h.order _ hi)).lt_of_ne
        (opposite_labels (hℓ.sign _ h₁) (hℓ.sign _ h₂) (h.opp _ hi))
      have := ih (by omega)
      omega
  have he := hh k le_rfl
  have hw := hℓ.width _ (h.mem _ (Nat.zero_le _)) _ (h.mem k le_rfl)
  omega

end Variation

namespace Asymptotic.Batch
open Variation Chain
variable {b : Bounds} {L T P : ℝ} {d : Batch c b L T P}
  {a s u v σ : ℝ} {n i k p : ℕ} {U : ℕ → ℝ}

theorem peak_le (h : Peaks (d.Y 0 n) u v σ (k+1) U 0)
    (hu : circuit (d.η n) v ≤ u)
    (hc : count (untrimmed (d.η n) (aligned (d.η n) v) (d.x n)) ≤ (p:ℕ∞)) :
    k ≤ p := by
  let f (i : ℕ) := entry (d.x n) (first c) (U i)
  have hp (i : ℕ) (hi : i ≤ k) : 0 < phase σ i * (f i).value := by
    have h' := h.positive i (by omega)
    obtain ⟨g,hg,he⟩ := d.head n (U i)
    rw [he,mul_left_comm] at h'
    exact pos_of_mul_pos_right h' ((inv_pos.mpr d.pos).le.trans hg.1)
  suffices Zigzag (untrimmed (d.η n) (aligned (d.η n) v) (d.x n)) k f from
    this.le (count_colorable hc)
  constructor
  · intro i hi
    rw [show f i = _ from rfl,untrimmed_entry,lower_aligned_first,aligned_first]
    have h' := h.inside i (by omega)
    exact ⟨⟨hu.trans h'.1.le,h'.2.le⟩,right_ne_zero_of_mul (hp i hi).ne'⟩
  · intro i hi
    exact loc_le.mpr (Or.inr ⟨rfl,(h.order i (by omega)).le⟩)
  · intro i hi
    have h' := hp (i+1) hi
    rw [phase_step,neg_mul,neg_pos] at h'
    rw [mul_comm]
    exact marked_opposite (phase_abs h.sign i) h' (hp i hi.le)

theorem cluster_le (hs : s ∈ Ioo L T) (hk : 0 < k) (h : Cluster (d.Y 0) k s)
    (ha : 0 < a) (hg : ∀ n t, a ≤ t - circuit (d.η n) t)
    (hc : ∀ n t, t ∈ Icc L T →
      count (untrimmed (d.η n) (aligned (d.η n) t) (d.x n)) ≤ (p:ℕ∞)) :
    k ≤ p+1 := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨v,hv,hv'⟩ := exists_between (lt_min hs.2 (show s < s+a by linarith))
    obtain ⟨n,σ,U,hU⟩ := (h (v-a) v (by linarith [lt_min_iff.mp hv' |>.2]) hv 0 le_rfl).exists
    exact Nat.succ_le_succ (peak_le hU (by linarith [hg n v])
      (hc n v ⟨(hs.1.trans hv).le,(lt_min_iff.mp hv').1.le⟩))

theorem cluster_many (h : ∀ i ≤ c.m, Samples (d.Y i) L T)
    (hi : i < c.m) (hc : Cluster (d.Y i) 1 s) (hs : s < T)
    (j : ℕ) (hl : L < s-((j:ℝ)+1)*breadth c) :
    ∃ t ∈ Ioo L T, ∃ k ≥ j+1, Cluster (d.Y 0) k t := by
  have he : ∃ t ∈ Ioo L T, s-((j:ℝ)+1)*breadth c ≤ t ∧
      ∃ k ≥ j+1, Cluster (d.Y 0) k t := by
    induction j with
    | zero =>
      simp only [Nat.cast_zero,zero_add,one_mul] at hl ⊢
      have ht := circuit_band d.θ s
      exact ⟨_,⟨hl.trans_le ht.1,ht.2.trans_lt hs⟩,ht.1,_,Nat.le_add_right 1 _,
        cluster_rows ⟨by linarith [breadth_pos c],hs⟩ h hi.le one_pos hc⟩
    | succ j ih =>
      rw [Nat.cast_succ] at hl ⊢
      obtain ⟨t,ht,ht',k,hk,hk'⟩ := ih (by linarith [breadth_pos c])
      have hb := circuit_band d.θ t
      have hh : s-((j:ℝ)+1+1)*breadth c ≤ circuit d.θ t := by linarith [hb.1]
      exact ⟨_,⟨hl.trans_le hh,hb.2.trans_lt ht.2⟩,hh,_,
        (show j+1+1 ≤ k+(c.m-0) by have := c.hm; omega),
        cluster_rows ht h (Nat.zero_le _) (by omega) hk'⟩
  obtain ⟨t,ht,_,hh⟩ := he
  exact ⟨t,ht,hh⟩

end Asymptotic.Batch


namespace Asymptotic.Batch
open Variation Chain
variable {b : Bounds} {L T P : ℝ} {d : Batch c b L T P}

/-- Pull a large physical coordinate back to its own aligned parameter
and use the inverse norm estimate of the reduction at this parameter. -/
theorem large (d : Batch c b L T P) {n : ℕ} {u C : ℝ}
    (hu : u ∈ Icc (-2*c.r) 0) (hc : 0 ≤ C) (hx : P*C < ‖d.x n u‖) :
    ∃ i : Row c, ∃ t ∈ Icc (-2*c.r) (breadth c), C < |d.Y i.val n t| := by
  by_contra! hn
  apply hx.not_ge
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg d.pos.le hc)).mpr
  intro i
  obtain ⟨t,ht⟩ := ((d.hη n).alignIso i).surjective u
  change aligned (d.η n) t i = u at ht
  have hb := aligned_band (d.η n) t i
  have hv : t ∈ Icc (-2*c.r) (breadth c) :=
    ⟨by linarith [hb.2,hu.1],by linarith [hb.1,hu.2,(circuit_band (d.η n) t).1]⟩
  have hs : Small c.m (d.y n) (clockSum (d.η n) t) C := fun j hj => hn ⟨j,hj⟩ t hv
  have he := ((d.hy n).norm _ C hc).2 hs i.val i.isLt
  rw [vector_at,alignedVector,ht] at he
  exact he

theorem initial (d : Batch c b L T P)
    (hx : ∀ n : ℕ, ∃ u ∈ Icc (-2*c.r) 0, (n:ℝ) < ‖d.x n u‖) :
    ∃ i < c.m, ∃ s ∈ Icc (-2*c.r) (breadth c), Cluster (d.Y i) 1 s := by
  have hh (n : ℕ) : ∃ i : Row c, ∃ t ∈ Icc (-2*c.r) (breadth c), (n:ℝ)/P < |d.Y i.val n t| := by
    obtain ⟨u,hu,hu'⟩ := hx n
    exact d.large hu (div_nonneg (Nat.cast_nonneg n) d.pos.le)
      (by rwa [mul_div_cancel₀ _ d.pos.ne'])
  obtain ⟨i,hi⟩ := along_exists.mp (Eventually.of_forall hh)
  obtain ⟨t,ht⟩ := along_choice hi
  obtain ⟨s,hs,he⟩ := compact_limit (u := t) isCompact_Icc (ht.mono fun _ h => h.1)
  refine ⟨i.val,i.isLt,s,hs,?_⟩
  intro u v hu hv C hC
  filter_upwards [he.eventually (Ioo_mem_nhds hu hv),ht,along_large (C*P)] with n hn hn' hC'
  have hlt := ((lt_div_iff₀ d.pos).mpr hC').trans hn'.2
  obtain ⟨σ,hσ,hσ'⟩ := orient (d.Y i.val n (t n))
  refine ⟨σ,fun _ => t n,⟨hσ,fun _ _ => hn,fun _ h => by omega,?_⟩,fun _ _ => hlt⟩
  intro j hj
  have hj' : j = 0 := by omega
  simpa only [hj',phase,pow_zero,mul_one,hσ'] using
    (show 0 < σ*d.Y i.val n (t n) by rw [hσ']; exact hC.trans_lt hlt)

end Asymptotic.Batch

end CyclicDelay
