module

public import Delay.Peaks

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Asymptotic
open Chain

variable {b : Bounds} {L T P : ℝ} {u v s t C D σ : ℝ} {i n k : ℕ}

namespace Batch
variable (d : Batch c b L T P)

/-- From an increment on any gap, with the same threshold for all gaps. -/
theorem high (hi : i < c.m) (hu : L ≤ u) (hv : v ≤ T) (huv : u < v)
    (hσ : |σ| = 1) (hc : 0 ≤ C)
    (hh : 2*P*(c.m*(T-L+breadth c))*C+1 ≤ σ*(d.Y i n v - d.Y i n u)) :
    ∃ w ∈ Ioo u v, 0 < σ*d.Y (i+1) n w ∧ C < |d.Y (i+1) n w| := by
  have hp := d.pos
  have ht := sub_nonneg.mpr d.ordered
  have hb := breadth_pos c
  have hm := (d.hη n).clockSum_strict
  obtain ⟨f,hf,he⟩ := (d.hy n).step i hi
  obtain ⟨w,hw,hw',hL⟩ := hf.sample he (hm.monotone hu) (hm huv) (hm.monotone hv)
    (by positivity : 0 < 2*P*(c.m*(T-L+breadth c))*C+1) hh
  obtain ⟨r,rfl⟩ := (d.hη n).clockSum_onto w
  refine ⟨r,⟨hm.lt_iff_lt.mp hw.1,hm.lt_iff_lt.mp hw.2⟩,hw',?_⟩
  rw [Y,← sign_abs hσ hw']
  by_contra! hn
  have he' := clockSum_span (d.η n) (sub_le_sub hv hu)
  have hl := mul_le_mul (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 2*P))
    hn hw'.le (by positivity)
  linarith only [hl,hL]

variable {d}

theorem cluster_step (hi : i < c.m) (hk : 0 < k) (hs : s ∈ Ioo L T)
    (h : Samples (d.Y i) L T) (hc : Cluster (d.Y i) k s) :
    Cluster (d.Y (i+1)) (k+1) s := by
  intro u v hu hv C hC
  obtain ⟨l,hl,hl'⟩ := exists_between (max_lt hu hs.1)
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hv hs.2)
  obtain ⟨A,hA,hA'⟩ := h _ _ (le_max_right _ _) hl (hl'.trans hs.2).le
  obtain ⟨B,hB,hB'⟩ := h _ _ (hs.1.trans hr).le hr' (min_le_right _ _)
  have hp := d.pos
  have ht := sub_nonneg.mpr d.ordered
  have hb := breadth_pos c
  let D := 2*P*(c.m*(T-L+breadth c))*C+1
  have hD : 0 < D := by unfold D; positivity
  have he : 0 ≤ max A B := le_max_of_le_left hA
  filter_upwards [hA',hB',hc l r hl' hr (max A B + D) (add_nonneg he hD.le)]
    with n hn hn' h₁
  obtain ⟨a,ha,ha'⟩ := hn
  obtain ⟨z,hz,hz'⟩ := hn'
  obtain ⟨τ,S,hS⟩ := h₁
  have hl₁ := max_lt_iff.mp ha.1
  have hr₁ := lt_min_iff.mp hz.2
  obtain ⟨U,hU⟩ := (hS.enlarge ha.2.le hz.1.le).gain (g := d.Y (i+1) n) hk he
    (le_max_of_le_left ha') (le_max_of_le_right hz') (C := C) (fun j _ _ _ ha hs hz =>
      d.high hi (hl₁.2.le.trans ha) (hz.trans hr₁.2.le) hs (phase_abs hS.sign j) hC)
  exact ⟨τ,U,hU.enlarge hl₁.1.le hr₁.1.le⟩

theorem cluster_loop (hc : Cluster (d.Y c.m) k s) :
    Cluster (d.Y 0) k (circuit d.θ s) := by
  intro u v hu hv C hC
  obtain ⟨u',hu',hu''⟩ := exists_between hu
  obtain ⟨v',hv',hv''⟩ := exists_between hv
  obtain ⟨l,hl⟩ := d.hθ.circuitIso.surjective u'
  obtain ⟨r,hr⟩ := d.hθ.circuitIso.surjective v'
  change circuit d.θ l = u' at hl
  change circuit d.θ r = v' at hr
  subst u' v'
  have hm := d.hθ.circuit_strict
  filter_upwards [hc l r (hm.lt_iff_lt.mp hu'') (hm.lt_iff_lt.mp hv') (P*C)
    (mul_nonneg d.pos.le hC),(d.limit.loop.at_point l).eventually_const_lt hu',
    (d.limit.loop.at_point r).eventually_lt_const hv''] with n hn h₁ h₂
  obtain ⟨τ,U,hU⟩ := hn
  have he (i : ℕ) (hi : i < k) :
      C < (phase τ i*c.δ)*d.Y 0 n (circuit (d.η n) (U i)) := by
    obtain ⟨g,hg,he'⟩ := d.loop n (U i)
    rw [he',show phase τ i*c.δ*(g*(c.δ*d.Y c.m n (U i))) =
      g*(phase τ i*d.Y c.m n (U i)) by rcases c.hδ with h|h <;> rw [h] <;> ring,hU.abs hi]
    exact ((lt_inv_mul_iff₀ d.pos).mpr (hU.high i hi)).trans_le
      (mul_le_mul_of_nonneg_right hg.1 (abs_nonneg _))
  have ht := hU.transfer (g := d.Y 0 n) (d.hη n).circuit_strict (delta_modulus c)
    (fun i hi => hC.trans_lt (he i hi))
  refine ⟨_,_,Peaks.enlarge (T := circuit (d.η n) ∘ U) (σ := τ*c.δ) ⟨ht,?_⟩ h₁.le h₂.le⟩
  intro i hi
  rw [← ht.abs hi,phase_scale]
  exact he i hi

theorem cluster_rows (hs : s ∈ Ioo L T) (h : ∀ i ≤ c.m, Samples (d.Y i) L T)
    (hi : i ≤ c.m) (hk : 0 < k) (hc : Cluster (d.Y i) k s) :
    Cluster (d.Y 0) (k+(c.m-i)) (circuit d.θ s) := by
  induction hi using Nat.decreasingInduction generalizing k with
  | self => simpa using cluster_loop hc
  | of_succ i hi ih =>
    have h' := ih (Nat.succ_pos _) (cluster_step hi hk hs (h _ hi.le) hc)
    rwa [show k+1+(c.m-(i+1)) = k+(c.m-i) by omega] at h'

end Batch
end Asymptotic

end CyclicDelay
