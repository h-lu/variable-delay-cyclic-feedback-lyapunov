module

public import Delay.PulseEmbed

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Prescribe

/-- Values and slopes of the two prescribed components, and the input gain in
the preceding row. -/
structure Frame where
  p : ℝ
  y : ℝ
  dp : ℝ
  dy : ℝ
  B : ℝ

abbrev Wave := ℝ → Frame

def steady (P Y : ℝ) : Frame := ⟨P,Y,0,0,1⟩

structure Sized (M : ℝ) (f : Frame) : Prop where
  p : |f.p| ≤ M
  y : |f.y| ≤ M
  dp : |f.dp| ≤ M
  dy : |f.dy| ≤ M
  B : |f.B| ≤ M

structure Fit (η : Arguments c) (j : Link c) (g κ M : ℝ) (w : Wave) (s : ℝ) : Prop where
  bounds : Sized M (w s)
  gain : 1 ≤ (w s).B
  dp : HasDerivAt (fun t => (w t).p) (w s).dp s
  dy : HasDerivAt (fun t => (w t).y) (w s).dy s
  cp : ContinuousAt (fun t => (w t).dp) s
  cy : ContinuousAt (fun t => (w t).dy) s
  cb : ContinuousAt (fun t => (w t).B) s
  input : |(w s).p| < κ →
    (w s).dp = (w s).B * (w (η.read j.val s)).y + g
  output : Feasible κ (w s).y (w s).p (signedInput η (fun t => (w t).p) s) (w s).dy

variable {η : Arguments c} {j : Link c} {J : Set (Link c)}
  {g κ M s ε P Y : ℝ} {u w : Wave}

theorem Fit.congr (hw : Fit η j g κ M w s)
    (he : ∀ v, |v-s| ≤ c.r → u v = w v) : Fit η j g κ M u s := by
  have hs : u s = w s := he _ (by simpa using c.hr.le)
  have hd (i : Row c) : u (η.read i s) = w (η.read i s) :=
    he _ (abs_le.mpr ⟨(η.band i s).1,(η.band i s).2.trans c.hr.le⟩)
  have heq (f : Frame → ℝ) : (fun v => f (u v)) =ᶠ[𝓝 s] fun v => f (w v) := by
    filter_upwards [Metric.ball_mem_nhds s c.hr] with v hv
    rw [he v (by rw [← Real.dist_eq]; exact le_of_lt (Metric.mem_ball.mp hv))]
  constructor
  · rw [hs]; exact hw.bounds
  · rw [hs]; exact hw.gain
  · rw [hs]; exact hw.dp.congr_of_eventuallyEq (heq Frame.p)
  · rw [hs]; exact hw.dy.congr_of_eventuallyEq (heq Frame.y)
  · exact hw.cp.congr_of_eventuallyEq (heq Frame.dp)
  · exact hw.cy.congr_of_eventuallyEq (heq Frame.dy)
  · exact hw.cb.congr_of_eventuallyEq (heq Frame.B)
  · rw [hs,hd]; exact hw.input
  · simp only [hs,signedInput,hd]
    exact hw.output

structure BlockData (η : Arguments c) (j : Link c) (g κ M P Y t : ℝ) (w : Wave) : Prop where
  rest : ∀ s, 9*c.r ≤ |s-t| → w s = steady P Y
  fit : ∀ s, Fit η j g κ M w s
  event : Event η j (fun s => (w s).p) (fun s => (w s).y) t

def assembled (r : ℝ) (z : ℕ → ℝ) (w : ℕ → Wave) (P Y : ℝ) : Wave := fun t =>
  if h : ∃ n, |t-z n| ≤ 15*r then w h.choose t else steady P Y

theorem assembly_near {r : ℝ} (hr : 0 < r) {z : ℕ → ℝ}
    (hz : ∀ n, z n + 100*r ≤ z (n+1)) (w : ℕ → Wave)
    (P Y : ℝ) (n : ℕ) {t : ℝ} (ht : |t-z n| ≤ 15*r) :
    assembled r z w P Y t = w n t := by
  have hm : Monotone z := monotone_nat_of_le_succ fun m => by linarith [hz m]
  have he : ∃ k, |t-z k| ≤ 15*r := ⟨n,ht⟩
  have hu : he.choose = n := by
    have h' := abs_le.mp he.choose_spec
    have h := abs_le.mp ht
    rcases lt_trichotomy he.choose n with h₁|h₁|h₁
    · have := hm (Nat.succ_le_of_lt h₁)
      linarith [hz he.choose]
    · exact h₁
    · have := hm (Nat.succ_le_of_lt h₁)
      linarith [hz n]
  rw [assembled,dite_eq_left he,hu]

theorem assembly_local {r : ℝ} (hr : 0 < r) {z : ℕ → ℝ}
    (hz : ∀ n, z n + 100*r ≤ z (n+1)) {w : ℕ → Wave}
    (hw : ∀ n s, 9*r ≤ |s-z n| → w n s = steady P Y) (s : ℝ) :
    ∃ n, ∀ v, |v-s| ≤ r → assembled r z w P Y v = w n v := by
  by_cases h : ∃ n, |s-z n| ≤ 12*r
  · obtain ⟨n,hn⟩ := h
    refine ⟨n,fun v hv => assembly_near hr hz _ _ _ n ?_⟩
    rw [abs_le] at hn hv ⊢
    constructor <;> linarith
  · push Not at h
    refine ⟨0,fun v hv => ?_⟩
    have he (n : ℕ) : w n v = steady P Y := by
      apply hw
      by_contra! hh
      have h' := h n
      rw [abs_le] at hv
      rw [abs_lt] at hh
      exact h'.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)
    unfold assembled
    split <;> simp only [he]

theorem graph_failure_of_blocks (hη : Clocks η) (hj : j ∈ J)
    (hε : 0 < ε) (hk : 0 < κ)
    (h : OftenLate fun t => ∃ w, BlockData η j (priorInput J j ε) κ M P Y t w) :
    GraphFailure η J := by
  obtain ⟨z,hz,hsep⟩ := h.select (100*c.r)
  choose w hw using hz
  let W := assembled c.r z w P Y
  have hf (s : ℝ) : Fit η j (priorInput J j ε) κ M W s := by
    obtain ⟨n,hn⟩ := assembly_local c.hr hsep (fun k => (hw k).rest) s
    exact ((hw n).fit s).congr hn
  have hlate : OftenLate (Event η j (fun v => (W v).p) (fun v => (W v).y)) := by
    intro L
    have hsum (n : ℕ) : z 0 + n*(100*c.r) ≤ z n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ]
        linarith [hsep n]
    obtain ⟨n,hn⟩ := exists_nat_gt ((L-z 0)/(100*c.r))
    have hr := c.hr
    refine ⟨z n,by linarith [hsum n,(div_lt_iff₀ (by positivity : 0 < 100*c.r)).mp hn],?_⟩
    have ht : W (z n) = w n (z n) := assembly_near c.hr hsep w P Y n (by
      simp only [sub_self,abs_zero]; positivity)
    have hd (i : Row c) : W (η.read i (z n)) = w n (η.read i (z n)) := by
      apply assembly_near c.hr hsep w P Y n
      rw [abs_le]
      constructor <;> linarith [(η.band i (z n)).1,(η.band i (z n)).2]
    simp only [Event,ht,hd]
    exact (hw n).event
  have hbc (f : Frame → ℝ) (hc : ∀ s, ContinuousAt (fun t => f (W t)) s)
      (hb : ∀ s, |f (W s)| ≤ M) : BC (fun t => f (W t)) :=
    ⟨continuous_iff_continuousAt.mpr hc,M,hb⟩
  exact graph_failure_of_pair hη hj
    (hbc Frame.p (fun t => (hf t).dp.continuousAt) (fun t => (hf t).bounds.p))
    (hbc Frame.y (fun t => (hf t).dy.continuousAt) (fun t => (hf t).bounds.y))
    (hbc Frame.dp (fun t => (hf t).cp) (fun t => (hf t).bounds.dp))
    (hbc Frame.dy (fun t => (hf t).cy) (fun t => (hf t).bounds.dy))
    (fun t => (hf t).dp) (fun t => (hf t).dy)
    (hbc Frame.B (fun t => (hf t).cb) (fun t => (hf t).bounds.B))
    ⟨1,one_pos,fun t => (hf t).gain⟩ hε hk (fun t => (hf t).input)
    (fun t => (hf t).output) hlate

end Prescribe

end CyclicDelay
