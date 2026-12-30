module

public import Delay.Exact

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Variation

/-- The auxiliary threshold is evaluated at the sample's own time. -/
def barrier (b : Bounds) (ε t : ℝ) : ℝ := ε * Real.exp (4*b.M*t)

variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c}
  {d e : Cut c} {a z t σ ε : ℝ} {i : Row c}

theorem barrier_pos (b : Bounds) (he : 0 < ε) (t : ℝ) : 0 < barrier b ε t :=
  mul_pos he (Real.exp_pos _)

theorem barrier_cont (b : Bounds) (ε : ℝ) : Continuous (barrier b ε) :=
  continuous_const.mul (continuous_const.mul continuous_id).rexp

theorem barrier_mono (b : Bounds) (he : 0 < ε) : Monotone (barrier b ε) := by
  intro u v huv
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left huv (mul_nonneg (by norm_num) b.pos.le))) he.le

theorem tangent_bound (b : Bounds) (he : 0 < ε) (u v : ℝ) :
    barrier b ε u + (v-u)*(4*b.M*barrier b ε u) ≤ barrier b ε v := by
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (4*b.M*(v-u)))
    (barrier_pos b he u).le
  unfold barrier at hh ⊢
  rw [mul_assoc _ _ (Real.exp _),← Real.exp_add, show 4*b.M*u+4*b.M*(v-u) = 4*b.M*v by ring] at hh
  linarith

theorem no_new_sign (h : ExactOn η q b x a z) (he : 0 < ε) (ht : a ≤ t)
    (hσ : |σ| = 1) (hv : σ*x t i = barrier b ε t)
    (hr : σ*drive η x i t ≤ barrier b ε t)
    (hl : i.val ≠ 0 → lag η i t = 0 → σ*x t (previous i) ≤ barrier b ε t) :
    ∀ᶠ v in 𝓝 t, t ≤ v → v ≤ z → |x v i| ≤ barrier b ε v := by
  let W := barrier b ε t
  let C := 4*W/3
  have hw : 0 < W := barrier_pos b he t
  have hC : W < C := by unfold C; linarith
  have hy : 0 < σ*x t i := hv.symm ▸ hw
  have hyl : |x t i| = W := (sign_abs hσ hy).symm.trans hv
  have hl' : ∀ᶠ r in 𝓝 t, i.val ≠ 0 → lag η i r = 0 → σ*x r (previous i) ≤ C := by
    by_cases hgate : i.val ≠ 0 ∧ lag η i t = 0
    · have hc : Continuous (fun u => σ*x u (previous i)) := continuous_const.mul (continuous_coord x _)
      filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
        ((hl hgate.1 hgate.2).trans_lt hC)] with r h'
      exact fun _ _ => h'.le
    · by_cases hi : i.val ≠ 0
      · have hn : lag η i t ≠ 0 := fun h' => hgate ⟨hi,h'⟩
        filter_upwards [(h.clocks.lag_continuous i).continuousAt.eventually_ne hn] with r h'
        exact fun _ h'' => (h' h'').elim
      · exact Eventually.of_forall fun _ h' => (hi h').elim
  have hcoord : ∀ᶠ r in 𝓝 t, |x r i| < C :=
    (continuous_coord x i).abs.continuousAt.eventually_lt continuousAt_const (hyl.trans_lt hC)
  have hdrive : ∀ᶠ r in 𝓝 t, σ*drive η x i r < C :=
    (continuous_const.mul (h.clocks.continuous_drive x i)).continuousAt.eventually_lt
      continuousAt_const (hr.trans_lt hC)
  have hpos : ∀ᶠ v in 𝓝 t, 0 < σ*x v i :=
    continuousAt_const.eventually_lt (continuous_const.mul (continuous_coord x i)).continuousAt hy
  filter_upwards [hpos,eventual_interval (hcoord.and (hdrive.and hl'))] with v hx hg
  intro htv hvz
  rw [uIcc_of_le htv] at hg
  have hinc := h.increment_le ht htv hvz i (σ := σ) (C := 3*b.M*C) (by
    filter_upwards [h.signed_bound i hσ (hw.trans hC).le] with u hu
    intro h'
    exact hu (hg _ h').1.le (hg _ h').2.1.le (hg _ h').2.2)
  rw [← sign_abs hσ hx]
  apply le_trans _ (tangent_bound b he t v)
  have heq : 3*b.M*C = 4*b.M*barrier b ε t := by unfold C W; ring
  rw [heq,hv] at hinc
  linarith only [hinc]

theorem from_neighbor (hd : FeasibleCut η d) (he : 0 < ε)
    (hσ : |σ| = 1) (hv : σ*x (d i) i = barrier b ε (d i))
    (hc : Clocks η)
    (ht : barrier b ε (d i) < σ * drive η x i (d i) ∨
      (i.val ≠ 0 ∧ lag η i (d i) = 0 ∧ barrier b ε (d i) < σ*x (d i) (previous i))) :
    ∃ p, Near (available η d x) (samples η d x (barrier b ε)) (current d x i) p ∧
      0 < p.val * x (d i) i := by
  have hy : 0 < σ*x (d i) i := hv.symm ▸ barrier_pos b he _
  rcases ht with hr|⟨hi,hl,hp⟩
  · have hr' := (barrier_pos _ he _).trans hr
    refine ⟨toRight η d x i, near_right hd ?_, ?_⟩
    · apply lt_of_le_of_lt (barrier_mono b he (sub_nonpos.mp (η.band (sender i) (d i)).2)) _
      rw [sign_abs hσ hr',drive,abs_mul,rowSign_abs,one_mul] at hr
      exact hr
    · rw [right_val]
      exact sign_agree hσ hr' hy
  · obtain ⟨hl',hsi⟩ := hd.singleton hc hi hl
    have hp' := (barrier_pos _ he _).trans hp
    refine ⟨toLeft d x i,near_left hd hi hsi ?_ ?_,?_⟩
    · exact ((sign_abs hσ hy).symm.trans hv).le
    · rw [hl',← sign_abs hσ hp']
      exact hp
    · rw [left_val,hl']
      exact sign_agree hσ hp' hy

theorem barrier_row (h : ExactOn η q b x a z) (he : 0 < ε)
    (hd : FeasibleCut η d) (ht : a ≤ d i) :
    ∃ p : Mark c, ∀ᶠ t in 𝓝 (d i), d i ≤ t → t ≤ z → barrier b ε t < |x t i| →
      Near (available η d x) (samples η d x (barrier b ε)) (current d x i) p ∧
        0 < p.val * x t i := by
  have H (p : Mark c) (hp : Near (available η d x) (samples η d x (barrier b ε))
      (current d x i) p) (hs : 0 < p.val * x (d i) i) :
      ∀ᶠ t in 𝓝 (d i), d i ≤ t → t ≤ z → barrier b ε t < |x t i| →
        Near (available η d x) (samples η d x (barrier b ε)) (current d x i) p ∧
          0 < p.val * x t i := by
    have he' : ∀ᶠ t in 𝓝 (d i), 0 < p.val * x t i :=
      continuousAt_const.eventually_lt (continuous_const.mul (continuous_coord x i)).continuousAt hs
    exact he'.mono fun _ hv _ _ _ => ⟨hp,hv⟩
  rcases lt_trichotomy |x (d i) i| (barrier b ε (d i)) with hl|heq|hr
  · refine ⟨current d x i,?_⟩
    have he' : ∀ᶠ t in 𝓝 (d i), |x t i| < barrier b ε t :=
      (continuous_coord x i).abs.continuousAt.eventually_lt (barrier_cont b ε).continuousAt hl
    exact he'.mono fun _ hv _ _ h' => (hv.asymm h').elim
  · obtain ⟨σ,hσ,hv⟩ := orient (x (d i) i)
    have hv' := hv.trans heq
    by_cases hh : barrier b ε (d i) < σ*drive η x i (d i) ∨
        (i.val ≠ 0 ∧ lag η i (d i) = 0 ∧ barrier b ε (d i) < σ*x (d i) (previous i))
    · obtain ⟨p,hp,hp'⟩ := from_neighbor hd he hσ hv' h.clocks hh
      exact ⟨p,H p hp hp'⟩
    · push Not at hh
      refine ⟨current d x i,?_⟩
      filter_upwards [no_new_sign h he ht hσ hv' hh.1 hh.2] with t ht'
      exact fun h₁ h₂ h₃ => (h₃.not_ge (ht' h₁ h₂)).elim
  · refine ⟨current d x i, H _ (near_current hd hr) ?_⟩
    rw [current_val]
    exact mul_self_pos.mpr (abs_pos.mp ((barrier_pos _ he _).trans hr))

end Variation

end CyclicDelay
