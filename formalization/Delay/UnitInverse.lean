module

public import Delay.Zigzag

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Asymptotic
open Variation Chain

variable {p : Parameters} {k : ℕ} {L T : ℝ}

/-- Records at a common final time. The required forward continuation length T
will be fixed independently of the solution. -/
structure UnitCase (c : Cycle) (p : Parameters) (k : ℕ) (L T : ℝ) where
  η : Arguments c
  q : Coeff c
  x : Curve c
  a : ℝ
  reg : Regular p η
  sol : ExactOn η q p.bounds x a T
  early : a ≤ L-breadth c
  cnt : count (atTime η x a) ≤ (k:ℕ∞)
  unit : ActiveBound η x 0 1

variable {d : UnitCase c p k L T}

theorem UnitCase.aligned_le (d : UnitCase c p k L T) (v : ℝ) (hv : v ∈ Icc L T) :
    count (untrimmed d.η (aligned d.η v) d.x) ≤ (k:ℕ∞) := by
  refine (move d.sol (common_feasible _ _) (aligned_feasible _ _)
    (fun i => ?_) (fun _ => le_rfl) (fun i => (aligned_band _ _ i).2.trans hv.2)).le.trans d.cnt
  exact d.early.trans ((sub_le_sub hv.1 le_rfl).trans
    ((circuit_band d.η v).1.trans (aligned_band _ _ i).1))

theorem UnitCase.forward (d : UnitCase c p k L T) (hL : L ≤ 0) (v : ℝ) (hv : v ∈ Icc 0 T) :
    |coord₀ d.x v| ≤ Real.exp (4*p.bounds.M*(T+c.r)) := by
  have ha : d.a ≤ 0 := by linarith [d.early,breadth_pos c]
  have hh := (d.sol.restrict ha (hv.1.trans hv.2) le_rfl).active_forward d.unit hv
  rw [sub_zero,one_mul] at hh
  apply (norm_le_pi_norm (d.x v) (first c)).trans (hh.trans _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (add_le_add hv.2 le_rfl) (by have := p.bounds.pos; positivity))

theorem UnitCase.identity (d : UnitCase c p k L T) (hL : L ≤ -2*c.r) (hT : 0 ≤ T)
    (hi : IdentityClocks d.η) (u : ℝ) (hu : u ∈ Icc (-2*c.r) 0) :
    ‖d.x u‖ ≤ Real.exp (6*p.bounds.M*(2*c.r))*2 := by
  have ha : d.a ≤ u := by linarith [d.early,hu.1,breadth_pos c]
  have hh := (d.sol.restrict le_rfl (ha.trans hu.2) hT).identity_back hi ⟨ha,hu.2⟩
  have hb := p.bounds.pos
  apply hh.trans
  exact mul_le_mul (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by linarith [hu.1]) (by positivity)))
    (by linarith [d.unit.now]) (by positivity) (by positivity)

theorem gap_unit (c : Cycle) (p : Parameters) (k J : ℕ) (T : ℝ)
    (hT : breadth c < T)
    (hL : -(J:ℝ)*p.a < -2*c.r-(((k+1:ℕ):ℝ)+1)*breadth c) :
    ∃ K ≥ (1:ℝ), ∀ d : UnitCase c p k (-(J:ℝ)*p.a) T,
      (∀ t, p.a ≤ t - circuit d.η t) → ∀ u ∈ Icc (-2*c.r) 0, ‖d.x u‖ ≤ K := by
  let L := -(J:ℝ)*p.a
  have hL' : L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by simp) p.ha.le
  have hT' := (breadth_pos c).trans hT
  by_contra! hn
  have hbad (n : ℕ) : ∃ d : UnitCase c p k L T,
      (∀ t, p.a ≤ t - circuit d.η t) ∧ ∃ u ∈ Icc (-2*c.r) 0, (n:ℝ) < ‖d.x u‖ := by
    obtain ⟨d,hg,u,hu,hu'⟩ := hn (n+1) (by simp)
    exact ⟨d,hg,u,hu,by linarith⟩
  choose d hg hx using hbad
  obtain ⟨θ,hθ,hlim,_⟩ := clock_limit (f := fun n => (d n).η) (fun n => (d n).reg)
  obtain ⟨P,hP⟩ := reduction c p.bounds (T-L)
  have he (n : ℕ) := hP.2 (d n).sol ((d n).early.trans (circuit_band _ L).1)
    (hL'.trans hT'.le) le_rfl le_rfl
  choose y hy using he
  let w : Batch c p.bounds L T P :=
    ⟨fun n => (d n).η,θ,fun n => (d n).sol.clocks,hθ.clocks,hlim,fun n => (d n).x,y,hy⟩
  have hs : Samples (w.Y 0) 0 T := by
    intro u v hu hv ht
    have hp := w.pos
    obtain ⟨r,hr,hr'⟩ := exists_between hv
    refine ⟨P*Real.exp (4*p.bounds.M*(T+c.r)),by positivity,Eventually.of_forall fun n =>
      ⟨r,⟨hr,hr'⟩,?_⟩⟩
    obtain ⟨g,hg',he'⟩ := w.head n r
    rw [he',abs_mul,abs_of_pos ((inv_pos.mpr hp).trans_le hg'.1)]
    exact mul_le_mul hg'.2 ((d n).forward hL' _ ⟨hu.trans hr.le,hr'.le.trans ht⟩)
      (abs_nonneg _) hp.le
  have hrows : ∀ i ≤ c.m, Samples (w.Y i) L T :=
    fun i hi => Batch.samples_all hs p.ha (hlim.gap (Eventually.of_forall hg))
      (by linarith [(circuit_band θ T).1]) (J := J) le_rfl hi
  obtain ⟨i,hi,s,hs,hc⟩ := w.initial hx
  obtain ⟨t,ht,j,hj,hj'⟩ := Batch.cluster_many hrows hi hc (hs.2.trans_lt hT) (k+1)
    (hL.trans_le (sub_le_sub hs.1 le_rfl))
  have hh := Batch.cluster_le ht (by omega) hj' p.ha hg (p := k) (fun n => (d n).aligned_le)
  omega

theorem unit_inverse (c : Cycle) (p : Parameters) (k : ℕ) (T : ℝ) (hT : breadth c < T) :
    ∃ L ≤ -2*c.r, ∃ K ≥ (1:ℝ), ∀ d : UnitCase c p k L T,
      ∀ u ∈ Icc (-2*c.r) 0, ‖d.x u‖ ≤ K := by
  obtain ⟨J,hJ⟩ := exists_nat_gt ((2*c.r+(((k+1:ℕ):ℝ)+1)*breadth c)/p.a)
  have hh := (div_lt_iff₀ p.ha).mp hJ
  have hl : -(J:ℝ)*p.a < -2*c.r-(((k+1:ℕ):ℝ)+1)*breadth c := by linarith
  obtain ⟨K,hK,hk⟩ := gap_unit c p k J T hT hl
  have hL : -(J:ℝ)*p.a ≤ -2*c.r := by
    have := breadth_pos c
    linarith [show 0 < (((k+1:ℕ):ℝ)+1)*breadth c by positivity]
  refine ⟨_,hL,max K (Real.exp (6*p.bounds.M*(2*c.r))*2),le_max_of_le_left hK,?_⟩
  intro d u hu
  rcases d.reg.kind with h|h
  · exact le_max_of_le_right (d.identity hL ((breadth_pos c).trans hT).le h u hu)
  · exact le_max_of_le_left (hk d h u hu)

end Asymptotic

end CyclicDelay
