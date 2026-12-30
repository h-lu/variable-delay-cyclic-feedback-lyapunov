module

public import Delay.Ladder

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


namespace Chain

def asRow (c : Cycle) (j : ℕ) : Row c :=
  if hj : j < c.m then ⟨j,hj⟩ else first c

theorem asRow_val (i : Row c) : asRow c i.val = i := by rw [asRow,dite_eq_left i.isLt]

variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c} {a z s t K : ℝ}
  {g f : ℝ → ℝ}

def massFloor (hη : Clocks η) (b : Bounds) (u v : ℝ) :=
  Finset.univ.inf' ⟨first c,Finset.mem_univ _⟩
    (fun i => (hη.physical i v-hη.physical i u)*b.β)

theorem massFloor_pos (hη : Clocks η) (b : Bounds) (hs : s < t) : 0 < massFloor hη b s t :=
  (Finset.lt_inf'_iff _).mpr fun i _ => mul_pos (sub_pos.mpr ((hη.slow i).strict hs)) b.hβ

theorem massFloor_le (hη : Clocks η) (b : Bounds) (s t : ℝ) (i : Row c) :
    massFloor hη b s t ≤ (hη.physical i t-hη.physical i s)*b.β :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem scaled_range (hg : Slow g) (hf : InRange f 0 K) :
    InRange (scaleRate g f) 0 K := by
  refine ⟨hg.measurable_rate hf.1,?_⟩
  filter_upwards [hg.bounds hf] with t ht
  have hk : 0 ≤ K := by
    obtain ⟨_,ha,hb⟩ := hf.2.exists
    exact ha.trans hb
  rw [mul_zero] at ht
  exact ⟨ht.1,ht.2.trans (mul_le_of_le_one_left hk (hg.speed t).2)⟩

theorem scaled_diag (hg : Slow g) (hf : InRange f (-K) K) :
    InRange (scaleRate g f) (-K) K := by
  refine ⟨hg.measurable_rate hf.1,?_⟩
  have hk : 0 ≤ K := by
    obtain ⟨_,ha,hb⟩ := hf.2.exists
    linarith
  filter_upwards [hg.bounds hf] with t ht
  have he := mul_le_of_le_one_left hk (hg.speed t).2
  rw [mul_neg] at ht
  exact ⟨(neg_le_neg he).trans ht.1,ht.2.trans he⟩

def matrix (hη : Clocks η) (q : Coeff c) : Tri where
  diag i := scaleRate (hη.physical (asRow c i)) (q.a (asRow c i))
  back i := scaleRate (hη.physical (asRow c i)) (backCoeff q (asRow c i))
  up i := scaleRate (hη.physical (asRow c i)) (q.b (asRow c i))

theorem matrix_upper (hη : Clocks η) (hb : BoundedBy q b) (i : ℕ) :
    InRange ((matrix hη q).up i) 0 b.M :=
  scaled_range (hη.slow _) ⟨(hb.1 _).2.1,
    (hb.1 _).2.2.mono fun _ h => ⟨b.hβ.le.trans h.1,h.2⟩⟩

theorem matrix_band (hη : Clocks η) (hb : BoundedBy q b) :
    Band (matrix hη q) c.m b.M (massFloor hη b) := by
  refine ⟨b.hM,?_,fun i _ => scaled_diag (hη.slow _) (hb.1 _).1,
    fun i _ => scaled_range (hη.slow _) (hb.backCoeff _),fun i _ => matrix_upper hη hb i,
    fun _ _ => massFloor_pos hη b,?_⟩
  · have he : asRow c 0 = first c := asRow_val (first c)
    exact Eventually.of_forall fun t => by simp [matrix,scaleRate,he,backCoeff,first]
  intro i _ u v huv
  let j := asRow c i
  have hh := hη.slow j
  have hm := intervalIntegral.integral_mono_ae huv.le
    ((hh.mass_integrable _ _).mul_const b.β) ((matrix_upper hη hb i).integrable _ _)
    ((hh.bounds (hb.1 j).2).mono fun _ h => h.1)
  rw [intervalIntegral.integral_mul_const,hh.mass] at hm
  have he := (massFloor_le hη b u v j).trans hm
  exact he.trans (le_mul_of_one_le_left ((massFloor_pos hη b huv).le.trans he) b.hM)

/-- The original solution in physical row times, followed by its true
delayed closing input. -/
def vector (hη : Clocks η) (x : Curve c) (k : ℕ) (w : ℝ) :=
  if k < c.m then x (hη.physical (asRow c k) w) (asRow c k)
  else c.δ*x (circuit η (hη.total.symm w)) (first c)

theorem vector_row (hη : Clocks η) (x : Curve c) (i : Row c) (w : ℝ) :
    vector hη x i.val w = x (hη.physical i w) i := by
  rw [vector,ite_eq_left i.isLt,asRow_val]

theorem vector_at (hη : Clocks η) (x : Curve c) (i : Row c) (s : ℝ) :
    vector hη x i.val (clockSum η s) = alignedVector η x s i := by
  rw [vector_row,hη.physical_at]; rfl

theorem vector_end (hη : Clocks η) (x : Curve c) (s : ℝ) :
    vector hη x c.m (clockSum η s) = c.δ*x (circuit η s) (first c) := by
  rw [vector,ite_eq_right (lt_irrefl _),
    show hη.total.symm (clockSum η s) = s from hη.total.symm_apply_apply s]

theorem vector_next (hη : Clocks η) (x : Curve c) (i : Row c) (w : ℝ) :
    vector hη x (i.val+1) w = drive η x i (hη.physical i w) := by
  by_cases h : i = lastRow c
  · have he : i.val+1 = c.m := by rw [h]; have := c.hm; simp only [lastRow]; omega
    rw [he,vector,ite_eq_right (lt_irrefl _),h,drive,(successor_last _).1,(successor_last _).2]
    rw [Clocks.physical,aligned_last]
  · rw [← (successor_nonlast _ h).1,vector_row,drive,(successor_nonlast _ h).2,one_mul,
      Clocks.physical,aligned_succ _ _ h]
    rfl

theorem vector_cont (hη : Clocks η) (x : Curve c) (k : ℕ) : Continuous (vector hη x k) := by
  change Continuous (fun t => vector hη x k t)
  by_cases hk : k < c.m
  · simp only [vector,ite_eq_left hk]
    exact (continuous_coord _ _).comp (hη.slow _).cont
  · simp only [vector,ite_eq_right hk]
    exact continuous_const.mul ((continuous_coord _ _).comp
      (hη.circuit_cont.comp hη.total.symm.continuous))

end Chain


namespace Chain

variable {η : Arguments c} {q : Coeff c} {b : Bounds} {x : Curve c} {a z s t : ℝ}

theorem aligned_back (hη : Clocks η) (hg : Gated η q) (i : Row c) (x : Curve c) :
    ∀ᵐ r, scaleRate (hη.physical i) (backCoeff q i) r * x (hη.physical i r) (previous i) =
      scaleRate (hη.physical i) (backCoeff q i) r * vector hη x (i.val-1) r := by
  filter_upwards [(hη.slow i).weighted_ae (hg.backCoeff i)] with r hr
  rcases hr with hz|⟨hi,hl⟩|hz
  · simp [scaleRate,hz]
  · have he := ((aligned_feasible η (hη.total.symm r)).singleton hη hi hl).1
    change _ = _ * vector hη x (previous i).val r
    rw [vector_row,show hη.physical (previous i) r = hη.physical i r from he]
  · simp [scaleRate,hz]

theorem aligned_rhs (hη : Clocks η) (hg : Gated η q) (i : Row c) (x : Curve c) :
    ∀ᵐ r, scaleRate (hη.physical i) (fun w => rhs q η w (segment x w) i) r =
      (matrix hη q).eval (vector hη x) i.val r := by
  filter_upwards [aligned_back hη hg i x] with r hr
  simp only [Tri.eval,matrix,asRow_val,vector_row,vector_next]
  rw [← hr]
  simp only [scaleRate,rhs_segment]
  ring

theorem aligned_motion (h : ExactOn η q b x a z) (ha : a ≤ circuit η s)
    (hs : s ≤ t) (hz : t ≤ z) :
    Motion (matrix h.clocks q) c.m (clockSum η s) (clockSum η t) (vector h.clocks x) := by
  have hst := h.clocks.clockSum_strict.monotone hs
  refine ⟨hst,fun i _ => vector_cont _ _ i,?_⟩
  intro k hk
  let i : Row c := ⟨k,hk⟩
  have hu := h.clocks.slow i
  have hh := h.bounds.lawBounds h.clocks.measurable
  obtain ⟨C,hC⟩ := hh.sol_lip h.sol i
  have he : vector h.clocks x k = (fun u => x u i) ∘ h.clocks.physical i :=
    funext (vector_row h.clocks x i)
  rw [he]
  constructor
  · apply LipschitzOnWith.absolutelyContinuousOnInterval
    rw [uIcc_of_le hst]
    exact hC.comp hu.lip.lipschitzOnWith (fun _ ht => h.clocks.physical_mem i ha hz ht)
  · filter_upwards [hu.chain_rule hC (v := fun w => rhs q η w (segment x w) i)
      ((ae_restrict_iff' measurableSet_Icc).mp (h.sol.2 i).2),
      aligned_rhs h.clocks h.gate i x] with u hv hr
    intro ht
    have hd := hv (h.clocks.physical_inside i ha hz ht)
    rwa [hr] at hd

/-- A common constant for all intervals with these bounds. The motion,
the clocks, all coefficients and the particular solution come afterwards. -/
def Reduces (c : Cycle) (b : Bounds) (L P : ℝ) :=
  1 ≤ P ∧ ∀ {η : Arguments c} {q : Coeff c} {x : Curve c} {a z s t : ℝ}
    (h : ExactOn η q b x a z), a ≤ circuit η s → s ≤ t → t ≤ z → t-s ≤ L →
    ∃ y, Ladder c.m (clockSum η s) (clockSum η t) P (massFloor h.clocks b) (vector h.clocks x) y

theorem reduction (c : Cycle) (b : Bounds) (L : ℝ) : ∃ P, Reduces c b L P := by
  obtain ⟨P,hP,h⟩ := ladder_bound c c.m le_rfl b.M (c.m*(L+breadth c))
  refine ⟨P,hP,?_⟩
  intro η q x a z s t he ha hs hz hl
  exact h _ _ _ _ _ (clockSum_span η hl) (matrix_band he.clocks he.bounds)
    (aligned_motion he ha hs hz)

end Chain

end CyclicDelay
