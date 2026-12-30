module

public import Delay.SmoothPulse

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Prescribe

variable {s t a b m u v K κ g P Y G A D L : ℝ}
  {f B : ℝ → ℝ} {η : Arguments c} {j : Link c}

theorem integral_bound (h : ∀ r, |f r| ≤ K) (u v : ℝ) :
    |∫ r in u..v, f r| ≤ K * |v-u| :=
  intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (C := K) (a := u) (b := v)
    fun r _ => h r

theorem integral_lower (hf : Continuous f) (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v)
    (hn : ∀ r ∈ Icc u v, 0 ≤ f r) (hm : ∀ r ∈ Icc a b, m ≤ f r) :
    (b-a)*m ≤ ∫ r in u..v, f r := by
  have h' : 0 ≤ᵐ[volume.restrict (Ioc u v)] f :=
    (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun x hx => hn x (Ioc_subset_Icc_self hx))
  apply le_trans _ (intervalIntegral.integral_mono_interval hua hab hbv h'
    (hf.intervalIntegrable _ _))
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using
    (intervalIntegral.integral_mono_on (f := fun _ => m) (μ := volume) hab
      intervalIntegrable_const (hf.intervalIntegrable _ _) hm)

theorem integral_upper (hf : Continuous f) (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v)
    (hn : ∀ r ∈ Icc u v, f r ≤ 0) (hm : ∀ r ∈ Icc a b, f r ≤ -m) :
    (∫ r in u..v, f r) ≤ -((b-a)*m) := by
  have hi := integral_lower (f := fun r => -f r) (m := m) hf.neg hua hab hbv
    (fun r hr => neg_nonneg.mpr (hn _ hr)) (fun r hr => le_neg.mpr (hm _ hr))
  rw [intervalIntegral.integral_neg] at hi
  linarith

/-- Upper bounds used for every translated copy, with anchor in [t-r,t]. -/
def responseBound (c : Cycle) (L : ℝ) := max 1 (L * (6*c.r))

def pulseBound (c : Cycle) (L A D G : ℝ) : ℝ :=
  let C := responseBound c L
  max C (max A (max (L + (C+C)*cutBound (innerCut c))
    (max (D + (A+A)*cutBound (outerCut c)) G)))

def response (c : Cycle) (t P a : ℝ) (f : ℝ → ℝ) (hf : Continuous f) : Smooth :=
  blend (innerCut c) t P (primitive a f hf)

theorem response_core (c : Cycle) (t P a : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hs : |s-t| ≤ 4*c.r) : (response c t P a f hf).val s = ∫ x in a..s, f x :=
  blend_core _ _ _ _ hs

theorem response_shell (c : Cycle) (t P a : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hs : 5*c.r ≤ |s-t|) : (response c t P a f hf).val s = P :=
  blend_out _ _ _ _ hs

def frameAt (p y : Smooth) (B : ℝ → ℝ) : Wave := fun s =>
  ⟨p.val s,y.val s,p.slope s,y.slope s,B s⟩

theorem make_block (η : Arguments c) (j : Link c) (g κ P Y t a : ℝ) (hP : |P| ≤ 1)
    (ha : a ∈ Icc (t-c.r) t) (y : Smooth) (hY : |Y| ≤ A) (hD : 0 ≤ D)
    (hy : ∀ s, |s-t| ≤ 8*c.r → |y.val s| ≤ A)
    (hdy : ∀ s, |s-t| ≤ 8*c.r → |y.slope s| ≤ D)
    (B : ℝ → ℝ) (hB : Continuous B) (hb : ∀ s, 1 ≤ B s)
    (hg : ∀ s, |B s| ≤ G) (hb' : ∀ s, 9*c.r ≤ |s-t| → B s = 1)
    (f : ℝ → ℝ) (hf : Continuous f) (hL : 0 ≤ L)
    (hbound : ∀ s, |f s| ≤ L)
    (hinput : ∀ s, f s = B s * (blend (outerCut c) t Y y).val (η.read j.val s) + g)
    (hshell : ∀ s, 4*c.r ≤ |s-t| → κ ≤ |(response c t P a f hf).val s|)
    (hout : ∀ s, Feasible κ ((blend (outerCut c) t Y y).val s)
      ((response c t P a f hf).val s) (signedInput η (response c t P a f hf).val s)
      ((blend (outerCut c) t Y y).slope s))
    (hevent : Event η j (response c t P a f hf).val (blend (outerCut c) t Y y).val t) :
    ∃ w, BlockData η j g κ (pulseBound c L A D G) P Y t w := by
  let p := response c t P a f hf
  let q := blend (outerCut c) t Y y
  have hP' := hP.trans (le_max_left 1 (L*(6*c.r)))
  have hp (s : ℝ) (hs : |s-t| ≤ (innerCut c).rOut) :
      |(primitive a f hf).val s| ≤ responseBound c L := by
    change |s-t| ≤ 5*c.r at hs
    have he : |s-a| ≤ 6*c.r := by
      rw [abs_le] at hs ⊢
      constructor <;> linarith [ha.1,ha.2,c.hr]
    exact (integral_bound hbound a s).trans
      ((mul_le_mul_of_nonneg_left he hL).trans (le_max_right _ _))
  have hdp (s : ℝ) (_ : |s-t| ≤ (innerCut c).rOut) : |(primitive a f hf).slope s| ≤ L :=
    hbound _
  refine ⟨frameAt p q B, ?_, ?_, hevent⟩
  · intro s hs
    have h₁ : (innerCut c).rOut < |s-t| := by change 5*c.r < _; linarith [c.hr]
    have h₂ : (outerCut c).rOut < |s-t| := by change 8*c.r < _; linarith [c.hr]
    simp only [frameAt,p,q,response,blend_out _ _ _ _ h₁.le,blend_out _ _ _ _ h₂.le,
      blend_out_slope _ _ _ _ h₁,blend_out_slope _ _ _ _ h₂,hb' s hs,steady]
  · intro s
    refine ⟨?_,hb s,p.derivAt s,q.derivAt s,p.cont.continuousAt,
      q.cont.continuousAt,hB.continuousAt,?_,hout s⟩
    · refine ⟨(blend_bound (innerCut c) t hP' hp s).trans (le_max_left _ _),
        (blend_bound (outerCut c) t hY hy s).trans (le_max_of_le_right (le_max_left _ _)),
        (blend_slope_bound (innerCut c) t hP' hL hp hdp s).trans
          (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
        (blend_slope_bound (outerCut c) t hY hD hy hdy s).trans
          (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))),
        (hg s).trans (le_max_of_le_right (le_max_of_le_right
          (le_max_of_le_right (le_max_right _ _))))⟩
    · intro hsmall
      have hh : |s-t| < (innerCut c).rIn := lt_of_not_ge fun hv =>
        hsmall.not_ge (hshell s hv)
      exact (blend_core_slope (innerCut c) t P (primitive a f hf) hh).trans (hinput s)

end Prescribe

end CyclicDelay
