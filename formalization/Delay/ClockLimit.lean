module

public import Delay.Along

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


/-- The nominal clock part of admissibility, also used with exact equations. -/
structure Regular (p : Parameters) (η : Arguments c) : Prop where
  clocks : Clocks η
  modulus : ∀ j, HasModulus p.ω (η.read j) ∧ HasModulus p.ω (inverseClock η j)
  kind : IdentityClocks η ∨ ∀ t, p.a ≤ t - circuit η t

variable {p : Parameters} {d : Data c} {ν : ℝ}

theorem Admissible.regular (h : Admissible p ν d) : Regular p d.η :=
  ⟨h.1,h.2.1,h.2.2.1⟩

theorem Parameters.modulus_zero (p : Parameters) : Tendsto p.ω (𝓝[≥] 0) (𝓝 0) := by
  rw [← Ioi_union_left,nhdsWithin_union,tendsto_sup,nhdsWithin_singleton]
  exact ⟨p.modulus.2.2,by simpa only [p.modulus.1] using tendsto_pure_nhds p.ω 0⟩

theorem Parameters.modulus_sub (p : Parameters) {α : Type} {l : Filter α}
    {u v : α → ℝ} {x : ℝ} (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun i => p.ω |u i - v i|) l (𝓝 0) := by
  apply p.modulus_zero.comp (f := fun i => |u i - v i|)
  exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using (hu.sub hv).abs,
    Eventually.of_forall fun _ => abs_nonneg _⟩

theorem HasModulus.cont {f : ℝ → ℝ} (h : HasModulus p.ω f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (p.modulus_sub (show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id) tendsto_const_nhds)
  · exact fun _ => dist_nonneg
  · exact fun y => by simp only [Real.dist_eq]; exact h y x

namespace Asymptotic

theorem modulus_limit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, HasModulus p.ω (f n)) (h : ∀ t, Tendsto (fun n => f n t) along (𝓝 (g t))) :
    HasModulus p.ω g ∧ Vary f g := by
  refine ⟨fun s t => le_of_tendsto' ((h s).sub (h t)).abs (fun n => hf n s t),?_⟩
  intro x u hu
  refine (h x).congr_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (p.modulus_sub tendsto_const_nhds hu) (fun _ => dist_nonneg) ?_)
  intro n
  simp only [Real.dist_eq]
  exact hf n _ _

variable {f : ℕ → Arguments c} {g : Arguments c}

def ClockConvergence (f : ℕ → Arguments c) (g : Arguments c) :=
  ∀ j, Vary (fun n => (f n).read j) (g.read j)

theorem ClockConvergence.partial_clock (h : ClockConvergence f g) (k : ℕ) :
    Vary (fun n => partialClock (f n) k) (partialClock g k) := by
  induction k with
  | zero => simpa only [partialClock] using
      (show Vary (fun _ => id) (id : ℝ → ℝ) from fun _ _ ht => ht)
  | succ k ih =>
    by_cases hk : k < c.m
    · simpa only [partialClock,dite_eq_left hk] using (h (sender ⟨k,hk⟩)).comp ih
    · simpa only [partialClock,dite_eq_right hk] using ih

theorem ClockConvergence.alignment (h : ClockConvergence f g) (i : Row c) :
    Vary (fun n t => aligned (f n) t i) (fun t => aligned g t i) := h.partial_clock i.val

theorem ClockConvergence.loop (h : ClockConvergence f g) :
    Vary (fun n => circuit (f n)) (circuit g) := by
  intro x u hu
  simp only [← partialClock_circuit]
  exact h.partial_clock _ hu

theorem ClockConvergence.gap (h : ClockConvergence f g)
    (hf : ∀ᶠ n in along, ∀ t, p.a ≤ t - circuit (f n) t) :
    ∀ t, p.a ≤ t - circuit g t :=
  fun t => ge_of_tendsto ((h.loop.at_point t).const_sub t) (hf.mono fun _ hn => hn t)

/-- The inverse modulus prevents collapse even for clocks of zero a.e. speed. -/
theorem clock_limit (hf : ∀ n, Regular p (f n)) :
    ∃ g, Regular p g ∧ ClockConvergence f g ∧
      ∀ j, Vary (fun n => inverseClock (f n) j) (inverseClock g j) := by
  have hr (j : Row c) (t : ℝ) := compact_limit (u := fun n => (f n).read j t)
    (isCompact_Icc (a := t-c.r) (b := t)) (Eventually.of_forall fun n => by
      have ⟨hl,hu⟩ := (f n).band j t
      exact ⟨by linarith,by linarith⟩)
  choose r hb ht using hr
  let g : Arguments c := ⟨r,fun j t => by
    have ⟨hl,hu⟩ := hb j t
    exact ⟨by linarith,by linarith⟩⟩
  have hv (j : Row c) (t : ℝ) := compact_limit (u := fun n => inverseClock (f n) j t)
    (isCompact_Icc (a := t) (b := t+c.r)) (Eventually.of_forall fun n => by
      have he := (f n).band j (inverseClock (f n) j t)
      rw [(hf n).clocks.right_inv] at he
      exact ⟨by linarith [he.2],by linarith [he.1]⟩)
  choose v _ hv using hv
  have hm (j : Row c) := modulus_limit (p := p) (fun n => ((hf n).modulus j).1) (ht j)
  have hi (j : Row c) := modulus_limit (p := p) (fun n => ((hf n).modulus j).2) (hv j)
  have hc : ClockConvergence f g := fun j => (hm j).2
  have he (j : Row c) (s : ℝ) : v j (g.read j s) = s := by
    refine tendsto_nhds_unique ((hi j).2 (ht j s)) (tendsto_const_nhds.congr' ?_)
    exact Eventually.of_forall fun n => ((hf n).clocks.left_inv j s).symm
  have hcl : Clocks g := by
    refine fun j => ⟨HasModulus.cont (p := p) (hm j).1,?_⟩
    intro s t hst
    refine lt_of_le_of_ne (le_of_tendsto_of_tendsto (ht j s) (ht j t)
      (Eventually.of_forall fun n => (((hf n).clocks j).2 hst).le)) ?_
    exact fun hst' => hst.ne ((he j s).symm.trans ((congrArg (v j) hst').trans (he j t)))
  have hinv (j : Row c) : inverseClock g j = v j := by
    funext u
    exact (he j _).symm.trans (congrArg (v j) (hcl.right_inv j u))
  refine ⟨g,⟨hcl,fun j => ⟨(hm j).1,by rw [hinv]; exact (hi j).1⟩,?_⟩,hc,
    fun j => by rw [hinv]; exact (hi j).2⟩
  rcases along_or.mp (Eventually.of_forall fun n => (hf n).kind) with h | h
  · exact Or.inl fun j t => tendsto_nhds_unique (ht j t)
      (tendsto_const_nhds.congr' (h.mono fun _ hn => (hn j t).symm))
  · exact Or.inr (hc.gap h)

end Asymptotic

end CyclicDelay
