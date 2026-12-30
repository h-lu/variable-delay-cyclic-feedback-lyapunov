module

public import Delay.TwoSided

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}

namespace Floquet

open Asymptotic Module End Sp
variable {f : Floquet c} {s t a ρ b r R : ℝ} {φ ψ : History c} {z : ℂ} {k : VectorKind}
variable {V : Index c} {x : Curve c} {d : ℕ} {D : ℝ} {v : History c} {N : ℕ → ℕ}


theorem at_returns (hv : PeriodicIndex f.q f.η f.T V)
    {P : ℕ∞ → Prop} (hP : ∀ᶠ y in 𝓝 (s,v), P (V y.1 y.2))
    (hr : 1 ≤ ρ) {j : ℕ → ℤ} (hj : ∀ᶠ n in along, j n ≠ 0)
    (hh : approach ρ d (f.histories s x) j v) :
    ∀ᶠ n in along, P (V (s+j n*f.T) (segment x (s+j n*f.T))) := by
  unfold approach at hh
  have hh' := (tendsto_const_nhds (x := s)).prodMk_nhds hh
  filter_upwards [hj,hh'.eventually hP] with n hn he
  change P (V s ((scaleAt ρ d (j n))⁻¹ • f.histories s x (j n))) at he
  rw [hv.2.1 _ _ _ (inv_ne_zero (scale_ne (one_pos.trans_le hr) d hn))] at he
  rw [hv.1.int_mul (j n) s]
  exact he

theorem future_times (f : Floquet c) (s t : ℝ) (hN : Tendsto N along atTop) :
    ∀ᶠ n in along, t ≤ s+((N n:ℤ):ℝ)*f.T := by
  filter_upwards [((tendsto_natCast_atTop_atTop.comp hN).atTop_mul_const f.Tpos).eventually
    (eventually_ge_atTop (t-s))] with n hn
  rw [Int.cast_natCast]
  exact sub_le_iff_le_add'.mp hn

theorem ordinary_future (hv : PeriodicIndex f.q f.η f.T V)
    (hr : 1 ≤ ρ) (hx : Entire (Solves (rhs f.q f.η)) x) (hst : s ≤ t)
    (hφ : segment x s ∈ modulusSpace .ordinary (f.M s) ρ) (hn : segment x s ≠ 0) :
    V s (segment x s) = V t (segment x t) ∧ V s (segment x s) < ⊤ := by
  obtain ⟨y,v,d,N,h⟩ := f.returns hr hφ hn
  obtain ⟨rfl,hb,_⟩ := h.ord rfl
  have hf := hv.2.2.2.2.1 _ h.entire hb s
  rw [h.start] at hf
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp hf.ne
  have hu := at_returns hv (P := fun w => (m:ℕ∞) ≤ w) (hv.2.2.1.no_lower hm.symm)
    h.rad (j := fun n => N n)
    ((h.late.eventually (eventually_gt_atTop 0)).mono fun _ hi => Int.natCast_ne_zero.mpr hi.ne')
    h.future
  obtain ⟨n,hl,hi⟩ := (hu.and (f.future_times s t h.late)).exists
  have he : segment y t = segment x t := by
    rw [← f.rep.2 _ _ _ (h.entire s t hst),h.start,f.rep.2 _ _ _ (hx s t hst)]
  refine ⟨le_antisymm ?_ (hv.2.2.2.1 _ _ _ (hx s t hst)),hf⟩
  rw [← hm,← he]
  exact hl.trans (hv.2.2.2.1 _ _ _ (h.entire _ _ hi))

theorem ordinary_plateau (hv : PeriodicIndex f.q f.η f.T V)
    (hr : 1 ≤ ρ) (hφ : φ ∈ modulusSpace .ordinary (f.M s) ρ) (hn : φ ≠ 0)
    (hD : 0 < D) :
    ∃ x, Plateau (Solves (rhs f.q f.η)) V D x s ∧ segment x s = φ := by
  obtain ⟨x,v,d,N,h⟩ := f.returns hr hφ hn
  obtain ⟨_,hb,he⟩ := h.ord rfl
  obtain ⟨n,ha⟩ := ((retreat s f.Tpos).eventually (eventually_le_atBot (s-D))).exists
  have hs := sub_le_self s hD.le
  have hn' : segment x s ≠ 0 := h.start ▸ hn
  have hy : segment x (s+((-(n:ℤ):ℤ):ℝ)*f.T) ≠ 0 :=
    fun hz => hn' (f.laws.zero_terminal (h.entire _ _ (ha.trans hs)) hz)
  have he' := (ordinary_future hv hr h.entire (ha.trans hs) (he _) hy).1
  refine ⟨x,⟨h.entire _ _ hs, hn', le_antisymm ?_ (hv.2.2.2.1 _ _ _ (h.entire _ _ hs)),
    hv.2.2.2.2.1 _ h.entire hb _⟩, h.start⟩
  exact (hv.2.2.2.1 _ _ _ (h.entire _ _ ha)).trans_eq he'

theorem ordinary_necessity (f : Floquet c) (h : ∃ V, PeriodicIndex f.q f.η f.T V) :
    SpectralTest .ordinary f.η f.T f.M := by
  obtain ⟨V,hv⟩ := h
  obtain ⟨D,hD,hd⟩ := hv.2.2.2.2.2
  intro s _ ρ hr i φ hφ hi
  by_contra hn
  obtain ⟨x,hx,rfl⟩ := ordinary_plateau hv hr hφ hn hD
  exact (hd x s hx.1 hx.2.1 hx.2.2.2 ⟨i,hi⟩).ne hx.2.2.1.symm

end Floquet

namespace Floquet

open Asymptotic Module End Sp
variable {f : Floquet c} {s t a ρ b r R : ℝ} {φ ψ : History c} {z : ℂ} {k : VectorKind}
variable {V : Index c} {x : Curve c} {d : ℕ} {D : ℝ} {v : History c} {N : ℕ → ℕ}


theorem general_necessity (f : Floquet c)
    (h : ∃ V, PeriodicIndex f.q f.η f.T V ∧ RegularEnds (Solves (rhs f.q f.η)) V) :
    SpectralTest .generalized f.η f.T f.M := by
  obtain ⟨V,hv,B,hB,hreg⟩ := h
  obtain ⟨D,hD,hd⟩ := hv.2.2.2.2.2
  intro s _ ρ hr i φ hφ hi
  by_contra hn
  obtain ⟨x,v,d,N,hx⟩ := f.returns hr hφ hn
  obtain ⟨y,hy,hv'⟩ := ordinary_plateau hv hr hx.top hx.nz hB
  have hloc := hreg _ _ hy
  have hf := hy.2.2.2
  rw [hv'] at hloc hf
  have hN : ∀ᶠ n in along, (N n:ℤ) ≠ 0 :=
    (hx.late.eventually (eventually_gt_atTop 0)).mono fun _ hi => Int.natCast_ne_zero.mpr hi.ne'
  have hu := at_returns hv (P := fun w => w = V s v) hloc hr hN hx.future
  have hl := at_returns hv (P := fun w => w = V s v) hloc hr
    (hN.mono fun _ he => neg_ne_zero.mpr he) hx.past
  obtain ⟨n,hhi,hge⟩ := (hu.and (f.future_times s s hx.late)).exists
  obtain ⟨m,hlo,hle⟩ := (hl.and ((retreat s f.Tpos).comp hx.late |>.eventually
    (eventually_le_atBot (s-D)))).exists
  have hb := hv.2.2.2.1 _ _ _ (hx.entire _ _ hle)
  have ha := hv.2.2.2.1 _ _ _ (hx.entire _ _ hge)
  have hm := hx.entire _ _ (sub_le_self s hD.le)
  have hne : segment x s ≠ 0 := hx.start ▸ hn
  have hfin := (hv.2.2.2.1 _ _ _ hm).trans_lt (hb.trans_lt (hlo.trans_lt hf))
  have hadj : Adjacent f.η s (segment x s) := ⟨i,by rw [hx.start,hi]⟩
  exact (hd x s hm hne hfin hadj).not_ge (hb.trans (hlo.trans_le (hhi.symm.trans_le ha)))

end Floquet

end CyclicDelay
