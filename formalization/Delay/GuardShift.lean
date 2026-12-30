module

public import Delay.LastGroup

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


variable {q : Coeff c} {η : Arguments c} {d : ℝ}

theorem PeriodicData.int_mul (hp : PeriodicData q η d) (n : ℤ) : PeriodicData q η (n*d) :=
  ⟨fun i => ⟨(hp.1 i).1.int_mul n,(hp.1 i).2.int_mul n⟩,
    fun j => (hp.2.1 j).int_mul n,fun j => ⟨(hp.2.2 j).1,(hp.2.2 j).2.int_mul n⟩⟩

theorem PeriodicData.neg (hp : PeriodicData q η d) : PeriodicData q η (-d) := by
  simpa using hp.int_mul (-1)

theorem PeriodicData.eq_shift (hp : PeriodicData q η d) : η.shift d = η := by
  have he : (η.shift d).read = η.read := by
    funext i t
    exact sub_eq_iff_eq_add.mpr (hp.read_add i t)
  exact (show ∀ x y : Arguments c, x.read = y.read → x = y from by
    rintro ⟨_,_⟩ ⟨_,_⟩; simp) _ _ he

theorem PeriodicData.coeff_shift (hp : PeriodicData q η d) : q.shift d = q := by
  have ha : (q.shift d).a = q.a := funext fun i => funext (hp.1 i).1
  have hb : (q.shift d).b = q.b := funext fun i => funext (hp.1 i).2
  have hc : (q.shift d).back = q.back := funext fun i => funext (hp.2.1 i)
  exact (show ∀ x y : Coeff c, x.a = y.a → x.b = y.b → x.back = y.back → x = y from by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩; simp; tauto) _ _ ha hb hc

theorem Actual.enlarge {ξ : Arguments c} {a b : ℝ} (ha : Actual η ξ a) (h : a ≤ b) :
    Actual η ξ b := fun i => ⟨(ha i).1,fun t => ((ha i).2 t).trans h⟩
namespace Floquet

open Asymptotic Module End Sp
variable (f : Floquet c) {s t a ρ b r R : ℝ} {φ ψ : History c} {z : ℂ} {k : VectorKind}

variable {ν δ α : ℝ} {x y : Curve c} {ξ : Arguments c} {e : Signal c}
variable {H B K D ε L : ℝ}

theorem symM (hp : PeriodicData f.q f.η d) : Function.Periodic f.M d := by
  intro s
  unfold M A
  rw [add_right_comm s d f.T,
    hp.operator f.bounded f.rep (le_add_of_nonneg_right f.Tpos.le)]

theorem symP (hp : PeriodicData f.q f.η d) (r : ℝ) : Function.Periodic (f.P r) d := by
  intro s
  unfold P
  rw [f.symM hp s]

theorem Run.shift {f : Floquet c} (hx : f.Run ν x (s+d) (t+d)) (hn : ν ∈ Icc 0 1)
    (hp : PeriodicData f.q f.η d) : f.Run ν (shiftCurve x d) s t := by
  obtain ⟨g,hg⟩ := hx
  have ha := g.actual.shift d
  rw [hp.eq_shift] at ha
  let w : Ctrl f ν := ⟨_,shiftSignal g.u d,ha,fun i => (g.norm i).shift d⟩
  refine ⟨w,(w.bounds hn).translate d ?_ hg⟩
  intro u
  have hh := rhs_shift g.ξ f.q d u
  rw [hp.coeff_shift] at hh
  funext φ i
  change rhs f.q (g.ξ.shift d) u φ i + _ = _
  rw [hh]
  rfl

theorem Guard.translate {f : Floquet c} (h : f.Guard ν r H s φ) (hn : ν ∈ Icc 0 1)
    (hp : PeriodicData f.q f.η d) : f.Guard ν r H (s+d) φ := by
  intro x t hx he u hu ht
  have hx' : f.Run ν x (s+d) (t-d+d) := by rwa [sub_add_cancel]
  have hg := h _ _ (hx'.shift hn hp) (by rwa [segment_shift]) (u-d)
    ⟨by linarith [hu.1],by linarith [hu.2]⟩ (by linarith)
  rw [segment_shift,segment_shift,sub_add_cancel,sub_add_cancel,← f.symP hp r (t-d),
    sub_add_cancel] at hg
  exact hg

theorem guard_iff (hn : ν ∈ Icc 0 1) (hp : PeriodicData f.q f.η d) :
    f.Guard ν r H (s+d) φ ↔ f.Guard ν r H s φ := by
  refine ⟨fun h => ?_,fun h => h.translate hn hp⟩
  simpa only [add_neg_cancel_right] using h.translate hn hp.neg

def Margin (ε : ℝ) :=
  ∀ r ∈ f.levels, ∀ s φ, f.Ready r ε s φ → ∀ ξ, Actual f.η ξ ε →
    Separated f.η ξ ε s φ

theorem margin (h : SpectralTest .generalized f.η f.T f.M) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, f.Margin ε := by
  obtain ⟨n,hn⟩ := (f.margin_phase h).exists
  refine ⟨_,⟨small_pos n,small_le n⟩,fun r hr t φ hφ ξ hξ => ?_⟩
  by_cases hz : φ = 0
  · subst φ; intro i; simp [observe]
  obtain ⟨s,hs,m,rfl⟩ := phase t f.Tpos
  have hy : f.Ready r (small n) s φ := by
    unfold Ready Near at *
    simp only [fun a => (f.perP a).int_mul m s] at hφ
    exact hφ
  have he := hξ.shift (m*f.T)
  rw [(f.per.int_mul m).eq_shift] at he
  have hh := Separated.unscale (inv_ne_zero (norm_ne_zero_iff.mpr hz))
    (hn _ hr _ hs _ (norm_unit hz) (hy.scale _) _ he)
  intro i
  rw [← observe_shift,← observe_shift,(f.per.int_mul m).eq_shift]
  exact hh i

end Floquet


end CyclicDelay
