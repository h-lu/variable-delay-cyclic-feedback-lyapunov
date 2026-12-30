module

public import Delay.Bands
public import Delay.MovingStart

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


/-- Data of one periodic equation. Only the original coefficient restrictions
and the realization of the exact evolution enter this package. -/
structure Floquet (c : Cycle) where
  q : Coeff c
  η : Arguments c
  T : ℝ
  Tpos : 0 < T
  b : Bounds
  bounded : BoundedBy q b
  per : PeriodicData q η T
  U : Operators c
  rep : Represents (Solves (rhs q η)) U

theorem phase (s : ℝ) {T : ℝ} (h : 0 < T) : ∃ u ∈ Icc 0 T, ∃ n : ℤ, s = u+n*T := by
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico h s 0
  rw [zsmul_eq_mul,zero_add] at hn
  exact ⟨_,⟨hn.1,hn.2.le⟩,n,(sub_add_cancel _ _).symm⟩

namespace Floquet

open Asymptotic Module End Sp
variable (f : Floquet c) {s t a ρ b r R : ℝ} {φ ψ : History c} {z : ℂ} {k : VectorKind}

abbrev A (s : ℝ) := f.U (s+f.T) s
def M (s : ℝ) := complexExtension (f.A s)
def P (r s : ℝ) := proj (f.M s) r
abbrev K := 3*f.b.M
def W (B : ℝ) := grow f.K B

theorem laws : LawBounds (rhs f.q f.η) f.K := f.bounded.lawBounds f.per.measurable

theorem Wpos (B : ℝ) : 0 < f.W B := grow_pos _ _

theorem bound (hs : s ≤ t) (ht : t-s ≤ R) (x : History c) :
    ‖f.U t s x‖ ≤ f.W R * ‖x‖ := by
  obtain ⟨y,hy,hf,hu⟩ := f.rep.trajectory s x
  rw [hu t hs,← hy]
  exact f.laws.grow (hf t hs) ht

theorem extM (s : ℝ) : Complexifies (f.A s) (f.M s) := complexifies_extension _

theorem power (s : ℝ) : PowerCompact (f.M s) :=
  f.per.powerCompact f.bounded f.rep f.Tpos (f.extM s)

theorem slice (hr : 0 < r) (s : ℝ) : Slice (f.A s) (f.M s) r :=
  ⟨f.extM s,f.power s,hr⟩

theorem idem (hr : 0 < r) (s : ℝ) (x : History c) :
    f.P r s (f.P r s x) = f.P r s x := (f.slice hr s).idem _

theorem rest (hr : 0 < r) (s : ℝ) (x : History c) :
    f.P r s (x-f.P r s x) = 0 := (f.slice hr s).rest _

theorem perM : Function.Periodic f.M f.T :=
  f.per.monodromy f.bounded f.rep f.Tpos.le f.extM

theorem perA : Function.Periodic f.A f.T :=
  fun _ => f.per.operator f.bounded f.rep (le_add_of_nonneg_right f.Tpos.le)

theorem perP (r : ℝ) : Function.Periodic (f.P r) f.T := by
  intro s
  unfold P
  rw [f.perM s]

theorem iterate (s : ℝ) (n : ℕ) (x : History c) :
    ((f.A s)^n) x = f.U (s+n*f.T) s x := by
  rw [pow_apply_eq_iterate]
  exact f.rep.iterate f.laws f.per.law f.Tpos.le _ _ _

theorem switch (ht : s ≤ t) (x : History c) :
    f.U t s (f.A s x) = f.A t (f.U t s x) := by
  unfold A
  rw [f.rep.compose ht (le_add_of_nonneg_right f.Tpos.le)]
  nth_rw 1 [← f.per.operator f.bounded f.rep ht]
  rw [f.rep.compose (le_add_of_nonneg_right f.Tpos.le) (add_le_add_left ht f.T)]

theorem transport (hr : 0 < r) (ht : s ≤ t) (x : History c) :
    f.P r t (f.U t s x) = f.U t s (f.P r s x) :=
  (f.slice hr s).map (f.slice hr t) (f.switch ht) x

theorem high (hr : 0 < r) (ht : s ≤ t) (hx : f.P r s φ = φ) :
    f.P r t (f.U t s φ) = f.U t s φ := by rw [f.transport hr ht,hx]

theorem low (hr : 0 < r) (ht : s ≤ t) (hx : f.P r s φ = 0) :
    f.P r t (f.U t s φ) = 0 := by rw [f.transport hr ht,hx,map_zero]

theorem modulus (ht : s ≤ t) (hx : φ ∈ modulusSpace k (f.M s) ρ) :
    f.U t s φ ∈ modulusSpace k (f.M t) ρ :=
  (complexifies_extension _).modulus (f.extM s) (f.extM t) (f.switch ht) hx

theorem multiplier (ht : s ≤ t) (hz : Multiplier (f.M s) z) : Multiplier (f.M t) z := by
  obtain ⟨x,hx⟩ := hz.2.exists_hasEigenvector
  let L := complexExtension (f.U t s)
  have hh := (complexifies_extension (f.U t s)).intertwine (f.extM s) (f.extM t) (f.switch ht) x
  have hi : f.M t (L x) = z • L x := by
    rw [← hh,show f.M s x = z • x from hx.apply_eq_smul,map_smul]
  refine ⟨hz.1,Sp.eigen hi ?_⟩
  intro he
  obtain ⟨n,hn⟩ := exists_nat_gt ((t-s)/f.T)
  have hn' : t ≤ s+n*f.T := by linarith [(div_lt_iff₀ f.Tpos).mp hn]
  have hg : (f.M s^n) x = 0 := by
    have hc := (f.extM s).pow n x
    have hd := complexifies_extension (f.U t s) x
    change realPart (L x) = _ ∧ imagPart (L x) = _ at hd
    rw [he,realPart_zero,imagPart_zero] at hd
    apply complexHistory_ext
    · rw [hc.1,f.iterate,← f.rep.compose ht hn',← hd.1,map_zero,realPart_zero]
    · rw [hc.2,f.iterate,← f.rep.compose ht hn',← hd.2,map_zero,imagPart_zero]
  rw [Sp.pow_apply (show f.M s x = z • x from hx.apply_eq_smul)] at hg
  exact smul_ne_zero (pow_ne_zero _ hz.1) hx.2 hg

theorem same (s t : ℝ) (hz : Multiplier (f.M s) z) : Multiplier (f.M t) z := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((s-t)/f.T)
  have h := f.multiplier (show s ≤ t+n*f.T by linarith [(div_lt_iff₀ f.Tpos).mp hn]) hz
  rwa [f.perM.nat_mul n t] at h

def rates : Set ℝ := {ρ | 1 ≤ ρ ∧ ∃ z : ℂ, HasEigenvalue (f.M 0).toLinearMap z ∧ ‖z‖ = ρ}

theorem finite_rates : f.rates.Finite := by
  apply (((f.slice one_pos 0).cut.finite_values).image norm).subset
  rintro _ ⟨hr,z,hz,rfl⟩
  exact ⟨z,⟨hz,hr⟩,rfl⟩

theorem rate (s : ℝ) (hr : 1 ≤ ‖z‖) (hz : HasEigenvalue (f.M s).toLinearMap z) :
    ‖z‖ ∈ f.rates :=
  ⟨hr,z,(f.same s 0 ⟨norm_pos_iff.mp (one_pos.trans_le hr),hz⟩).2,rfl⟩

end Floquet


end CyclicDelay
