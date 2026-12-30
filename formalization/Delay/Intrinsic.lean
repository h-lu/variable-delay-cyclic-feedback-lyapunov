module

public import Delay.Leading

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology NNReal
set_option autoImplicit false
namespace CyclicDelay

variable {c : Cycle}


open Separation

variable {p : Parameters} {k : Constants} {w : RankBounds} {s t : ℝ}
  {x y : History c} {n j : ℕ}

/-- An entire continuation only uses inverses restricted to invariant
sets, with the whole previous history prescribed at the reference time. -/
theorem Represents.through {F : Law c} {U : Operators c} (h : Represents (Solves F) U)
    (E : ℝ → Set (History c)) (hE : ∀ a b, a ≤ b → BijOn (U b a) (E a) (E b))
    (hx : x ∈ E s) :
    ∃ z, Entire (Solves F) z ∧ segment z s = x ∧ ∀ t, segment z t ∈ E t := by
  have he (a : ℝ) : ∃ y ∈ E a, (a ≤ s → U s a y = x) ∧ (s ≤ a → y = U a s x) := by
    rcases lt_or_ge a s with ha|ha
    · obtain ⟨y,hy,hy'⟩ := (hE _ _ ha.le).surjOn hx
      exact ⟨y,hy,fun _ => hy',fun hh => (ha.not_ge hh).elim⟩
    refine ⟨_,(hE _ _ ha).mapsTo hx,?_,fun _ => rfl⟩
    intro ha'
    obtain rfl := ha.antisymm ha'
    rw [h.initial,h.initial]
  choose u hu h₁ h₂ using he
  have hc (a b : ℝ) (hab : a ≤ b) : U b a (u a) = u b := by
    rcases le_total b s with hb|hb
    · apply (hE b s hb).injOn ((hE _ _ hab).mapsTo (hu a)) (hu b)
      rw [h.compose hab hb,h₁ _ (hab.trans hb),h₁ _ hb]
    rw [h₂ _ hb]
    rcases le_total s a with ha|ha
    · rw [h₂ _ ha,h.compose ha hab]
    rw [← h.compose ha hb,h₁ _ ha]
  obtain ⟨z,hz,hz'⟩ := h.entire u hc
  exact ⟨z,hz,by rw [hz',h₂ s le_rfl,h.initial],fun t => by rw [hz']; exact hu _⟩

namespace System
variable (H : System c p k w)

theorem from_lead (hn : Level c k.P n) (hx : x ∈ H.lead n s) :
    ∃ z, Entire H.run z ∧ segment z s = x ∧ ∀ t, H.Cone n t (segment z t) := by
  obtain ⟨z,hz,he,hm⟩ := H.rep.through (fun t => H.lead n t)
    (fun _ _ ht => H.lead_bij hn ht) hx
  exact ⟨z,hz,he,fun t => H.lead_in hn (hm t)⟩

theorem to_lead (hn : Level c k.P n) {z : Curve c} (hz : Entire H.run z)
    (ht : ∀ v, H.Cone n v (segment z v)) (s : ℝ) : segment z s ∈ H.lead n s := by
  apply (H.mem_lead hn).mpr
  rw [tendsto_iff_dist_tendsto_zero]
  have he := ((H.past_decay s).mul_const (A p k w)).mul_const ‖segment z s‖
  rw [zero_mul,zero_mul] at he
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ he
  filter_upwards [past_time s] with i hi
  have hh := H.P_close hn le_rfl hi (ht _)
  rw [H.rep.2 _ _ _ (hz _ _ hi)] at hh
  rw [dist_comm,dist_eq_norm]
  exact hh

theorem intrinsic (hn : Level c k.P n) (s : ℝ) :
    Intrinsic H.run H.U H.V n s (H.lead n s) (H.slow n s) := by
  refine ⟨fun _ => ⟨H.from_lead hn,?_⟩,fun _ => H.mem_slow hn⟩
  rintro ⟨z,hz,rfl,he⟩
  exact H.to_lead hn hz he _

theorem nested (hn : Level c k.P n) (hj : Level c k.P j) (h : j ≤ n) (s : ℝ) :
    H.lead j s ≤ H.lead n s ∧ H.slow n s ≤ H.slow j s := by
  constructor
  · intro x hx
    obtain ⟨z,hz,rfl,he⟩ := H.from_lead hj hx
    exact H.to_lead hn hz (fun v => Inside.larger (he v) h) _
  intro y hy
  exact (H.mem_slow hj).mpr fun t ht => Avoids.smaller ((H.mem_slow hn).mp hy _ ht) h

theorem transport (hn : Level c k.P n) (ht : s ≤ t) :
    Transport H.U H.lead H.slow n s t (L p k w) (rate p k w) := by
  refine ⟨(H.lead_bij hn ht).image_eq,H.slow_map hn ht,fun x hx he => ?_⟩
  have hi := H.lead_in hn hx
  exact ⟨H.live ht hi he,fun y hy => H.separate hn ht hi he ((H.mem_slow hn).mp hy t ht)⟩

end System


end CyclicDelay
