/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuWeighted

/-!
# A pole with more than twelve endpoints has exactly fourteen
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion Chord Polar
open scoped ComplexConjugate

variable {h : ℕ} {p x : ℂ}

/-- Reflection about the pole axis fixes precisely the diametral endpoints. -/
theorem axis_fixed_iff (hx : ‖x‖ = 1) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    (p / conj p) / x = x ↔ partner p x = -x := by
  rw [div_eq_iff (unit_ne hx),diameter_iff hx hp ho,sq,eq_comm]

/-- More than twelve endpoints force a diameter, hence the reflection
preserves the regular polygon. The unique tangent that thirteen endpoints
would force cannot be fixed by the reflection. -/
theorem over_twelve (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hi : 12 < (ends h p).card) : (ends h p).card = 14 ∧ p / conj p ∈ roots h := by
  have hd : ∃ x ∈ ends h p, partner p x = -x := by
    by_contra! hno
    have hs : ends h p ⊆ hits h p := fun x hx =>
      mem_hits.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2,hno x hx⟩
    exact hi.not_ge ((card_le_card hs).trans (twelve hh hp ho))
  obtain ⟨x,hx,he⟩ := hd
  have hx' := (mem_filter.mp hx).1
  have ha : p / conj p ∈ roots h := by
    rw [←(diameter_iff (roots_unit hh hx') hp ho).mp he,sq]
    exact mul_mem_roots hh hx' hx'
  have hw : weight p (ends h p) ≤ 14 := weighted_all hh hp ho
  have hw' : Even (weight p (ends h p)) := by
    apply weight_even
    intro y hy
    obtain ⟨hy,hz⟩ := mem_filter.mp hy
    have ht : Through p (partner p y) y := by
      rw [Through,mul_comm (partner p y) y,add_comm (partner p y)]
      exact through_partner (roots_unit hh hy) ho
    have hv := ht.partner_eq (roots_unit hh hz) ho
    exact ⟨mem_filter.mpr ⟨hz,hv.symm ▸ hy⟩,hv⟩
  refine ⟨?_,ha⟩
  by_contra hno
  rw [Nat.even_iff] at hw'
  unfold weight at hw hw'
  have ht : ((ends h p).filter fun y => partner p y = y).card = 1 := by omega
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((ends h p).filter fun y => partner p y = y).card by omega)
  obtain ⟨hz,hp'⟩ := mem_filter.mp hy
  have hy' := (mem_filter.mp hz).1
  have hu := roots_unit hh hy'
  have hn := unit_ne hu
  have hs : (p / conj p) / y ∈ roots h := by
    rw [mem_roots hh,div_pow,(mem_roots hh).mp ha,(mem_roots hh).mp hy',div_one]
  have hq := through_partner hu ho
  rw [hp'] at hq
  have hf : partner p ((p / conj p) / y) = (p / conj p) / y :=
    (reflected hp hn hn hq).partner_eq (roots_unit hh hs) ho
  have hv : (p / conj p) / y = y := card_le_one.mp ht.le _
    (mem_filter.mpr ⟨mem_filter.mpr ⟨hs,by rwa [hf]⟩,hf⟩) _ hy
  have hneg := (axis_fixed_iff hu hp ho).mp hv
  exact hn (neg_eq_self.mp (hneg.symm.trans hp'))

theorem no_thirteen (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    (ends h p).card ≠ 13 := by
  intro h
  have := (over_twelve hh hp ho (by omega)).1
  omega

end Fu

end Directions.BandGap.Lift

