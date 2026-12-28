module

public import Directions.NearMinimum.PhasePairs

/-!
# Partitioning the marked transversals by their periods

An odd divisor h of q divides the number of missing products exactly
when the selection is a lift of degree h. Lifting a primitive pattern
characterizes equality.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

variable {q h : ℕ} {S : Finset ℂ} {p : ℂ}

def stratum (q : ℕ) (p : ℂ) (h : ℕ) :=
  (markedSets q p).filter (fun S => (holes S q).card = h)

def multiples (q : ℕ) (p : ℂ) (h : ℕ) :=
  (markedSets q p).filter (fun S => h ∣ (holes S q).card)

theorem mem_stratum :
    S ∈ stratum q p h ↔ Marked S q p ∧ (holes S q).card = h := by
  rw [stratum,mem_filter,mem_markedSets]

theorem mem_multiples :
    S ∈ multiples q p h ↔ Marked S q p ∧ h ∣ (holes S q).card := by
  rw [multiples,mem_filter,mem_markedSets]

theorem primitive_iff : S ∈ stratum q p 1 ↔ Marked S q p ∧ Pattern S q := by
  rw [mem_stratum]
  exact ⟨fun ⟨hs,he⟩ => ⟨hs,hs.pattern he⟩,fun ⟨hs,h⟩ => ⟨hs,h.holes_card⟩⟩

theorem multiple_eq (ho : Odd h) :
    multiples (q*h) p h = (markedSets q (p^h)).image (lift h) := by
  ext S
  rw [mem_multiples,mem_image]
  constructor
  · rintro ⟨hs,he⟩
    obtain ⟨T,ht,hT⟩ := hs.descend ho he
    exact ⟨_,mem_markedSets.mpr ht,hT.symm⟩
  rintro ⟨T,ht,rfl⟩
  have hv := mem_markedSets.mp ht
  exact ⟨hv.raised ho,by rw [hv.toHalfSet.holes_size ho]; exact dvd_mul_left ..⟩

theorem stratum_eq (ho : Odd h) :
    stratum (q*h) p h = (stratum q (p^h) 1).image (lift h) := by
  ext S
  rw [mem_stratum,mem_image]
  constructor
  · rintro ⟨hs,he⟩
    obtain ⟨T,ht,hv,hT⟩ := hs.down ho he
    exact ⟨_,primitive_iff.mpr ⟨ht,hv⟩,hT.symm⟩
  rintro ⟨T,ht,rfl⟩
  obtain ⟨hs,hv⟩ := primitive_iff.mp ht
  exact ⟨hs.raised ho,by rw [hs.toHalfSet.holes_size ho,hv.holes_card,one_mul]⟩

theorem stratum_card (ho : Odd h) :
    (stratum (q*h) p h).card = (stratum q (p^h) 1).card := by
  rw [stratum_eq ho,card_image_of_injOn]
  exact fun _ hx _ hy => lift_injective ho.pos (mem_stratum.mp hx).1.units (mem_stratum.mp hy).1.units

theorem multiple_card (he : Even q) (hq : 2 ≤ q) (hp : p^q = -1) (hd : h ∣ q) (ho : Odd h) :
    (multiples q p h).card = 2^((q/h)/2-1) := by
  have ht : Even (q/h) := by
    have hh : Even (q/h*h) := by rw [Nat.div_mul_cancel hd];exact he
    exact (Nat.even_mul.mp hh).resolve_right (Nat.not_even_iff_odd.mpr ho)
  have hl : 2 ≤ q/h := by
    have := Nat.div_mul_cancel hd
    have hne : q/h ≠ 0 := by intro e;rw [e,zero_mul] at this;omega
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (even_iff_two_dvd.mp ht)
  have hu : (p^h)^(q/h) = -1 := by rw [← pow_mul,Nat.mul_div_cancel' hd,hp]
  have hh := multiple_eq (q := q/h) (p := p) ho
  rw [Nat.div_mul_cancel hd] at hh
  rw [hh,card_image_of_injOn,marked_count ht hl hu]
  exact fun _ hx _ hy => lift_injective ho.pos (mem_markedSets.mp hx).units (mem_markedSets.mp hy).units

end Phase

end Directions
