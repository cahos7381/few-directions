module

public import Addenda.Limits.BandGapPolygonCoherent

/-!
# Exact orders of enlargements partition the divisors of the order ratio
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Turn Turn.Span Phase

variable {P A B S T U : Finset ℂ} {m n h k l d N : ℕ} {x y z : ℂ} {F G : PlaneMap}


theorem whole_extension_test (hp : 5 ≤ P.card) (ha : WholePolygon A m)
    (hs : P ⊆ A) (ht : P ⊆ T) : FitsOrder T m ↔ T ⊆ A := by
  refine ⟨fun hf => ?_,whole_fits ha⟩
  obtain ⟨B,⟨hb,hb'⟩,_⟩ := (whole_extension_iff (hp.trans (card_le_card ht)) ha.1).mpr hf
  rwa [whole_unique hp hb ha (ht.trans hb') hs] at hb'

theorem polygon_factor (hp : 5 ≤ P.card) (ho : ExactOrder P h) (hk : 0 < k)
    (ht : P ⊆ T) : FitsOrder T (h*k) ↔ ∃ d ∈ k.divisors, ExactOrder T (h*d) := by
  constructor
  · intro hf
    obtain ⟨l,hl⟩ := hf.least (Nat.mul_pos ho.1 hk) (hp.trans (card_le_card ht))
    have hg : FitsOrder P l := by
      obtain ⟨F,hF⟩ := hl.fits
      exact ⟨F,(image_mono F ht).trans hF⟩
    obtain ⟨d,rfl⟩ := (ho.2 _ hl.1).mp hg
    have hd := (hl.2 _ (Nat.mul_pos ho.1 hk)).mp hf
    exact ⟨d,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left ho.1 hd,hk.ne'⟩,hl⟩
  rintro ⟨d,hd,he⟩
  exact (he.2 _ (Nat.mul_pos ho.1 hk)).mpr (Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hd).1)

theorem polygon_factor_unique (hh : 0 < h)
    (he : ExactOrder T (h*d)) (hf : ExactOrder T (h*k)) : d = k := by
  exact Nat.eq_of_mul_eq_mul_left hh
    (le_antisymm (he.min hf.1 hf.fits) (hf.min he.1 he.fits))

end BandGap

end Directions
