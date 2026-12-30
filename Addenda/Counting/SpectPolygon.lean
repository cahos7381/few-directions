module

public import Addenda.Counting.SpectLock

/-!
# Two principal counts and the additional values for a free axis
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical
open Cardinal

namespace Spectrum

variable {O P A B X : Finset ℂ} {D : Set (Finset ℂ)} {h n m k j d r : ℕ}
variable {p q u v x y z t w : ℂ}

open Chord

def floorCount (h : ℕ) := (h/2).choose 2

def highLow (h : ℕ) : Finset ℕ := {floorCount h,Triple.value h}

def newCodes (h : ℕ) := ((axes (roots h)).image code) \ roots h

def variants (h : ℕ) := insert (floorCount h) ((newCodes h).image
  fun q => floorCount h + extra (roots h) q)

def allowed (h d : ℕ) : Finset ℕ := if d = 4 then highLow h else if d=3 then variants h else ∅

def classes (n d m : ℕ) : Set (Set (Finset ℂ)) := {D | ∃ P A : Finset ℂ,
  P.card=n ∧ General P ∧ (lines P).card+d=2*n ∧ A ⊆ P ∧ OnConic A ∧ P.card=A.card+2 ∧
    twoAway P ∧ count P 6=m ∧ affineClass P=D}

theorem both_full (hh : 0 < h) (hv : Even h) : both (roots h) = roots h :=
  Subset.antisymm (double hh hv (Subset.refl _)) subset_union_left

theorem diameters_full (hh : 0 < h) (hv : Even h) : (diameters (roots h)).card = h/2 := by
  have hz : 0 ∉ roots h := fun hx => unit_ne (roots_unit hh hx) rfl
  have ht := core_size hz
  rw [Triple.full_core hh hv,card_roots hh] at ht
  omega

theorem full (a : Hidden.Pair P (roots h) p h) :
    count P 6 = floorCount h + extra (roots h) (code p) := by
  rw [(as_pair a).formula (by rw [card_roots a.pos];have := a.large;omega) (out_pair a),
    diameters_full a.pos a.even,floorCount]

theorem extra_iff : extra A q ≠ 0 ↔ q ∈ (axes A).image code := by
  rw [extra,←Nat.pos_iff_ne_zero,card_pos,mem_image]
  constructor
  · rintro ⟨X,hX⟩
    obtain ⟨hx,hn,hp⟩ := mem_filter.mp hX
    exact ⟨_,mem_erase.mpr ⟨hn,mem_image_of_mem _ hx⟩,hp⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨hn,hx⟩ := mem_erase.mp hx
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hx
  exact ⟨X,mem_filter.mpr ⟨hX,hn,rfl⟩⟩

theorem listed (a : Hidden.Pair P (roots h) p h) (hp : code p ∉ roots h) :
    count P 6 ∈ variants h := by
  rw [full a,variants,mem_insert]
  by_cases he : extra (roots h) (code p) = 0
  · exact Or.inl (by rw [he,add_zero])
  exact Or.inr (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨extra_iff.mp he,hp⟩,rfl⟩)

end Spectrum

end Trace

end Directions
