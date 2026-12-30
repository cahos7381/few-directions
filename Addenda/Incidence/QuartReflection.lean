module

public import Addenda.Incidence.QuartMany

/-!
# The reflected configuration gives the conjugate code
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Quartic

open Generic Tangencies Spectrum
variable {P O A B X Y Z U : Finset ℂ} {n h k d m j : ℕ} {p q r u v w x y z t : ℂ}
variable {e f : ℂ → ℤ} {F T : Finset (Finset ℂ)} {D : Set (Finset ℂ)}

open Symmetry

theorem conj_config (hh : 0 < h) (p : ℂ) :
    (Twin.config h p).image (reflection 1) = Twin.config h (conj p) := by
  have hr : (roots h).image (reflection 1) = roots h := by
    apply eq_of_subset_of_card_le
    · apply image_subset_iff.mpr
      intro x hx
      rw [reflection_apply one_ne_zero,one_mul]
      exact Phase.conj_root hh hx
    rw [card_image_of_injective _ (reflection 1).injective]
  rw [Twin.config,Twin.config,image_insert,image_insert,hr,reflection_apply one_ne_zero,
    reflection_apply one_ne_zero,one_mul,one_mul,map_neg]

theorem conj_seat (hh : 0 < h) (p : ℂ) : seat h (conj p) = seat h p := by
  have he : atOne (conj p) = conj (atOne p) := by simp [atOne,Spectrum.meet]
  rw [seat,seat,he,←conj_config hh,affineClass_image]

theorem realize_code (hh : 40 < h) (hv : Even h) (hp : p ∈ newCodes h) :
    ∃ u, Hidden.Pair (Twin.config h u) (roots h) u h ∧ code u=p := by
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  obtain ⟨ht,_⟩ := mem_erase.mp hu
  obtain ⟨t,h₁,_⟩ := convex hh hv ht hn
  exact ⟨point u t,general hh hv ht hn h₁,(tangent (by omega : 0<h) hv ht hn (mem_sdiff.mp h₁).1).1⟩

theorem conjugate (hh : 40 < h) (hv : Even h) (hp : p ∈ newCodes h) :
    conj p ∈ newCodes h ∧ p ≠ conj p := by
  obtain ⟨u,a,rfl⟩ := realize_code hh hv hp
  obtain ⟨he,hn⟩ := mem_sdiff.mp hp
  have hg := a.gen.image_affine (reflection 1)
  rw [conj_config a.pos] at hg
  have b := Spectrum.good hh hv hg (by simpa using a.nz) (by simpa using a.off)
  have ht := count_affine (Twin.config h u) (reflection 1) 6
  rw [conj_config a.pos,Spectrum.full b,Spectrum.full a,conj_code] at ht
  have h₁ : conj (code u) ∉ roots h := fun h => hn (by simpa using Phase.conj_root a.pos h)
  refine ⟨mem_sdiff.mpr ⟨extra_iff.mp ?_,h₁⟩,?_⟩
  · rw [Nat.add_left_cancel ht]
    exact extra_iff.mpr he
  intro eq
  apply hn
  have hs := unit_conj (code_norm a.nz)
  rw [←eq,←pow_two] at hs
  rw [mem_roots a.pos]
  obtain ⟨k,hk⟩ := even_iff_two_dvd.mp hv
  rw [hk,pow_mul,hs,one_pow]

end Quartic

end Trace

end Directions
