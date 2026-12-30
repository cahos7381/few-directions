module

public import Addenda.Incidence.QuartRecover

/-!
# Rotating to the first contact on a complete polygon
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

open Chord

theorem into_panel (a : Hidden.Pair P (roots h) p h) (hm : (lines P).card+4=2*P.card)
    (hn : count P 6 ∉ highLow h) : affineClass P ∈ panel h := by
  have hp : code p ∉ roots h := fun he => hn (by rw [value_old a he];simp [highLow])
  have hs := shares a hm
  rw [ite_eq_right hp] at hs
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Polar.shared h p (roots h)).card by omega)
  obtain ⟨hr,ht⟩ := shared_full a hx
  have hu := roots_unit a.pos hr
  have hz := unit_ne hu
  have hi := inv_mem_roots a.pos hr
  have hnz := inv_ne_zero hz
  have hv := roots_unit a.pos hi
  have ha : Touch (x⁻¹*p) 1 := by
    have hh := Solo.rotate_through hv ht
    rwa [inv_mul_cancel₀ hz] at hh
  have he : P = Twin.config h p := a.eq
  let F := multiplyBy x⁻¹ hnz
  have hf : P.image F = Twin.config h (x⁻¹*p) := by
    rw [he]
    exact Twin.rotate_config a.pos hi hnz p
  have hg := a.gen.image_affine F
  rw [hf] at hg
  have hc := mul_ne_zero hnz a.nz
  have hb := Spectrum.good a.large a.even hg hc (by rw [norm_mul,hv,one_mul];exact a.off)
  have ht' : count (Twin.config h (x⁻¹*p)) 6 = count P 6 := by rw [←hf,count_affine]
  have hq : code (x⁻¹*p) ∉ roots h := by
    intro h
    apply hn
    rw [←ht',value_old hb h];simp [highLow]
  have h₁ : extra (roots h) (code (x⁻¹*p)) ≠ 0 := by
    intro h
    apply hn
    rw [←ht',Spectrum.full hb,h,add_zero];simp [highLow]
  exact mem_image.mpr ⟨_,mem_sdiff.mpr ⟨extra_iff.mp h₁,hq⟩,by
    rw [seat,place hc ha,←hf,affineClass_image]⟩

end Quartic

end Trace

end Directions
