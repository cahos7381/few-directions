module

public import Directions.Margin.JamisonLiftTorus
public import Directions.Margin.JamisonOddDistance

/-!
# Coordinate counts at even orders in one or two separated layers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}


def alongBound (h : ℕ) : ℕ := if Odd h then 12 else if 4 ∣ h then 96 else 64
def acrossBound (h : ℕ) : ℕ := if Odd h then 16 else if 4 ∣ h then 76 else 64
def bothBound (h : ℕ) : ℕ := 2 * alongBound h + 2 * acrossBound h

theorem even_coordinates (hF : ¬round F) (hr : 0 < r) (hh : 0 < h) (he : Even h)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hsep : a ≠ b → ((a/b)^h)^2 ≠ 1)
    (hx : ∀ p ∈ s, p.1 ∈ roots h) (hy : ∀ p ∈ s, p.2 ∈ roots h)
    (hl : ∀ p ∈ s, ‖F (a*p.1) - F (b*p.2)‖ = r) :
    (s.image coords).card ≤ if 4 ∣ h then (if a=b then 48 else 38) else 32 := by
  have hu := fun p hp => roots_unit hh (hx p hp)
  have hv := fun p hp => roots_unit hh (hy p hp)
  have ht := mul_ne_zero (unit_ne ha) (unit_ne hb)
  have hn := tilt_ne hF
  have hc : conj (tilt F) ≠ 0 := by simpa
  have h₁ := neg_ne_zero.mpr (mul_ne_zero hn ht)
  have h₂ := neg_ne_zero.mpr (div_ne_zero hc ht)
  have h₃ : (↑(r^2) : ℂ) ≠ 0 := by positivity
  have ux : ∀ q ∈ s.image coords, q.1 ∈ roots h := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    rw [coords,mem_roots hh,div_pow,(mem_roots hh).mp (hx p hp),(mem_roots hh).mp (hy p hp),div_one]
  have uy : ∀ q ∈ s.image coords, q.2 ∈ roots h := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    rw [coords,mem_roots hh,mul_pow,(mem_roots hh).mp (hx p hp),(mem_roots hh).mp (hy p hp),mul_one]
  have ht' : ‖a/b‖ = 1 := by simp [ha,hb]
  split
  · split
    · apply jamison_torsion_scaled_48 (e:=mean F) hh ht' h₁ h₂ h₃ ux uy
      intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      exact eq_coords F ha hb (hu p hp) (hv p hp) (hl p hp)
    next hneq =>
      apply jamison_torsion_scaled_even_38 (e:=mean F) hh he ht' (hsep hneq) h₁ h₂ h₃ ux uy
      intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      exact eq_coords F ha hb (hu p hp) (hv p hp) (hl p hp)
  next hn4 =>
    have h2 : h = 2*(h/2) := by
      rw [even_iff_two_dvd] at he
      omega
    have ho : Odd (h/2) := by
      rw [Nat.odd_iff,even_iff_two_dvd] at *
      omega
    rw [h2] at ux uy
    apply jamison_torsion_scaled_twice (e:=mean F) ho (unit_ne ht') h₁ h₂ h₃ ux uy
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact eq_coords F ha hb (hu p hp) (hv p hp) (hl p hp)

end Chord

end Directions
