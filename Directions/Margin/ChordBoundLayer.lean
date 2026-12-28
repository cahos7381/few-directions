module

public import Directions.Margin.ChordBoundSigns

/-!
# One or two arbitrary rotations, by residue class of the order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord.Universal

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}

def alongBound (h : ℕ) : ℕ := if Odd h then 12 else if 4 ∣ h then 72 else 56
def acrossBound (h : ℕ) : ℕ := if Odd h then 16 else if 4 ∣ h then 72 else 64
def bothBound (h : ℕ) : ℕ := 2 * alongBound h + 2 * acrossBound h

theorem bounded_coordinates (hF : ¬round F) (hr : 0 < r) (hh : 0 < h)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hx : ∀ p ∈ s, p.1 ∈ roots h) (hy : ∀ p ∈ s, p.2 ∈ roots h)
    (hl : ∀ p ∈ s, ‖F (a*p.1) - F (b*p.2)‖ = r) :
    (s.image coords).card ≤ 36 := by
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
  apply jamison_torsion_scaled_36 (e:=mean F) hh ht' h₁ h₂ h₃ ux uy
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  exact eq_coords F ha hb (hu p hp) (hv p hp) (hl p hp)

theorem universal_layer (hF : ¬round F) (hr : 0 < r) (hh : 0 < h)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hx : ∀ p ∈ s, p.1 ∈ roots h) (hy : ∀ p ∈ s, p.2 ∈ roots h)
    (hl : ∀ p ∈ s, ‖F (a*p.1) - F (b*p.2)‖ = r) :
    s.card ≤ if a=b then alongBound h else acrossBound h := by
  unfold alongBound acrossBound
  rcases Nat.even_or_odd h with he|ho
  · have hn := Nat.not_odd_iff_even.mpr he
    simp only [hn,↓reduceIte]
    by_cases hf : 4 ∣ h
    · have hc := bounded_coordinates hF hr hh ha hb hx hy hl
      have hd := (double_cover (fun p hp => unit_ne (roots_unit hh (hx p hp)))
        (fun p hp => unit_ne (roots_unit hh (hy p hp)))).trans (Nat.mul_le_mul_left 2 hc)
      simpa [hf] using hd
    have h2 : h = 2*(h/2) := by
      rw [even_iff_two_dvd] at he
      omega
    have ho : Odd (h/2) := by
      rw [Nat.odd_iff,even_iff_two_dvd] at *
      omega
    rw [h2] at hx hy
    have hc := even_odd_layer hF hr ho ha hb hx hy hl
    simp only [hf,↓reduceIte]
    by_cases hd : a=b
    · simpa [hd] using hc
    rw [ite_eq_right hd]
    exact hc.trans (by split <;> decide)
  simpa only [ho,↓reduceIte] using odd_layer hF hr ho ha hb hx hy hl

end Chord.Universal

end Directions
