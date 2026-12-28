module

public import Directions.Margin.JamisonNarrowTorus
public import Directions.Margin.JamisonDistanceMinimum

/-!
# Uniform distance bound on a product of two prescribed layers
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

theorem layer_coordinates (hF : ¬round F) (hr : 0 < r) (hh : 0 < h)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hx : ∀ p ∈ s, p.1 ∈ roots h) (hy : ∀ p ∈ s, p.2 ∈ roots h)
    (he : ∀ p ∈ s, ‖F (a*p.1) - F (b*p.2)‖ = r) :
    (s.image coords).card ≤ 72 := by
  have hu := fun p hp => roots_unit hh (hx p hp)
  have hv := fun p hp => roots_unit hh (hy p hp)
  have ht := mul_ne_zero (unit_ne ha) (unit_ne hb)
  have hn := tilt_ne hF
  have hc : conj (tilt F) ≠ 0 := by simpa
  apply jamison_torsion_scaled_72 (u:=a/b) (e:=mean F) (D:=(↑(r^2) : ℂ)) hh
    (by simp [ha,hb])
    (neg_ne_zero.mpr (mul_ne_zero hn ht)) (neg_ne_zero.mpr (div_ne_zero hc ht)) (by positivity)
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    rw [coords,mem_roots hh,div_pow,(mem_roots hh).mp (hx p hp),(mem_roots hh).mp (hy p hp),div_one]
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    rw [coords,mem_roots hh,mul_pow,(mem_roots hh).mp (hx p hp),(mem_roots hh).mp (hy p hp),mul_one]
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  exact eq_coords F ha hb (hu p hp) (hv p hp) (he p hp)

end Chord

end Directions
