module

public import Directions.Margin.JamisonOddTorus
public import Directions.Margin.JamisonDistanceBound

/-!
# A fixed distance occurs in at most twelve same-layer or sixteen cross-layer ordered pairs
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

theorem odd_coordinates (hF : ¬round F) (hr : 0 < r) (ho : Odd h)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hx : ∀ p ∈ s, p.1 ∈ roots h) (hy : ∀ p ∈ s, p.2 ∈ roots h)
    (he : ∀ p ∈ s, ‖F (a*p.1) - F (b*p.2)‖ = r) :
    (s.image coords).card ≤ if a=b then 12 else 16 := by
  have hh := ho.pos
  simp only [← div_eq_one_iff_eq (unit_ne hb)]
  have hu := fun p hp => roots_unit hh (hx p hp)
  have hv := fun p hp => roots_unit hh (hy p hp)
  have ht := mul_ne_zero (unit_ne ha) (unit_ne hb)
  have hn := tilt_ne hF
  have hc : conj (tilt F) ≠ 0 := by simpa
  apply jamison_torsion_scaled_odd (u:=a/b) (e:=mean F) (D:=(↑(r^2) : ℂ)) hh ho
    (div_ne_zero (unit_ne ha) (unit_ne hb))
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

theorem odd_layer (hF : ¬round F) (hr : 0 < r) (ho : Odd h)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hx : ∀ p ∈ s, p.1 ∈ roots h) (hy : ∀ p ∈ s, p.2 ∈ roots h)
    (he : ∀ p ∈ s, ‖F (a*p.1) - F (b*p.2)‖ = r) :
    s.card ≤ if a=b then 12 else 16 := by
  have h₀ := odd_coordinates hF hr ho ha hb hx hy he
  rwa [single_cover (roots_separate ho) hx
    (fun p hp => unit_ne (roots_unit ho.pos (hx p hp)))
    (fun p hp => unit_ne (roots_unit ho.pos (hy p hp)))] at h₀

end Chord

end Directions
