module

public import Directions.Margin.ChordUniformOddLayers

/-!
# Power restrictions for the quotient and product on the centred rim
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


theorem odd_phase (ho : Odd h) : (I^h)^2 = -1 := by
  rw [pow_right_comm,I_sq,ho.neg_pow,one_pow]

theorem rim_phase (ho : Odd h) (hx : x ∈ rim h) (hy : y ∈ rim h) :
    (x/y)^h = 1 ∧ ((x*y)^h = 1 ∨ (x*y)^h = -1) ∨
    ((x/y)^h)^2 = -1 ∧ (x*y)^h = I^h := by
  have he := odd_phase ho
  rw [div_pow,mul_pow]
  rcases (mem_rim ho.pos).mp hx with hx|hx <;>
    rcases (mem_rim ho.pos).mp hy with hy|hy <;> rw [hx,hy]
  · simp
  · exact Or.inr ⟨by rw [one_div,inv_pow,he];norm_num,one_mul _⟩
  · exact Or.inr ⟨by rwa [div_one],mul_one _⟩
  · exact Or.inl ⟨div_self (pow_ne_zero _ I_ne_zero),Or.inr (by rwa [← sq])⟩

theorem rim_coordinates (hF : ¬round F) (hr : 0 < r) (ho : Odd h)
    (hx : ∀ p ∈ s, p.1 ∈ rim h) (hy : ∀ p ∈ s, p.2 ∈ rim h)
    (he : ∀ p ∈ s, ‖F p.1 - F p.2‖ = r) : (s.image coords).card ≤ 28 := by
  have ht : conj (tilt F) ≠ 0 := by simpa using tilt_ne hF
  apply jamison_torsion_rim_28 (e:=mean F) (D:=(↑(r^2) : ℂ)) ho.pos ho
    (neg_ne_zero.mpr (tilt_ne hF)) (neg_ne_zero.mpr ht) (by positivity)
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact rim_phase ho (hx p hp) (hy p hp)
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  have hh : ‖F (1*p.1) - F (1*p.2)‖ = r := by simpa using he p hp
  simpa using eq_coords F norm_one norm_one (rim_unit ho.pos (hx p hp))
    (rim_unit ho.pos (hy p hp)) hh

end Chord

end Directions
