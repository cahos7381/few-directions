module

public import Directions.Margin.ChordUniformCoords

/-!
# When the quotient and product determine the ordered pair uniquely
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

def NoOpposites (P : Finset ℂ) : Prop := ∀ x ∈ P, -x ∉ P

theorem NoOpposites.squares (hp : NoOpposites P) (hx : x ∈ P) (hy : y ∈ P)
    (he : x^2 = y^2) : x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|rfl
  · exact he
  exact False.elim (hp y hy hx)

theorem roots_separate (ho : Odd h) : NoOpposites (roots h) := by
  intro x hx hy
  have ht := (mem_roots ho.pos).mp hy
  rw [ho.neg_pow,(mem_roots ho.pos).mp hx] at ht
  norm_num at ht

theorem coords_square (x : ℂ) (hy : y ≠ 0) :
    (coords (x,y)).1 * (coords (x,y)).2 = x^2 := by
  simp only [coords]
  field_simp

theorem single_cover (hp : NoOpposites P) (hP : ∀ p ∈ s, p.1 ∈ P)
    (hx : ∀ p ∈ s, p.1 ≠ 0) (hy : ∀ p ∈ s, p.2 ≠ 0) :
    (s.image coords).card = s.card := by
  apply card_image_of_injOn
  intro p h q t he
  have hs : p.1^2 = q.1^2 := by
    rw [← coords_square p.1 (hy p h),← coords_square q.1 (hy q t)]
    change (coords p).1 * (coords p).2 = (coords q).1 * (coords q).2
    rw [he]
  have h₁ := hp.squares (hP p h) (hP q t) hs
  have h₂ : p.1 * p.2 = q.1 * q.2 := congrArg Prod.snd he
  exact Prod.ext h₁ (mul_left_cancel₀ (hx q t) (by rwa [h₁] at h₂))

def layerBound (h : ℕ) := if Odd h then 72 else 144

theorem layer_bound_le (h : ℕ) : layerBound h ≤ 144 := by
  unfold layerBound
  split <;> decide

theorem layer_limit (hF : ¬round F) (hr : 0 < r) (hh : 0 < h)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hx : ∀ p ∈ s, p.1 ∈ roots h) (hy : ∀ p ∈ s, p.2 ∈ roots h)
    (he : ∀ p ∈ s, ‖F (a*p.1) - F (b*p.2)‖ = r) :
    s.card ≤ layerBound h := by
  have hc := layer_coordinates hF hr hh ha hb hx hy he
  have hu := fun p hp => unit_ne (roots_unit hh (hx p hp))
  have hv := fun p hp => unit_ne (roots_unit hh (hy p hp))
  unfold layerBound
  split
  · next ho => rwa [single_cover (roots_separate ho) hx hu hv] at hc
  exact (double_cover hu hv).trans (Nat.mul_le_mul_left 2 hc)

end Chord

end Directions
