module

public import Directions.Margin.JamisonFourTorus
public import Directions.Margin.JamisonUniversalFrequency

/-!
# Four phase classes compete for a single distance level
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord.Four

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}

open Universal hiding frequency frequency_bounds FrequencyLaw frequency_principal principal_frequency_law conic_frequency_law uniform_frequency_law


def classOf (s : Finset (ℂ × ℂ)) (h : ℕ) (u v : ℂ) :=
  s.filter fun p => p.1^h=u^h ∧ p.2^h=v^h

theorem phases (hh : 0 < h) (hs : P ⊆ layers g h 2) (hx : x ∈ P) :
    x^h=1 ∨ x^h=g^h := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp (two_layers_sub g h (hs hx))
  rw [mul_pow,(mem_roots hh).mp hb,mul_one]
  rcases mem_insert.mp ha with rfl|ha
  · exact Or.inl (one_pow _)
  exact Or.inr (by rw [mem_singleton.mp ha])

theorem cover (hh : 0 < h) (hg : ‖g‖ = 1) (hs : P ⊆ layers g h 2)
    (ht : s ⊆ P ×ˢ P) :
    let D := s.image coords
    D ⊆ classOf D h 1 1 ∪ classOf D h 1 (g^2) ∪ classOf D h g g ∪ classOf D h (g⁻¹) g := by
  intro D p hp
  have hd := hp
  obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_image.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp (ht he)
  have hn := pow_ne_zero h (unit_ne hg)
  simp only [mem_union,classOf,mem_filter,hd,true_and]
  rcases phases hh hs hx with hu|hu <;> rcases phases hh hs hy with hv|hv <;>
    simp [coords,div_pow,mul_pow,hu,hv,hn,←pow_mul,←sq,Nat.mul_comm]

end Chord.Four

end Directions
