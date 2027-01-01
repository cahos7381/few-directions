/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Multiplicative.CGWulffWords
public import Profile31.Algebraic.CGAlgBoxes

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Simultaneous control of the translated layers. -/

namespace ComplexGap

namespace Wulff

open scoped Topology

open Algebraic

variable {d r n H : ℕ} {q : Fin d → ℂˣ} {S : Finset Chart} {B : Finset ℂ}

def Inner (S : Finset Chart) (q : Fin d → ℂˣ) (n H : ℕ) (B : Finset ℂ) :=
  ∀ g∈S,∀ u∈levels q (n+1), H*(B.image (·+g.2/u) \ B).card ≤ B.card

namespace Data

variable (D : Data S q r)

theorem inner (hB : Moves B (B.card/(D.c*H)) (directions q D.w (D.m+(n+1)))) :
    Inner S q n H B := by
  intro g hg u hu
  have hh := Two.scale_word (D.words g hg) u⁻¹
  have hm : Moves B (B.card/(D.c*H)) ((directions q D.w D.m).image (u⁻¹*·)) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    rw [←div_eq_inv_mul]
    exact hB _ (divide hu hp)
  have ht := (hh.shift hm).2
  rw [←div_eq_inv_mul] at ht
  apply (Nat.mul_le_mul_left H ht).trans
  rw [←mul_assoc,mul_comm H D.c]
  exact Nat.mul_div_le _ _

theorem seed (n : ℕ) (hH : 1≤H) :
    ∃ B : Finset ℂ, 0∈B ∧ B.card≤(D.c*H)^(r*(D.m+(n+1)+d).choose d) ∧
      Inner S q n H B := by
  have hp := Nat.mul_pos D.pos hH
  obtain ⟨B,h₀,hb,hm⟩ := Algebraic.additive (directions q D.w (D.m+(n+1))) hp
  exact ⟨B,h₀,hb.trans (Nat.pow_le_pow_right hp (card_directions ..)),D.inner hm⟩

end Data

end Wulff

end ComplexGap

end Directions.Critical
