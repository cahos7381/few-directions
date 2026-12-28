module

public import Directions.NearMinimum.ShortRowsInvolute

/-!
# Exterior points at the boundary require both counts to be even
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Narrow
variable (c₀ : Narrow P I T s)
include c₀

theorem obstruction (hr : 3≤I.card) (hh : ¬OnConic P) :
    I.card < s+2 ∨ (I.card=s+2 ∧ Even I.card ∧ Even P.card) := by
  obtain ⟨X,h⟩ := c₀.hub hr
  have hx : ¬ P ⊆ X := fun hs => hh ((Subset.antisymm h.full.sub hs) ▸ h.full.conic)
  obtain ⟨p,hp⟩ := sdiff_nonempty.mpr hx
  have hu := c₀.bound h hp (by omega)
  rcases lt_or_ge I.card (s+2) with hb|hb
  · exact Or.inl hb
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<I.card by omega)
  obtain ⟨j,hj,h₁,h₂,h₃⟩ := c₀.equal_pair h hp hb hi
  exact Or.inr ⟨hu.antisymm hb,c₀.rows_even h hp hb,c₀.point_parity hi hj h₁ h₂ h₃⟩

theorem tight (hr : 3≤I.card) (h : I.card>s+2 ∨
    (s+2≤I.card ∧ (Odd I.card ∨ Odd P.card))) : OnConic P := by
  by_contra he
  have ht := c₀.obstruction hr he
  simp only [Nat.even_iff,Nat.odd_iff] at ht h
  omega

theorem at_one (hr : 5≤I.card) (hs : s≤3) : OnConic P := by
  apply c₀.tight (by omega)
  simp only [Nat.odd_iff]
  omega

end Narrow

end CompleteViews

end Directions
