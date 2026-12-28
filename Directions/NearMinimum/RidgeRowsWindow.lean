module

public import Directions.NearMinimum.RidgeRowsRecover

/-!
# Three forbidden entries in each row and each column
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
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}

def Supports (A X W : Finset G) (e : G × G) :=
  ∀ a ∈ A, ∀ x ∈ X, a*x ∉ W → x=a ∨ x=e.1*a ∨ x=e.2*a

namespace Supports
variable (hs : Supports A' X' W' e₀)
include hs

theorem left (ha : a' ∈ A') : (translate a' X' \ W').card ≤ 3 := by
  let B : Finset G := {a',e₀.1*a',e₀.2*a'}
  have ht : translate a' X' \ W' ⊆ translate a' B := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_translate_iff.mp hz
    apply mem_translate
    simpa only [B,mem_insert,mem_singleton] using hs a' ha x hx hz'
  have hu := card_le_card ht
  rw [card_translate] at hu
  exact hu.trans card_le_three

theorem right (hx : x' ∈ X') : (translate x' A' \ W').card ≤ 3 := by
  let B : Finset G := {x',x'/e₀.1,x'/e₀.2}
  have ht : translate x' A' \ W' ⊆ translate x' B := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_translate_iff.mp hz
    apply mem_translate
    simp only [B,mem_insert,mem_singleton]
    rw [mul_comm] at hz'
    rcases hs a ha x' hx hz' with h|h|h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl (by rw [h,mul_div_cancel_left]))
    exact Or.inr (Or.inr (by rw [h,mul_div_cancel_left]))
  have hu := card_le_card ht
  rw [card_translate] at hu
  exact hu.trans card_le_three

theorem holes (hz : z' ∉ W') (hsq : SquareBound G) :
    (A'.filter (fun a => z'/a ∈ X')).card ≤ 6 := by
  let S : Finset G := {z',z'/e₀.1,z'/e₀.2}
  let f (x : G) := A'.filter (fun a => a*a=x)
  have ht : A'.filter (fun a => z'/a ∈ X') ⊆ S.biUnion f := by
    intro a ha
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    refine mem_biUnion.mpr ⟨a*a,?_,mem_filter.mpr ⟨ha,rfl⟩⟩
    simp only [S,mem_insert,mem_singleton]
    rcases hs a ha _ hx (by rwa [mul_div_cancel]) with h|h|h
    · exact Or.inl ((div_eq_iff_eq_mul.mp h).symm)
    · exact Or.inr (Or.inl (by rw [div_eq_iff_eq_mul.mp h,mul_assoc,mul_div_cancel_left]))
    exact Or.inr (Or.inr (by rw [div_eq_iff_eq_mul.mp h,mul_assoc,mul_div_cancel_left]))
  have hh : S.card ≤ 3 := card_le_three
  apply (card_le_card ht).trans
  exact (card_biUnion_le_card_mul S f 2 (fun x _ =>
    hsq _ x (fun _ ha => (mem_filter.mp ha).2))).trans (Nat.mul_le_mul_right 2 hh)

theorem cover (hsq : SquareBound G) : Cover A' X' W' 3 :=
  ⟨fun _ ha => hs.left ha,fun _ hx => hs.right hx,fun _ hz => hs.holes hz hsq⟩

end Supports

end Board

end CompleteViews

end Directions
