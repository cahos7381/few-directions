/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftChoices

/-!
# Four choices with clean labels and separated times at the center
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Incidence

open MeasureTheory Topology Function Rank
open Directions.LatticeGap

variable {g : Tail.Grid ℤ} {X U Y Z E : Finset ℤ} {x u y z : ℤ} {n m B : ℕ}


abbrev Four := ℤ × ℤ × ℤ × ℤ

def survivors (g : Tail.Grid ℤ) (n B : ℕ) (E X U Y Z : Finset ℤ) : Finset Four :=
  chain X fun x =>
  chain (U \ ban g n E x) fun u =>
  chain (Y \ (ban g n E x ∪ ban g n E u ∪ ban g n (band B (g.hit x u)) x)) fun y =>
    Z \ (ban g n E x ∪ ban g n E u ∪ ban g n E y ∪
          ban g n (band B (g.hit x u)) x ∪ ban g n (band B (g.hit x y)) x)

theorem survive_many (g : Tail.Grid ℤ) (n : ℕ) (hB : 2*B+1 ≤ m) (hE : E.card ≤ m)
    (hX : 6*m ≤ X.card) (hU : 6*m ≤ U.card) (hY : 6*m ≤ Y.card) (hZ : 6*m ≤ Z.card) :
    m^4 ≤ (survivors g n B E X U Y Z).card := by
  have h₁ (i : ℤ) := (ban_small g n E i).trans hE
  have h₂ (i j : ℤ) := (ban_small g n (band B (g.hit i j)) i).trans
    ((band_small _ _).trans hB)
  rw [show m^4 = m*(m*(m*m)) by ring]
  refine chain_lower (by omega : m ≤ X.card) fun x _ =>
    chain_lower (remove_small hU ((h₁ x).trans (by omega))) fun u _ =>
    chain_lower (remove_small hY ?_) fun y _ => remove_small hZ ?_
  · refine (card_union_le ..).trans ((Nat.add_le_add ((card_union_le ..).trans
      (Nat.add_le_add (h₁ x) (h₁ u))) (h₂ x u)).trans (by omega))
  refine (card_union_le ..).trans ((Nat.add_le_add ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
      (Nat.add_le_add (h₁ x) (h₁ u))) (h₁ y))) (h₂ x u))) (h₂ x y)).trans (by omega))

structure Good (g : Tail.Grid ℤ) (n B : ℕ) (E : Finset ℤ) (x u y z : ℤ) : Prop where
  xu : u ∉ ban g n E x
  xy : y ∉ ban g n E x
  xz : z ∉ ban g n E x
  uy : y ∉ ban g n E u
  uz : z ∉ ban g n E u
  yz : z ∉ ban g n E y
  uy' : y ∉ ban g n (band B (g.hit x u)) x
  uz' : z ∉ ban g n (band B (g.hit x u)) x
  yz' : z ∉ ban g n (band B (g.hit x y)) x

theorem survivor (h : (x,u,y,z) ∈ survivors g n B E X U Y Z) :
    x ∈ X ∧ u ∈ U ∧ y ∈ Y ∧ z ∈ Z ∧ Good g n B E x u y z := by
  simp only [survivors,chain_mem] at h
  obtain ⟨hx,hu,hy,hz⟩ := h
  obtain ⟨hu,hxu⟩ := mem_sdiff.mp hu
  obtain ⟨hy,h₁⟩ := mem_sdiff.mp hy
  obtain ⟨hz,h₂⟩ := mem_sdiff.mp hz
  simp only [mem_union,not_or] at h₁ h₂
  obtain ⟨⟨hxy,huy⟩,ha⟩ := h₁
  obtain ⟨⟨⟨⟨hxz,huz⟩,hyz⟩,hb⟩,hc⟩ := h₂
  exact ⟨hx,hu,hy,hz,hxu,hxy,hxz,huy,huz,hyz,ha,hb,hc⟩

end Directions.BandGap.Lift.Incidence
