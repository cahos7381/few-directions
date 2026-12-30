/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticDisjoint
public import Lift30.Fields.ArithmeticPoleReduction

/-!
# Two opposite poles, including the odd-deficit correction
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



namespace External
open Chord _root_.Directions.Polar
variable {p : ℂ} {V : Finset ℂ}

namespace Shape
variable (o : Shape h A p true)
include o

theorem equality_symmetry (he : (codes (cloud A p true)).card+s=2*(cloud A p true).card)
    (hc : 8≤(Directions.roots h \ A).card+s) : ∀ x∈A, -x∈A := by
  by_contra! ha
  have := o.asymmetric he ha
  omega

theorem odd_drop (he : (codes (cloud A p true)).card+s=2*(cloud A p true).card)
    (hs : Odd s) : (Directions.roots h \ A).card+s≤7 := by
  by_contra! hn
  have := o.eight he
  have hu := card_sdiff_add_card_eq_card o.sub
  rw [card_roots o.pos] at hu
  have hodd : Odd A.card := by
    have := Nat.even_iff.mp (o.back rfl).1
    rw [Nat.odd_iff] at *
    omega
  obtain ⟨x,hx,hm⟩ := odd_asymmetric hodd (fun hx => unit_ne (o.unit _ hx) rfl)
  exact hm (o.equality_symmetry he hn _ hx)

theorem twin (he : (codes (cloud A p true)).card+s=2*(cloud A p true).card)
    (hs : 5≤s) : s=6 ∧ A=Directions.roots h ∧ Twin.Valid h p := by
  have hg : General (insert (-p) (insert p A)) := o.general
  have hp : p∈insert (-p) (insert p A) := mem_insert_of_mem (mem_insert_self ..)
  have hA : A⊆insert (-p) (insert p A) := (subset_insert ..).trans (subset_insert ..)
  have hc := o.card
  simp only [cloud,ite_true] at hc he
  have hsym : ∀ x∈A, -x∈A := by
    by_contra! ha
    have := Filling.asym_bound hg hp (mem_insert_self ..) o.nonzero o.off hA
      o.pos (o.back rfl).1 o.regular ha
    omega
  obtain ⟨h₁,h₂⟩ := paired_full hg hA hp (mem_insert_self ..) o.nonzero o.off
    o.pos (o.back rfl).1 o.regular (by omega) hsym
  have hh : 2<h := by
    have := o.dense
    rw [h₁,card_roots o.pos] at this
    omega
  rw [h₁] at hg he h₂
  have hv : Twin.Valid h p := ⟨hh,(o.back rfl).1,o.off,hg,h₂⟩
  have hm := hv.direction_count
  rw [card_lines,Twin.config] at hm
  exact ⟨by omega,h₁,hv⟩

theorem twin_caps (he : (codes (cloud A p true)).card+s=2*(cloud A p true).card) :
    (s≤4 ∧ (Directions.roots h \ A).card+s+s%2≤8) ∨
      (s=6 ∧ A=Directions.roots h ∧ Twin.Valid h p) := by
  rcases le_or_gt 5 s with hs|hs
  · exact Or.inr (o.twin he hs)
  refine Or.inl ⟨by omega,?_⟩
  rcases Nat.even_or_odd s with hv|hv
  · have := o.eight he
    rw [Nat.even_iff.mp hv]
    omega
  have := o.odd_drop he hv
  omega

end Shape

end External

end Directions.BandGap.Lift.Drop.Gram.Window
