module

public import Directions.Conic.WireWindow

/-!
# Two fixed branches per conic and edges between consecutive vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep Sweep.Equation Pencil
variable {H : Coeff} {Q : ℕ → ℂ} {F : ℕ → ℝ} {b₁ b₂ : Bool} {α β : ℝ} {f : Branch}

def formula (P X : Finset ℂ) : Coeff :=
  if h : Full P X then h.equation.choose else 0

theorem formula_spec (h : Full P X) : formula P X ≠ 0 ∧ X=locus P (formula P X) := by
  rw [formula,dite_eq_left h]
  exact h.equation.choose_spec

theorem eval_formula (h : Full P X) (hx : x∈X) : eval x (formula P X)=0 :=
  (mem_filter.mp ((formula_spec h).2 ▸ hx : x∈locus P (formula P X))).2

def rail (H : Coeff) (b : Bool) : Branch :=
  if H 2=0 then straight H else if b then up H else down H

theorem rail_sound (h : Full P X) (hp : p∈P) (hh : IsHit (rail (formula P X) b₁) p) :
    p∈X := by
  rw [(formula_spec h).2]
  refine mem_filter.mpr ⟨hp,?_⟩
  unfold rail at hh
  split at hh
  next he => exact ((simple he).mp hh).2
  next he =>
    apply real_hit he
    split at hh
    · exact .inl hh
    exact .inr hh

theorem hit_unique (hx : IsHit f x) (hy : IsHit f y) (he : x.re=y.re) : x=y := by
  apply Complex.ext he
  apply Real.exp_injective
  exact hx.symm.trans ((congrArg f.height he).trans hy)

def EmptyArc (P : Finset ℂ) (f : Branch) (x y : ℂ) :=
  IsHit f x ∧ IsHit f y ∧
    ∀ z∈P, IsHit f z → ¬(x.re<z.re ∧ z.re<y.re ∨ y.re<z.re ∧ z.re<x.re)

theorem EmptyArc.symm (h : EmptyArc P f x y) : EmptyArc P f y x :=
  ⟨h.2.1,h.1,fun z hz h' e => h.2.2 z hz h' e.symm⟩

def Lamp (P X : Finset ℂ) (x y : ℂ) :=
  (∃ t, Mark P X x y t ∨ Mark P X y x t) ∧
    ∃ b, EmptyArc P (rail (formula P X) b) x y

theorem Lamp.symm (h : Lamp P X x y) : Lamp P X y x := by
  obtain ⟨⟨t,ht⟩,b,hb⟩ := h
  exact ⟨⟨t,ht.symm⟩,b,hb.symm⟩

def lamps (P X : Finset ℂ) := X.filter fun x => ∃ y∈X, Lamp P X x y

theorem Mark.sep {t : Paint} (h : Mark P X x y t) : x≠y := by
  obtain ⟨Q,_,_,_,h⟩ := h
  rw [←h.first,←h.last]
  exact (h.distinct.ne (by decide) (by decide)).symm

theorem Lamp.sep (h : Lamp P X x y) : x≠y := by
  obtain ⟨_,h⟩ := h.1
  exact h.elim (fun h => h.sep) (fun h => h.sep.symm)

end Wiring

end Directions
