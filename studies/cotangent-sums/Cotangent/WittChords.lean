/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.WittCubic

/-!
# The two diagonals of the signed tangent pencil
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Cotangent

open Chord Polar
variable {p x y z w t u v a b c : ℂ} {V : Finset ℂ} {m h n j : ℕ}

namespace Witt
open Reduction
variable {κ : Type} [Field κ] [CharP κ 2] {ρ : Integers →+* κ}
variable {σ : ℂ ≃+* ℂ}
variable {a₀ b₀ c₀ d₁ e₀ v₀ w₀ s₀ t₀ : κ}

structure Pencil (ρ : Integers →+* κ) (σ : ℂ ≃+* ℂ) (p : ℂ) (m : ℕ) where
  U : Finset ℂ
  D : ℂ
  s : κ
  a : ℂ → ℂ
  v : ℂ → κ
  order : 0<m
  roots : U⊆Cotangent.roots (2*m)
  involution : ∀ x∈U, partner p x∈U ∧ partner p (partner p x)=x
  fixed : ∀ x∈U, partner p x≠x
  scalar : ∀ x∈U, a x+a (partner p x)=D
  reduced : ∀ x∈U, Red ρ (a x) (v x)
  sum : ∀ x∈U, v x+v (partner p x)=s
  inj : Set.InjOn v (U:Set ℂ)
  nonzero : ∀ x∈U, v x≠0
  avoid : ∀ x∈U, v x≠1
  s_ne : s≠0
  s_one : s+1≠0
  pos : ∀ x∈U, x^m=1 → positive σ (a x)
  neg : ∀ x∈U, x^m= -1 → negative σ (a x)

namespace Pencil
variable (o : Pencil ρ σ p m)
def part (i j : ℂ) := cell o.U id (partner p) m i j

omit [CharP κ 2] in
theorem split : (o.part 1 1).card + (o.part (-1) 1).card +
    ((o.part 1 (-1)).card + (o.part (-1) (-1)).card) = o.U.card := by
  have hh := cut (T:=o.U) (y:=partner p) o.order (fun x hx => o.roots (o.involution x hx).1)
  have hc (j : ℂ) : (o.part 1 j).card + (o.part (-1) j).card =
      (halfClass o.U (partner p) m j).card :=
    cut (y:=id) o.order (fun _ hx => o.roots (mem_filter.mp hx).1)
  rwa [hc,hc]

omit [CharP κ 2] in
theorem swap {i j : ℂ} (hx : x∈o.part i j) : partner p x∈o.part j i := by
  obtain ⟨hx,h₁,h₂⟩ := mem_cell.mp hx
  obtain ⟨hy,he⟩ := o.involution _ hx
  exact mem_cell.mpr ⟨hy,h₂,by rw [he];exact h₁⟩

omit [CharP κ 2] in
theorem symm (i j : ℂ) : (o.part i j).card=(o.part j i).card := by
  apply card_bij (fun x _ => partner p x)
  · exact fun _ h => o.swap h
  · intro x hx y hy e
    exact (o.involution _ (mem_cell.mp hx).1).2.symm.trans
      ((congrArg (partner p) e).trans (o.involution _ (mem_cell.mp hy).1).2)
  intro x hx
  exact ⟨_,o.swap hx,(o.involution _ (mem_cell.mp hx).1).2⟩

theorem first (hx : x∈o.part 1 1) :
    Red ρ (delta σ o.D) (o.s^3+(o.s+1)*(o.v x*o.v (partner p x))) := by
  obtain ⟨hx,h₁,h₂⟩ := mem_cell.mp hx
  have hy := (o.involution x hx).1
  have he := (diagonal_pos (o.reduced _ hx) (o.reduced _ hy) (o.pos _ hx h₁) (o.pos _ hy h₂)).change
  rwa [o.sum _ hx,o.scalar _ hx] at he

theorem second (hx : x∈o.part (-1) (-1)) :
    Red ρ (delta σ o.D) (o.s^4+o.s^3+o.s^2+(o.s+1)*(o.v x*o.v (partner p x))) := by
  obtain ⟨hx,h₁,h₂⟩ := mem_cell.mp hx
  have hy := (o.involution x hx).1
  have he := (diagonal_neg (o.reduced _ hx) (o.reduced _ hy) (o.neg _ hx h₁) (o.neg _ hy h₂)).change
  rwa [o.sum _ hx,o.scalar _ hx] at he

omit [CharP κ 2] in
theorem pair (hx : x∈o.U) (hy : y∈o.U)
    (hp : o.v x*o.v (partner p x) = o.v y*o.v (partner p y)) : y=x ∨ y=partner p x := by
  have he : (o.v y-o.v x)*(o.v y-o.v (partner p x))=0 := by
    linear_combination hp+o.v y*(o.sum y hy-o.sum x hx)
  rw [mul_eq_zero,sub_eq_zero,sub_eq_zero] at he
  exact he.imp (o.inj hy hx) (o.inj hy (o.involution _ hx).1)

theorem bounds : (o.part 1 1).card≤2 ∧ (o.part (-1) (-1)).card≤2 := by
  constructor
  · by_contra! hc
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<(o.part 1 1).card by omega)
    have hs : o.part 1 1⊆{x,partner p x} := by
      intro y hy
      have he := (o.first hx).unique (o.first hy)
      rw [mem_insert,mem_singleton]
      exact o.pair (mem_cell.mp hx).1 (mem_cell.mp hy).1
        (mul_left_cancel₀ o.s_one (add_left_cancel he))
    exact hc.not_ge ((card_le_card hs).trans card_le_two)
  by_contra! hc
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(o.part (-1) (-1)).card by omega)
  have hs : o.part (-1) (-1)⊆{x,partner p x} := by
    intro y hy
    have he := (o.second hx).unique (o.second hy)
    rw [mem_insert,mem_singleton]
    exact o.pair (mem_cell.mp hx).1 (mem_cell.mp hy).1
      (mul_left_cancel₀ o.s_one (add_left_cancel he))
  exact hc.not_ge ((card_le_card hs).trans card_le_two)

end Pencil

end Witt

end Cotangent
