module

public import Lift30.Background.Orders.SightEquation

/-!
# Counting the fibres of simple and squared direction quotients
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sight

open scoped Classical Pointwise
open Jet
variable {P A B S T U V W : Finset ℂ} {x y z a b c d e p q u v w : ℂ}
  {h m n k j l r s t L K : ℕ} {F : PlaneMap}

def bounded (S : Finset ℂ) (f : ℂ → ℂ) (k : ℕ) :=
  ∀ v, (S.filter fun x => f x=v).card ≤ k

def selected (S : Finset ℂ) (f : ℂ → ℂ) (U : Finset ℂ) :=
  S.filter fun x => f x ∈ U

theorem selected_size {f : ℂ → ℂ} (hb : bounded S f k) (U : Finset ℂ) :
    (selected S f U).card ≤ U.card*k := by
  have he : selected S f U ⊆ U.biUnion (fun v => S.filter fun x => f x=v) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨f x,he,mem_filter.mpr ⟨hx,rfl⟩⟩
  exact (card_le_card he).trans (card_biUnion_le_card_mul _ _ _ (fun v _ => hb v))

theorem inverse {f : ℂ → ℂ} (hi : Set.InjOn f ↑S) :
    bounded S (fun x => (f x)⁻¹) 1 := by
  intro v
  refine card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact hi hx hy (inv_injective (hx'.trans hy'.symm))

theorem inverse_sq {f : ℂ → ℂ} (hi : Set.InjOn f ↑S) :
    bounded S (fun x => ((f x)⁻¹)^2) 2 := by
  intro v
  let T := S.filter (fun x => ((f x)⁻¹)^2=v)
  rcases eq_empty_or_nonempty T with hT|⟨x,hx⟩
  · rw [show S.filter (fun x => ((f x)⁻¹)^2=v) = ∅ from hT]; simp
  have he : T ⊆ S.filter (fun y => (f y)⁻¹=(f x)⁻¹) ∪
                S.filter (fun y => (f y)⁻¹= -(f x)⁻¹) := by
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans (mem_filter.mp hx).2.symm) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hy,h⟩)
  exact (card_le_card he).trans ((card_union_le ..).trans
    (Nat.add_le_add (inverse hi _) (inverse hi _)))

def rat (a b x : ℂ) := fan a x / fan b x

def pair (S : Finset ℂ) (a b : ℂ) (U : Finset ℂ) :=
  selected S (rat a b) U ∪ selected S (fun x => (fan b x)⁻¹) U

theorem pair_size (U : Finset ℂ) (hr : bounded S (rat a b) 18)
    (hi : Set.InjOn (fan b) ↑S) : (pair S a b U).card ≤ U.card*19 := by
  have h := Nat.add_le_add (selected_size hr U) (selected_size (inverse hi) U)
  exact (card_union_le ..).trans (h.trans (by omega))

end Sight

end Directions
