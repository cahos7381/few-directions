module

public import Directions.NearMinimum.Observations
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Three-layer graph for a small difference set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Progressions

open Dilations
open scoped Classical Pointwise

variable {P X Y D U A S B : Finset ℂ} {x y z w p q u v t : ℂ}
    {n r k c m L N K M T H W R C F G : ℕ} {i j : ℂ × ℂ}

open SimpleGraph TripartiteFromTriangles

theorem no_ap (hp : General P) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (he : x+y=z+z) : x=z := by
  by_contra hn
  have h₁ : z ∈ pairs P (z+z) := mem_filter.mpr ⟨hz,by simpa using hz⟩
  have h₂ : x ∈ pairs P (z+z) := mem_filter.mpr ⟨hx,by rw [←he,add_sub_cancel_left];exact hy⟩
  exact fixed hp (one_lt_card.mpr ⟨_,h₂,_,h₁,hn⟩) h₁ (by simp)

def index (P : Finset ℂ) (e : P × P) : ↥(P-P) × P × ↥(P+P) :=
  (⟨e.1.val-e.2.val,sub_mem_sub e.1.property e.2.property⟩, e.1,
    ⟨e.1.val+e.2.val,add_mem_add e.1.property e.2.property⟩)

def triples (P : Finset ℂ) := univ.image (index P)

theorem triple_size (P : Finset ℂ) : (triples P).card = P.card^2 := by
  have hi : Function.Injective (index P) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp only [index,Prod.mk.injEq,Subtype.mk.injEq] at h
    obtain ⟨_,rfl,he⟩ := h
    exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
  rw [triples,card_image_of_injective _ hi]
  simp [sq]

section
variable {a a' : ↥(P-P)} {b b' : P} {d d' : ↥(P+P)}

theorem eqs (h : (a,b,d) ∈ triples P) :
    b.val-a.val ∈ P ∧ d.val-b.val ∈ P ∧ a.val+d.val=b.val+b.val := by
  obtain ⟨⟨x,y⟩,_,he⟩ := mem_image.mp h
  simp only [index,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  simp [y.property]

instance disjoint (P : Finset ℂ) : ExplicitDisjoint (triples P) where
  inj₀ _ _ _ _ h h' := Subtype.ext (add_right_cancel ((eqs h).2.2.trans (eqs h').2.2.symm))
  inj₁ _ _ _ _ h h' := by
    apply Subtype.ext
    linear_combination ((eqs h').2.2 - (eqs h).2.2) / 2
  inj₂ _ _ _ _ h h' := Subtype.ext (add_left_cancel ((eqs h).2.2.trans (eqs h').2.2.symm))

theorem no_extra (hp : General P) : NoAccidental (triples P) where
  eq_or_eq_or_eq a a' b b' d d' h h' h'' := by
    have he := (eqs h').2.2
    have hk := no_ap hp (eqs h).2.1 (eqs h'').1 (eqs h').2.1
      (by linear_combination -he)
    exact Or.inr (Or.inl (Subtype.ext (sub_right_inj.mp hk)))

end

end Progressions

end Directions
