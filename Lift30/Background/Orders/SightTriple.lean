module

public import Lift30.Background.Orders.SightProduct

/-!
# A constant bound unless a quotient is constant on a substantial subset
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

/-- Expose the formula as a theorem to keep the kernel from reducing primorial 720. -/
def factor := Classical.choose (show ∃ k : ℕ, k=limit from ⟨limit,rfl⟩)

theorem factor_eq : factor=limit :=
  Classical.choose_spec (show ∃ k : ℕ, k=limit from ⟨limit,rfl⟩)

def charge := 76*factor + 2*factor^2

theorem estimate (h₁ : U.card≤k) (h₂ : V.card≤k)
    (h₃ : A.card≤U.card*38) (h₄ : B.card≤V.card*38) (h₅ : W.card≤(U*V).card*2)
    (hs : S⊆(A∪B)∪W) : S.card ≤ 76*k+2*k^2 := by
  have hm := (Finset.card_mul_le).trans (Nat.mul_le_mul h₁ h₂)
  have ht := (card_le_card hs).trans (card_union_le ..)
  have := card_union_le A B
  rw [sq]
  omega

theorem triple (hh : 0<h) (hbc : b≠c) (hac : a≠c)
    (ha : ∀ x∈S, fan a x ∈ roots h) (hb : ∀ x∈S, fan b x ∈ roots h)
    (hc : ∀ x∈S, fan c x ∈ roots h)
    (hia : Set.InjOn (fan a) ↑S) (hib : Set.InjOn (fan b) ↑S)
    (hic : Set.InjOn (fan c) ↑S)
    (hab : bounded S (rat a b) 18) (hba : bounded S (rat b a) 18)
    (ha' : bounded S (rat a c) 18) (hb' : bounded S (rat b c) 18) :
    S.card ≤ charge := by
  obtain ⟨U,hu,hu'⟩ := cover hh hbc ha hb hc
  obtain ⟨V,hv,hv'⟩ := cover hh hac hb ha hc
  rw [←factor_eq] at hu hv
  apply estimate hu hv (choices_size U hab ha' hib hic) (choices_size V hba hb' hia hic)
    (selected_size (inverse_sq hic) (U*V))
  intro x hx
  have h₁ := unit_ne (roots_unit hh (ha x hx))
  have h₂ := unit_ne (roots_unit hh (hb x hx))
  rcases pick hx h₁ (hu' x hx) with h|h
  · exact mem_union_left _ (mem_union_left _ h)
  rcases pick hx h₂ (hv' x hx) with h'|h'
  · exact mem_union_left _ (mem_union_right _ h')
  exact mem_union_right _ (mem_filter.mpr ⟨hx,multiply h₁ h₂ h h'⟩)

end Sight

end Directions
