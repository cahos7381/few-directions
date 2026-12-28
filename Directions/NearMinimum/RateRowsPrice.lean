module

public import Directions.NearMinimum.RateRowsPeriod

/-!
# An explicit interval in which all classes cost exactly the ordinary direction count
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Rates

open scoped Classical Pointwise
open Board
variable {G : Type*} [CommGroup G] [DecidableEq G] {p q s g k n m d r t K B : ℕ}
    {A W X V H Y U R F M N : Finset G} {a b x y z u v w : G}

theorem full_for_restricted (hsq : SquareBound G) (oh : Ringed X H) (hl : 3≤H.card) :
    restricted X=X*X := by
  apply Subset.antisymm (restricted_subset _)
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
  by_cases h : a=b
  · subst b
    obtain ⟨u,hu,hn⟩ := nontrivial_square hsq hl
    refine mem_restricted.mpr ⟨_,oh.acts _ hu _ ha,_,oh.acts _ (oh.group.inv_mem hu) _ ha,
      ?_,?_⟩
    · intro he
      exact hn ((congrArg (· * u) (mul_right_cancel he)).trans (inv_mul_cancel _))
    rw [mul_mul_mul_comm,mul_inv_cancel,one_mul]
  exact mul_mem_restricted ha hb h

variable {X W H V : Finset ℂˣ}
theorem sym_ring (hx : X.Nonempty) : Ringed X (symmetries X) :=
  ⟨sym_group hx,sym_action hx,roots_group (sym_group hx)⟩

theorem all_directions (hx : X.Nonempty) (hu : ∀ x∈coords X, ‖x‖=1)
    (hl : 3≤(symmetries X).card) : (codes (coords X)).card=(X*X).card := by
  rw [card_codes_units hu,full_for_restricted square_bound_units (sym_ring hx) hl]

theorem short_price (hu : ∀ x∈coords X, ‖x‖=1) (f : FullShape X W V H) (hw : W≠X*X) :
    (2*X.card≤W.card+12 ∧ 3∣W.card ∧ 3∣X.card) ∨
      (2*X.card≤W.card+8 ∧ Even W.card ∧ 4∣X.card) := by
  obtain ⟨z,hz,hm⟩ := not_subset.mp (show ¬X*X⊆W from
    fun h => hw (Subset.antisymm (subset_prod f) h))
  obtain ⟨a,ha,x,hx,rfl⟩ := mem_mul.mp hz
  rcases f.drop square_bound_units ha hx hm with ht|ht
  · exact Or.inl (third_rate hu ht hw)
  exact Or.inr (fourth_rate hu f ht hw)

theorem prices {e : ℂˣ × ℂˣ} (hx : X.Nonempty) (hu : ∀ x∈coords X, ‖x‖=1)
    (he : e∈options X) :
    (scan X e).card=(X*X).card ∨
      (2*X.card≤(scan X e).card+12 ∧ (scan X e).card≤(X*X).card) := by
  have f := scan_shape hx he
  by_cases hh : scan X e=X*X
  · exact Or.inl (congrArg _ hh)
  refine Or.inr ⟨?_,card_le_card (subset_prod f)⟩
  rcases short_price hu f hh with h|h <;> omega

theorem table_cost (hx : X.Nonempty) (hu : ∀ x∈coords X, ‖x‖=1) (ht : Table X d K)
    (hc : K < d*(2*X.card-12)) :
    K=d*(X*X).card ∧ (X*X).card < 2*X.card-12 := by
  have hm : (X*X).card < 2*X.card-12 := by
    by_contra! hn
    exact hc.not_ge (table_lower ht fun _ he => by rcases prices hx hu he with h|h <;> omega)
  exact ⟨table_high ht (fun _ he => (prices hx hu he).resolve_right (by omega)),hm⟩

end CompleteViews.Rates

end Directions
