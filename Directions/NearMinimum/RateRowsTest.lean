module

public import Directions.NearMinimum.RateRowsPrice

/-!
# The exact record count from the size of the rotation group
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

variable {X : Finset ℂˣ}

theorem table_test (hx : X.Nonempty) (hu : ∀ x∈coords X, ‖x‖=1) (hd : 0<d)
    (hc : K < d*(2*X.card-12)) :
    Table X d K ↔ d≤choices (symmetries X).card ∧ K=d*(codes (coords X)).card := by
  constructor
  · intro ht
    obtain ⟨hg,h₁⟩ := table_count hx hd ht
    rw [all_directions hx hu hg]
    exact ⟨h₁,(table_cost hx hu ht hc).1⟩
  rintro ⟨hg,rfl⟩
  have h₁ : 3≤(symmetries X).card := by
    by_contra! h
    simp only [choices,Nat.sub_eq_zero_of_le (show (symmetries X).card≤2 by omega),mul_zero] at hg
    omega
  rw [all_directions hx hu h₁] at hc ⊢
  have hm := Nat.lt_of_mul_lt_mul_left hc
  apply choose_table (by rwa [sym_count hx])
  exact fun _ he => (prices hx hu he).resolve_right (by omega)

theorem divides_sizes (hx : X.Nonempty) (hu : ∀ x∈coords X, ‖x‖=1)
    (hl : 3≤(symmetries X).card) :
    X.card≤(codes (coords X)).card ∧ (symmetries X).card∣X.card ∧
      (symmetries X).card∣(codes (coords X)).card := by
  rw [all_directions hx hu hl]
  have h := sym_ring hx
  obtain ⟨a,ha⟩ := hx
  have ht := card_le_card (translate_subset_mul (B:=X) ha)
  rw [card_translate] at ht
  exact ⟨ht,⟨_,h.cardinal.trans (mul_comm ..)⟩,⟨_,h.full_count.trans (mul_comm ..)⟩⟩

theorem valid_count (hd : 0<d) (hn : 40<n) (hc : K+4≤(d+1)*n)
    (hh : 2≤d ∨ K+13≤2*n) : K<d*(2*n-12) := by
  rcases hh with hh|hh
  · rw [add_one_mul] at hc
    have ht := Nat.mul_le_mul_right (n-12) hh
    have he : d*(2*n-12)=d*n+d*(n-12) := by
      rw [←mul_add];congr 1;omega
    omega
  exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ hd)

theorem precise (hx : X.Nonempty) (hu : ∀ x∈coords X, ‖x‖=1)
    (hd : 0<d) (hn : 40<X.card) (hc : K+4≤(d+1)*X.card)
    (ht : Table X d K) :
    (K=d*(codes (coords X)).card ∧ d≤choices (symmetries X).card) ∨
      (d=1 ∧ ((3∣X.card ∧ 3∣K ∧ 2*X.card≤K+12) ∨
        (4∣X.card ∧ Even K ∧ 2*X.card≤K+8))) := by
  by_cases hh : 2≤d
  · exact Or.inl ((table_test hx hu hd (valid_count hd hn hc (Or.inl hh))).mp ht).symm
  have hd' : d=1 := by omega
  subst d
  obtain ⟨hg,hd⟩ := table_count hx hd ht
  obtain ⟨S,hs,hc',hK⟩ := ht
  obtain ⟨e,rfl⟩ := card_eq_one.mp hc'
  have hf := scan_shape hx (hs (mem_singleton_self e))
  rw [bill,sum_singleton] at hK
  subst K
  by_cases hw : scan X e=X*X
  · left
    rw [one_mul,hw,all_directions hx hu hg]
    exact ⟨rfl,hd⟩
  right
  rcases short_price hu hf hw with h|h
  · exact ⟨rfl,Or.inl ⟨h.2.2,h.2.1,h.1⟩⟩
  exact ⟨rfl,Or.inr ⟨h.2.2,h.2.1,h.1⟩⟩

end CompleteViews.Rates

end Directions
