module

public import Directions.NearMinimum.RateRowsFourth

/-!
# Period size and the number of usable ordered rotation pairs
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

variable {U' V' H' M' Q' R' : Finset G} {u' v' m' q' : G}
variable {S₀ E₀ : Finset (G × G)} {K : ℕ}

def symmetries (X : Finset G) := X.mulStabilizer

theorem sym_group (hx : X'.Nonempty) : IsFiniteSubgroup (symmetries X') :=
  stabilizer_group hx

theorem sym_count (hx : X'.Nonempty) : (options X').card=choices (symmetries X').card :=
  choices_count (sym_group hx).one_mem

theorem sym_action (hx : X'.Nonempty) :
    ∀ u∈symmetries X', ∀ x∈X', u*x∈X' := fun _ h => (stabilizer_iff hx).mp h

theorem sym_sub (hx : X'.Nonempty) (h : ∀ u∈H', ∀ x∈X', u*x∈X') :
    H' ⊆ symmetries X' := fun _ hu => (stabilizer_iff hx).mpr (h _ hu)

theorem table_count (hx : X'.Nonempty) (hd : 0<d) (ht : Table X' d K) :
    3≤(symmetries X').card ∧ d≤choices (symmetries X').card := by
  obtain ⟨S,hs,hc,_⟩ := ht
  have hh := card_le_card hs
  rw [hc,sym_count hx] at hh
  refine ⟨?_,hh⟩
  by_contra! h
  simp only [choices,Nat.sub_eq_zero_of_le (show (symmetries X').card≤2 by omega),mul_zero] at hh
  omega

theorem option_from (hx : X'.Nonempty) (h : ∀ u∈H', ∀ x∈X', u*x∈X')
    (he : e₀ ∈ (H'.erase 1).offDiag) : e₀ ∈ options X' := by
  have hu := sym_sub hx h
  obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp he
  exact mem_offDiag.mpr ⟨erase_subset_erase _ hu h₁,erase_subset_erase _ hu h₂,h₃⟩

theorem choose_table (he : d ≤ (options X').card)
    (hh : ∀ e ∈ options X', (scan X' e).card=m) :
    Table X' d (d*m) := by
  obtain ⟨S,hs,hd⟩ := exists_subset_card_eq he
  exact ⟨S,hs,hd,(sum_const_nat (s:=S) (f:=fun e => (scan X' e).card)
      (fun _ h => hh _ (hs h))).trans (congrArg (· *m) hd)⟩

theorem table_lower (ht : Table X' d K) (hh : ∀ e∈options X', m ≤ (scan X' e).card) :
    d*m ≤ K := by
  obtain ⟨S,hs,rfl,rfl⟩ := ht
  exact card_nsmul_le_sum S _ _ fun _ h => hh _ (hs h)

theorem table_high (ht : Table X' d K) (hh : ∀ e∈options X', (scan X' e).card=m) :
    K=d*m := by
  obtain ⟨S,hs,rfl,rfl⟩ := ht
  exact sum_const_nat fun _ h => hh _ (hs h)

end Board

end CompleteViews

end Directions
