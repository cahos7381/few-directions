module

public import Directions.NearMinimum.RateRowsBasis

/-!
# Choosing only directions from a prescribed subgroup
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

def pool (H : Finset G) := (H.erase 1).offDiag

theorem pool_size (hg : IsFiniteSubgroup H') : (pool H').card=choices H'.card :=
  choices_count hg.one_mem

theorem pool_shape (hx : X'.Nonempty) (hg : IsFiniteSubgroup H')
    (ha : ∀ u∈H', ∀ x∈X', u*x∈X') (he : e₀∈pool H') :
    FullShape X' (scan X' e₀) (three e₀) H' := by
  have ht := scan_shape hx (option_from hx ha he)
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp he
  exact ⟨hg,ha,insert_subset hg.one_mem (insert_subset (mem_erase.mp h₁).2
    (singleton_subset_iff.mpr (mem_erase.mp h₂).2)),ht.count,ht.origin,ht.read⟩

theorem select_table (hx : X'.Nonempty) (hg : IsFiniteSubgroup H')
    (ha : ∀ u∈H', ∀ x∈X', u*x∈X') (hd : d≤choices H'.card)
    (hc : ∀ e ∈ pool H', (scan X' e).card=m) :
    Table X' d (d*m) := by
  obtain ⟨S,hs,hs'⟩ := exists_subset_card_eq (show d≤(pool H').card by rwa [pool_size hg])
  refine ⟨S,fun _ h => option_from hx ha (hs h),hs',?_⟩
  rw [bill,sum_const_nat (m:=m) (fun e h => hc e (hs h)),hs']

theorem single_table (hx : X'.Nonempty) (ha : ∀ u∈H', ∀ x∈X', u*x∈X')
    (he : e₀ ∈ pool H') (hc : (scan X' e₀).card=m) : Table X' 1 m :=
  ⟨{e₀},singleton_subset_iff.mpr (option_from hx ha he),card_singleton _,
    by rw [bill,sum_singleton,hc]⟩

theorem three_pool (hg : IsFiniteSubgroup H') (hh : H'.card=3) :
    ∃ e∈pool H', three e=H' := by
  have ht := card_erase_add_one hg.one_mem
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp (show 1<(H'.erase 1).card by omega)
  refine ⟨(u,v),mem_offDiag.mpr ⟨hu,hv,hne⟩,?_⟩
  have h₁ := mem_erase.mp hu
  have h₂ := mem_erase.mp hv
  exact eq_of_subset_of_card_le
    (insert_subset hg.one_mem (insert_subset h₁.2 (singleton_subset_iff.mpr h₂.2)))
    (by rw [hh];exact (card_eq_three.mpr ⟨1,u,v,h₁.1.symm,h₂.1.symm,hne,rfl⟩).ge)

end Board

end CompleteViews

end Directions
