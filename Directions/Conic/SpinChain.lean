module

public import Directions.Conic.SpinFull

/-!
# Pairs across a gap in the projection order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}
variable {R B : Finset ℕ} {b₀ a₀ : ℂ × ℂ} {H J : ℕ}

def slot (P : Finset ℂ) (i : ℕ) (x : ℂ) := (Wiring.lower P (i+1) x).card

theorem slot_inj (hP : Regular P) (i : ℕ) : Set.InjOn (slot P i) ↑P := by
  intro x hx y hy he
  exact hP.place_inj (i+1) hx hy (congrArg Int.ofNat he)

theorem slot_range (hP : Regular P) (i : ℕ) : P.image (slot P i)=range P.card := by
  apply eq_of_subset_of_card_le _ (by rw [card_range,card_image_of_injOn (slot_inj hP i)])
  apply image_subset_iff.mpr
  intro x hx
  apply mem_range.mpr
  exact card_lt_card ⟨filter_subset ..,fun hh => precedes_irrefl _ _ _
    (mem_filter.mp (hh hx)).2⟩

def links (P : Finset ℂ) (i : ℕ) := (P.filter (active P i)).image (fun x => (x,Wiring.next P i x))

theorem mem_links (hP : Regular P) : (x,y)∈links P i ↔ Edge P i x y := by
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact active.next (mem_filter.mp hp).2
  intro he
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨he.fst,_,he⟩,Prod.ext rfl (hP.edge_next he)⟩

theorem link_tally (P : Finset ℂ) (i : ℕ) :
    (links P i).card+(holes P i).card=P.card := by
  rw [links,card_image_of_injective _ (show Function.Injective
    (fun x => (x,Wiring.next P i x)) from fun _ _ h => (Prod.mk.inj h).1)]
  exact card_filter_add_card_filter_not (s:=P) (active P i)

def chain (P : Finset ℂ) (i : ℕ) := links P i ∪ links P (i+1)

theorem chain_tally (hP : Regular P) (i : ℕ) :
    (chain P i).card+vacancies P i=2*P.card := by
  have hd : Disjoint (links P i) (links P (i+1)) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ hx hy
    exact Nat.succ_ne_self i (((mem_links hP).mp hy).index ((mem_links hP).mp hx))
  have := link_tally P i
  have := link_tally P (i+1)
  rw [chain,card_union_of_disjoint hd,vacancies]
  omega

end Turn

end Directions
