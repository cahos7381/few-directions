module

public import Directions.NearMinimum.ShortRowsTwins

/-!
# One common conic covers the vertices of every row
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

structure Hub (P X : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri) (s : ℕ) : Prop where
  full : Full P X
  size : P.card ≤ X.card+s
  vertices : ∀ i ∈ I, (T i).pts ⊆ X
  shared : ∀ i ∈ I, ∀ j ∈ I, sides (T i) ≠ sides (T j) → coincide P (T i) (T j) ⊆ X

namespace Narrow
variable (c₀ : Narrow P I T s)
include c₀

theorem meeting (hi : i ∈ I) (hj : j ∈ I) (he : sides (T i)≠sides (T j)) :
    ∃ X, Full P X ∧ P.card ≤ X.card+s ∧
      (T i).pts ∪ coincide P (T i) (T j) ⊆ X := by
  let Y := coincide P (T i) (T j)
  have ha := c₀.proper _ hi
  have hu : OnConic ((T i).pts ∪ Y) := by
    apply matches_conic c₀.gen ha (c₀.proper _ hj) he
    intro p hp
    obtain ⟨_,hn,q,_,hm,hq⟩ := reaches hp
    exact ⟨q,matched hn hm ((ink_eq hn hm).mpr hq)⟩
  have ht : (T i).pts ∪ Y ⊆ P :=
    union_subset (Tri.mem ha) (fun _ h => (reaches h).1)
  obtain ⟨X,hX,hs⟩ := Observers.extend ht hu
  refine ⟨X,hX,?_,hs⟩
  have hd : Disjoint (T i).pts Y := disjoint_left.mpr (fun _ h h' => (reaches h').2.1 h)
  have hl := card_le_card hs
  rw [card_union_of_disjoint hd,Tri.card ha] at hl
  have hm : P.card ≤ Y.card+s+3 := c₀.many hi hj
  omega

theorem hub (hr : 3≤I.card) : ∃ X, Hub P X I T s := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<I.card by omega)
  obtain ⟨j,hj,he⟩ := c₀.third hi hr
  obtain ⟨X,hX,hs,_⟩ := c₀.meeting hi hj he
  have hu (i) (hi : i ∈ I) (j) (hj : j ∈ I) (he : sides (T i)≠sides (T j)) :
      (T i).pts ∪ coincide P (T i) (T j) ⊆ X := by
    obtain ⟨Y,hY,ht,h⟩ := c₀.meeting hi hj he
    suffices Y=X by rwa [this] at h
    apply hY.same c₀.gen hX
    have h₁ := card_union_add_card_inter Y X
    have h₂ := card_le_card (union_subset hY.sub hX.sub)
    have h₃ := c₀.large
    omega
  refine ⟨X,hX,hs,?_,fun _ hi _ hj h => subset_union_right.trans (hu _ hi _ hj h)⟩
  intro a ha
  obtain ⟨b,hb,h₁⟩ := c₀.third ha hr
  exact subset_union_left.trans (hu a ha b hb h₁)

end Narrow

end CompleteViews

end Directions
