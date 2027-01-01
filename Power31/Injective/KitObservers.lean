/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.KitWindow

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {δ : ℝ} {E : Finset (people x L)} {X : Finset (people x L)}

def Obscure (J : Finset ℤ) (E : Finset (people x L)) (δ : ℝ) (p : people x L) :=
  (∀ q ∈ E, ∃ a : labels x L, a.val ∈ J ∧ joins x L p q a) ∧
  ∀ a : labels x L, a.val ∈ J → ∀ q ∈ E, ∀ r ∈ E,
    joins x L p q a → joins x L p r a → |along x L q-along x L r| ≤ δ

def visible (P : Finset (people x L)) (J : Finset ℤ) (X : Finset (people x L)) :=
  (classes P J).filter fun l => ∃ p ∈ X, p ∈ l.2

theorem obscure_small (hx : Drawn x)
    (hP : ∀ p ∈ P, p.val ∈ Tail.axis n)
    (hX : ∀ p ∈ X, Obscure J E δ p) :
    ∑ l ∈ visible P J X, (l.2 ∩ E).offDiag.card ≤ (close (short x L) n δ).card := by
  have hs : Separated (visible P J X) (fun l => l.2 ∩ E) := by
    have hh : Separated (visible P J X) Prod.snd := fun _ hi _ hj =>
      separated hx P J (mem_filter.mp hi).1 (mem_filter.mp hj).1
    exact hh.of_subset (fun _ _ => inter_subset_left)
  rw [←card_biUnion hs]
  apply card_le_card_of_injOn (fun z => (z.1.val,z.2.val))
  · rintro ⟨q,r⟩ hh
    obtain ⟨l,hl,hqr⟩ := mem_biUnion.mp hh
    obtain ⟨hl,p,hp,hp'⟩ := mem_filter.mp hl
    obtain ⟨hq,hr,_⟩ := mem_offDiag.mp hqr
    obtain ⟨hq,hq'⟩ := mem_inter.mp hq
    obtain ⟨hr,hr'⟩ := mem_inter.mp hr
    have ho := hX p hp
    have hne (i) (hi : i ∈ E) : p ≠ i := by
      obtain ⟨_,_,he⟩ := ho.1 i hi
      exact edge_ne he
    have hs := ho.2 _ (shape hl).1 _ hq' _ hr'
      (pair hx hl hp' hq (hne q hq')) (pair hx hl hp' hr (hne r hr'))
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hP _ (inside hl hq),hP _ (inside hl hr)⟩,
      close_of_along hs⟩
  exact fun _ _ _ _ he => Prod.ext (Subtype.ext (congrArg Prod.fst he))
    (Subtype.ext (congrArg Prod.snd he))

theorem obscure_count (hx : Drawn x) (hP : ∀ p ∈ P, p.val ∈ Tail.axis n)
    (hX : ∀ p ∈ X, Obscure J E δ p) (hx' : X ⊆ P) (he : E ⊆ P)
    (he' : 2*m ≤ E.card) (hJ : J.card ≤ m)
    (hs : 2*(close (short x L) n δ).card ≤ m^2) :
    m*X.card ≤ 2*(close (short x L) n δ).card := by
  let V := visible P J X
  let A : Class x L → Finset (people x L) := fun l => l.2 ∩ X
  have hh : Separated V Prod.snd :=
    fun _ hi _ hj => separated hx P J (mem_filter.mp hi).1 (mem_filter.mp hj).1
  have ha : ∀ l ∈ V, A l ⊆ X := fun _ _ => inter_subset_right
  have ht : Rich.Witness.weight V A ≤ m*X.card := by
    apply le_trans _ (Nat.mul_le_mul_right _ hJ)
    refine tag_count J (fun l => l.1.val) (fun _ h => (shape (mem_filter.mp h).1).1) ha ?_
    intro l hl j hj p hp hp' he
    exact same hx (mem_filter.mp hl).1 (mem_filter.mp hj).1 (mem_inter.mp hp).1
      (mem_inter.mp hp').1 (Subtype.ext he)
  refine observers (hh.of_subset fun _ _ => inter_subset_left) ha ?_ ht
    (obscure_small hx hP hX) hs
  apply ray_lower (cover:=fun _ => E) (fun _ _ => he')
  intro p hp q hq
  obtain ⟨a,ha,he'⟩ := (hX p hp).1 q hq
  obtain ⟨l,hl,_,hlp,hlq⟩ := occurs (hx' hp) (he hq) ha he'
  exact ⟨l,mem_filter.mpr ⟨hl,p,hp,hlp⟩,mem_inter.mpr ⟨hlp,hp⟩,mem_inter.mpr ⟨hlq,hq⟩⟩

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
