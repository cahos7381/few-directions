module

public import Directions.NearMinimum.CompleteObsPoint

/-!
# The anchor set sees few directions and controls the number of lost rows
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound Third
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}

def roots (J : Finset ℕ) (T : ℕ → Tri) := J.image fun i => (T i).a

theorem cross_sub (hj : J ⊆ I) :
    crossCodes (roots J T) P ⊆ (colors P I T).image Prod.fst ∪
      (J.image fun i => fan (T i).b (T i).a) ∪ (J.image fun i => fan (T i).c (T i).a) := by
  intro w hw
  obtain ⟨x,hx,p,hp,hn,rfl⟩ := mem_cross.mp hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  by_cases he : p ∈ (T i).pts
  · simp only [Tri.pts,mem_insert,mem_singleton] at he
    rcases he with h|rfl|rfl
    · exact (hn h.symm).elim
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hi))
    exact mem_union_right _ (mem_image_of_mem _ hi)
  exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (in_colors (hj hi) hp he)))

theorem cross_size (hj : J ⊆ I) :
    (crossCodes (roots J T) P).card ≤ (colors P I T).card + 2*J.card := by
  apply (card_le_card (cross_sub (P:=P) (T:=T) hj)).trans
  apply (card_union_le ..).trans
  simpa only [two_mul,←add_assoc] using Nat.add_le_add ((card_union_le ..).trans
    (Nat.add_le_add card_image_le card_image_le)) card_image_le

namespace Config
variable (cfg : Config P I T)
include cfg

theorem vertices (hn : 6 ≤ P.card) (hk : (colors P I T).card ≤ D*P.card) (A : Finset ℂ) :
    (A.biUnion (touching I T)).card ≤ A.card*(6*D) :=
  card_biUnion_le_card_mul _ _ _ (fun x _ => cfg.vertex hn hk x)

theorem anchors (hj : J ⊆ I) : roots J T ⊆ P := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (cfg.proper i (hj hi)).1

theorem root_bound (hn : 6 ≤ P.card) (hk : (colors P I T).card ≤ D*P.card)
    (hj : J ⊆ I) : J.card ≤ (roots J T).card*(6*D) := by
  apply le_trans _ (cfg.vertices hn hk (roots J T))
  apply card_le_card
  intro i hi
  exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hi,mem_filter.mpr
    ⟨hj hi,show (T i).a ∈ (T i).pts by simp [Tri.pts]⟩⟩

theorem loss (hn : 6 ≤ P.card) (hk : (colors P I T).card ≤ D*P.card) (X : Finset ℂ) :
    I.card ≤ (contained I T X).card + (P \ X).card*(6*D) := by
  have ht : I ⊆ contained I T X ∪ (P \ X).biUnion (touching I T) := by
    intro i hi
    by_cases he : (T i).pts ⊆ X
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,he⟩)
    obtain ⟨x,hx,hu⟩ := not_subset.mp he
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,
      mem_sdiff.mpr ⟨Tri.mem (cfg.proper i hi) hx,hu⟩,mem_filter.mpr ⟨hi,hx⟩⟩)
  exact (card_le_card ht).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (cfg.vertices hn hk _) _))

end Config

end CompleteViews

end Directions
