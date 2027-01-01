/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Boundary.BoundaryMoves

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

/-! An almost translation moves the rank of a surviving point by at
most its boundary error. Double counting gives a cap on all such shifts. -/

variable {A B : Finset ℝ} {r : ℕ} {t x y : ℝ}

def rankAt (A : Finset ℝ) (x : ℝ) := (A.filter fun z => z < x).card

theorem rank_lt (hx : x∈A) (h : x<y) : rankAt A x < rankAt A y := by
  apply card_lt_card
  refine ⟨fun _ hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans h⟩,?_⟩
  intro hs
  exact (mem_filter.mp (hs (mem_filter.mpr ⟨hx,h⟩))).2.false

theorem rank_injective (hx : x∈A) (hy : y∈A) (he : rankAt A x = rankAt A y) : x=y := by
  rcases lt_trichotomy x y with h|h|h
  · exact ((rank_lt hx h).ne he).elim
  · exact h
  exact ((rank_lt hy h).ne he.symm).elim

theorem rank_move (h : Near A r (fun z => z+t)) (x : ℝ) :
    rankAt A x ≤ r + rankAt A (x+t) := by
  let S := (A.filter fun z => z < x).image fun z => z+t
  let T := A.filter fun z => z < x+t
  have hsub : S \ T ⊆ A.image (fun z => z+t) \ A := by
    intro z hz
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    obtain ⟨hw,hlt⟩ := mem_filter.mp hw
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ hw,fun hh =>
      hv (mem_filter.mpr ⟨hh,add_lt_add_left hlt _⟩)⟩
  have he : S.card = rankAt A x := card_image_of_injective _ h.1
  rw [←he]
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right ((card_le_card hsub).trans h.2) _)

theorem packing (h : Moves A r B) (x : ℝ) :
    (B.filter (fun t => x+t ∈ A)).card ≤ 2*r+1 := by
  let L := Icc (rankAt A x - r) (rankAt A x + r)
  have hs : (B.filter (fun t => x+t ∈ A)).card ≤ L.card := by
    apply card_le_card_of_injOn (fun t => rankAt A (x+t))
    · intro t ht
      have hu := h t (mem_filter.mp ht).1
      have hl := rank_move hu x
      have hv := rank_move (t := -t)
        (hu.inv (g := fun z => z + -t) (by intro z; simp) (by intro z; simp)) (x+t)
      rw [add_neg_cancel_right] at hv
      change rankAt A (x+t) ∈ L
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    intro t ht u hu he
    exact add_left_cancel (rank_injective (mem_filter.mp ht).2 (mem_filter.mp hu).2 he)
  unfold L at hs
  rw [Nat.card_Icc] at hs
  omega

theorem survivors (h : Near A r (fun z => z+t)) :
    A.card - r ≤ (A.filter fun x => x+t ∈ A).card := by
  let U := A.image fun x => x+t
  have he : U ∩ A = (A.filter fun x => x+t ∈ A).image (fun x => x+t) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hu,hz⟩ := mem_inter.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hz⟩)
    intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hu⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_image_of_mem _ hx,hu⟩
  have hd : (U \ A).card ≤ r := h.2
  have hm : U.card = A.card := card_image_of_injective _ h.1
  have hs := card_sdiff_add_card_inter U A
  rw [he,card_image_of_injective _ h.1,hm] at hs
  omega

theorem cap (h : Moves A r B) :
    B.card * (A.card-r) ≤ A.card * (2*r+1) := by
  calc
    _ = ∑ _ ∈ B, (A.card-r) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ t ∈ B, (A.filter fun x => x+t ∈ A).card :=
      sum_le_sum fun t ht => survivors (h t ht)
    _ = ∑ x ∈ A, (B.filter fun t => x+t ∈ A).card := by
      simp_rw [card_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ _ ∈ A, (2*r+1) := sum_le_sum fun x _ => packing h x
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem moves_bound (h : Moves A r B) (hk : 2*r < A.card) : B.card ≤ 4*r+2 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < A.card-r by omega)
  calc
    _ ≤ A.card * (2*r+1) := cap h
    _ ≤ (2*(A.card-r))*(2*r+1) := Nat.mul_le_mul_right _ (by omega)
    _ = (4*r+2)*(A.card-r) := by ring

end Boundary

end Directions.Critical
