module

public import Directions.Occupancy.CompleteLifts
public import Directions.Occupancy.NearTwo
public import Directions.Occupancy.Explicit

/-!
# Classification with a fixed additive gap below twice the point count

The polygon order h, the even phase count q and the transversal S of the
antipodal pairs are intrinsic up to the symmetries analysed separately.

-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

/-- An affine image of a cyclic pattern with an allowed set of deleted vertices. -/
def InPattern (P : Finset ℂ) (p : ℂ) (q h : ℕ) : Prop :=
  ∃ (F : PlaneMap) (B S : Finset ℂ), F p = 0 ∧ P.image F = insert 0 B ∧ Phase.Fits B S q h

variable {P : Finset ℂ} {p : ℂ} {q h m : ℕ}

theorem InPattern.valid (hs : InPattern P p q h) :
    General P ∧ SingleInterior P p ∧ (lines P).card = (2*q-1)*h := by
  obtain ⟨F,B,S,hf,he,hb⟩ := hs
  have hg : General (P.image F) := by rw [he]; exact hb.general
  exact ⟨by simpa using hg.image_affine F.symm,
    SingleInterior.of_affine F (by rw [hf,he]; exact hb.interior),
    by rw [← card_lines_affine F P, he]; exact hb.count⟩

theorem InPattern.parameters (hs : InPattern P p q h) :
    Even q ∧ 2 ≤ q ∧ Odd h ∧ P.card ≤ q*h+1 := by
  obtain ⟨F,B,S,_,he,hb⟩ := hs
  have hc := hb.points
  rw [← he,card_image_of_injective _ F.injective] at hc
  exact ⟨hb.pattern.even,hb.pattern.pos,hb.odd,by omega⟩

theorem InPattern.ellipse (hs : InPattern P p q h) : CentredEllipse P p := by
  obtain ⟨F,B,S,hf,he,hb⟩ := hs
  refine ⟨F,hf,fun x hx hne => hb.units _ ?_⟩
  have hm := mem_image_of_mem F hx
  rw [he] at hm
  exact (mem_insert.mp hm).resolve_left (fun h => hne (F.injective (h.trans hf.symm)))

theorem centred_cyclic (hg : General P) (hp : p ∈ P) (he : CentredEllipse P p)
    (hm : (lines P).card + 7 ≤ 2*P.card) :
    ∃ q h, InPattern P p q h ∧ (lines P).card = (2*q-1)*h := by
  obtain ⟨F,B,hf,heq,hc,h1,hu⟩ := he.normal hp (by omega)
  have hg' := hg.image_affine F
  rw [heq] at hg'
  have hl := card_codes_affine F P
  rw [heq, ← card_lines P] at hl
  obtain ⟨S,q,h,hs,hd⟩ := Phase.inverse h1 (hg'.antipodeFree hu) hu (by omega)
  exact ⟨q,h,⟨F,B,S,hf,heq,hs⟩,hl.symm.trans hd⟩

/-- For an ellipse with its centre only a gap of seven directions is needed. -/
theorem centred_cyclic_iff (hm : m+7 ≤ 2*P.card) :
    (General P ∧ p ∈ P ∧ CentredEllipse P p ∧ (lines P).card = m) ↔
    ∃ q h, InPattern P p q h ∧ m = (2*q-1)*h := by
  constructor
  · rintro ⟨hg,hp,he,rfl⟩
    exact centred_cyclic hg hp he hm
  · rintro ⟨q,h,hs,rfl⟩
    obtain ⟨hg,hi,hl⟩ := hs.valid
    exact ⟨hg,hi.1,hs.ellipse,hl⟩

theorem cyclic_of_loss (hm : m+loss 1 ≤ 2*P.card) (hg : General P)
    (hi : SingleInterior P p) (hl : (lines P).card = m) :
    ∃ q h, InPattern P p q h ∧ m = (2*q-1)*h := by
  subst m
  have : 7 ≤ loss 1 := by decide +kernel
  exact centred_cyclic hg hi.1 (single_of_loss hg hi hm) (by omega)

/-- No conic assumption. The right side permits any deletion set satisfying
the cardinality condition in Fits. -/
theorem cyclic_iff (hm : m+10^53 ≤ 2*P.card) :
    (General P ∧ SingleInterior P p ∧ (lines P).card = m) ↔
    ∃ q h, InPattern P p q h ∧ m = (2*q-1)*h := by
  constructor
  · rintro ⟨hg,hi,hl⟩
    have := loss_one
    exact cyclic_of_loss (by omega) hg hi hl
  · rintro ⟨q,h,hs,rfl⟩
    exact hs.valid

end Directions
