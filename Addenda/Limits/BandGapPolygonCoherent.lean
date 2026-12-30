module

public import Addenda.Limits.BandGapPolygonJoin
public import Directions.Conic.JetBoundary

/-!
# A common frame determines all enlargements and every possible polygon order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Turn Turn.Span Phase

variable {P A B S T U : Finset ℂ} {m n h k l d N : ℕ} {x y z : ℂ} {F G : PlaneMap}


theorem polygon_exact (hp : 5 ≤ P.card) (hf : Jet.fits P) :
    ExactOrder P (lines P).card := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < P.card by omega)
  have hpos : 0 < (lines P).card := by
    rw [card_lines]
    exact card_pos.mpr ⟨_,mem_codes.mpr ⟨x,hx,y,hy,hxy,rfl⟩⟩
  exact (exact_iff hp).mpr ⟨hpos,hf,fun _ hj h => h.count hj⟩

theorem polygon_coherent (hp : 5 ≤ P.card) (ho : ExactOrder P h) :
    ∃ F : PlaneMap, ∀ k : ℕ, 0 < k → ∀ A : Finset ℂ,
      (WholePolygon A k ∧ P ⊆ A) ↔ h ∣ k ∧ A.image F = roots k := by
  obtain ⟨F,hu,h₁⟩ := polygon_frame hp (ho.fits.ellipse ho.1)
  refine ⟨F,fun k hk A => ?_⟩
  constructor
  · rintro ⟨ha,hs⟩
    exact ⟨(ho.2 _ hk).mp (whole_fits ha hs),whole_frame hp hu h₁ ha hs⟩
  rintro ⟨hd,hF⟩
  refine ⟨⟨hk,F,hF⟩,?_⟩
  rw [← image_subset_image_iff F.injective,hF]
  exact ((ho.2 _ hk).mpr hd).normal hk hp hu h₁

theorem polygon_order_unique (hp : 5 ≤ P.card) (ho : ExactOrder P h) (hk : 0 < k) :
    (∃! A : Finset ℂ, WholePolygon A k ∧ P ⊆ A) ↔ h ∣ k := by
  rw [whole_extension_iff hp hk,ho.2 k hk]

theorem polygon_enlargements (hp : 5 ≤ P.card) (ho : ExactOrder P h) :
    ∃ F : PlaneMap, ∀ k : ℕ, 0 < k → ∀ B : Finset ℂ,
      FitsOrder (P ∪ B) k ↔ h ∣ k ∧ ∀ x ∈ B, (F x)^k = 1 := by
  obtain ⟨F,hF⟩ := polygon_coherent hp ho
  refine ⟨F,fun k hk B => ?_⟩
  constructor
  · intro ho'
    obtain ⟨A,⟨ha,hs⟩,_⟩ := (whole_extension_iff (hp.trans (card_le_card subset_union_left)) hk).mpr ho'
    obtain ⟨hd,hA⟩ := (hF k hk A).mp ⟨ha,subset_union_left.trans hs⟩
    exact ⟨hd,fun x hx => (mem_roots hk).mp
      (hA.subset (mem_image_of_mem F (hs (mem_union_right _ hx))))⟩
  rintro ⟨hd,hb⟩
  obtain ⟨A,ha,_⟩ := (polygon_order_unique hp ho hk).mpr hd
  have hA := ((hF k hk A).mp ha).2
  refine ⟨F,?_⟩
  rw [image_union]
  exact union_subset ((image_mono F ha.2).trans_eq hA)
    (image_subset_iff.mpr fun x hx => (mem_roots hk).mpr (hb x hx))

end BandGap

end Directions
