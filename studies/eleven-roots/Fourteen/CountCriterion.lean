/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.CountGalois
public import Fourteen.CountValid

/-!
# A precise test for equivalence of two subsets of the same model
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion Chord
namespace Count

variable {gal : Bool} {i : Fin 5} {S T : Finset ℕ} {w : ℂ} {k : ℕ}

theorem local_rotate (hs : S ⊆ labels i) (hk : k ∈ powers gal i) :
    S.image (rotate i k) ⊆ labels i := by
  obtain ⟨ha,hb,hc,_⟩ := (powers_iff gal i k).mp hk
  have := rotate_sub hs ha hb
  rwa [hc] at this

theorem act_sub (hs : S ⊆ labels i) (hk : k ∈ powers gal i) (j : Fin 4) :
    S.image (act i k j) ⊆ labels i := by
  have := perm_sub (local_rotate hs hk) j
  rwa [image_image] at this

theorem perm_inj (hw : IsPrimitiveRoot w 60) (hs : S ⊆ labels i) (j : Fin 4) :
    Set.InjOn (perm i j) ↑S := by
  intro a ha b hb he
  apply pin_inj hw i (hs ha) (hs hb)
  exact (move_action hw i j).inj (mem_image_of_mem _ (hs ha)) (mem_image_of_mem _ (hs hb))
    (by rw [move_eq hw (hs ha),move_eq hw (hs hb),he])

theorem act_card (hs : S ⊆ labels i) (hk : k ∈ powers gal i) (j : Fin 4) :
    (S.image (act i k j)).card = S.card := by
  have hw := Apex.edge_root (by decide : 0 < 60)
  obtain ⟨σ,_,he⟩ := lift_exponent hw hk
  obtain ⟨ha,hb,_⟩ := (powers_iff gal i k).mp hk
  change (S.image (perm i j ∘ rotate i k)).card = _
  rw [←image_image,card_image_of_injOn (perm_inj hw (local_rotate hs hk) j),
    rotate_card hw hs ha hb he]

theorem criterion (hw : IsPrimitiveRoot w 60) (hs : S ⊆ labels i) (ht : T ⊆ labels i)
    (hc : S.card ≤ 4) :
    Rel gal (piece w i S) (piece w i T) ↔
      ∃ k ∈ powers gal i, ∃ j, S.image (act i k j) = T := by
  constructor
  · rintro ⟨σ,hσ,h⟩
    obtain ⟨k,hk,hp,hg,he⟩ := exponent hw hσ
    have h₁ := (rotate_piece hw hk hp he i S).symm.trans h
    have h₂ := rotate_card hw hs hk hp he
    have h₃ := rotate_sub hs hk hp
    have hj := index_eq hw h₃ (h₂.trans_le hc) h₁
    rw [hj] at h₁ h₃
    obtain ⟨j,hj'⟩ := (ordinary hw h₃ ht (h₂.trans_le hc)).mp h₁
    rw [image_image] at hj'
    exact ⟨k,(powers_iff gal i k).mpr ⟨hk,hp,hj,hg⟩,j,hj'⟩
  rintro ⟨k,hk,j,rfl⟩
  obtain ⟨σ,hσ,he⟩ := lift_exponent hw hk
  obtain ⟨ha,hb,hj,_⟩ := (powers_iff gal i k).mp hk
  have h₁ := rotate_piece hw ha hb he i S
  rw [hj] at h₁
  have hn := (rotate_card hw hs ha hb he).trans_le hc
  exact ⟨σ,hσ,h₁.trans ((ordinary hw (local_rotate hs hk) ht hn).mpr
    ⟨j,by rw [image_image];rfl⟩)⟩

theorem best_iff (hw : IsPrimitiveRoot w 60) (hs : S ⊆ labels i) (hc : S.card ≤ 4) :
    Best gal i S ↔ ∀ T ⊆ labels i, T.card=S.card →
      Rel gal (piece w i S) (piece w i T) → mask S ≤ mask T := by
  have weight (k) (hk : k ∈ powers gal i) (j) :
      mask (S.image (act i k j)) = ∑ n ∈ S, 2^(act i k j n) := by
    rw [mask,sum_image (card_image_iff.mp (act_card hs hk j))]
  constructor
  · intro hb T ht _ he
    obtain ⟨k,hk,j,rfl⟩ := (criterion hw hs ht hc).mp he
    rw [weight _ hk]
    exact hb k hk j
  intro hb k hk j
  rw [←weight k hk j]
  exact hb _ (act_sub hs hk j) (act_card hs hk j)
    ((criterion hw hs (act_sub hs hk j) hc).mpr ⟨k,hk,j,rfl⟩)

end Count

end Fourteen
