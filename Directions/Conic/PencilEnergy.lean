module

public import Directions.Conic.PencilImages

/-!
# An upper bound for rows with few large images
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Directions.ViewPencils
open Grid

variable {D : Finset ℝ} {L R : ℕ} {u v w e f g : ℝ}

open Wiring Wiring.Sectors
variable {P : Finset ℂ} {a b c p q x y : ℂ} {K i j H d A N Q : ℕ}
  {E : Finset (ℂ × ℂ)} {t r : ℂ × ℂ}

theorem parallel_sum (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (t : ℂ × ℂ) :
    ∑ r ∈ E, (row P t ∩ row P r).card =
      ∑ r ∈ E with slope r.1 r.2=slope t.1 t.2, (row P t ∩ row P r).card := by
  symm
  apply sum_subset (filter_subset ..)
  intro r hr hn
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨p,_,he⟩ := mem_image.mp (mem_inter.mp hz).1
  obtain ⟨q,_,hf⟩ := mem_image.mp (mem_inter.mp hz).2
  exact hn (mem_filter.mpr ⟨hr,congrArg Prod.fst (hf.trans he.symm)⟩)

theorem thin_row (hp : Regular P) (hs : E ⊆ Sectors.pairs P) (ht : t∈slim P H) :
    ∑ r ∈ E, (row P t ∩ row P r).card ≤ 2*H*P.card := by
  obtain ⟨ht,ht'⟩ := mem_filter.mp ht
  let A := E.filter fun r => slope r.1 r.2=slope t.1 t.2
  let F := fun r => (row P t ∩ row P r).card
  let B := A.filter fun r => H ≤ F r
  have hb : B.card ≤ H := by
    have hh : (insert t.1 (images P H t.1 t.2)).card ≤ H :=
      (card_insert_le ..).trans ht'
    refine le_trans ?_ hh
    apply card_le_card_of_injOn Prod.fst
    · intro r hr
      obtain ⟨hr,h⟩ := mem_filter.mp hr
      obtain ⟨hr,he⟩ := mem_filter.mp hr
      by_cases hn : t.1=r.1
      · exact mem_insert.mpr (.inl hn.symm)
      exact mem_insert.mpr (.inr (overlap_image hp ht (hs hr) he.symm hn h))
    exact (peer_inj hp hs _).mono (show (B : Set (ℂ × ℂ)) ⊆ A from filter_subset ..)
  have ha : A.card ≤ P.card := peer_count hp hs _
  rw [parallel_sum]
  change ∑ r ∈ A, F r ≤ _
  rw [←sum_filter_add_sum_filter_not A (fun r => H ≤ F r) F]
  have hu : ∀ r, F r ≤ P.card := by
    intro r
    exact (card_le_card inter_subset_left).trans ((row_card hp ht).le.trans (Nat.sub_le ..))
  calc
    _ ≤ H*P.card + P.card*H := by
      apply Nat.add_le_add
      · exact (sum_le_card_nsmul _ _ _ (fun i _ => hu i)).trans
          (Nat.mul_le_mul_right _ hb)
      exact (sum_le_card_nsmul _ _ H (fun _ h => le_of_not_ge (mem_filter.mp h).2)).trans
        (Nat.mul_le_mul_right _ ((card_filter_le ..).trans ha))
    _ = _ := by ring

theorem scarce (hp : Regular P) (hn : 4≤P.card)
    (hs : E ⊆ usable P L) (ht : E ⊆ slim P H) :
    E.card*P.card ≤ 8*H*(keys (slopeSet P) (group (slopeSet P) L)).card := by
  by_cases hE : E.card=0
  · simp [hE]
  have he : E ⊆ Sectors.pairs P := hs.trans sdiff_subset
  let U := keys (slopeSet P) (group (slopeSet P) L)
  have h := Corners.weighted E U (row P) (fun _ => 1) (fun _ hi => row_sub hp (hs hi))
  simp only [one_pow,sum_const,smul_eq_mul,mul_one] at h
  have hall : ∑ i ∈ E, (row P i).card = E.card*(P.card-2) := by
    rw [←smul_eq_mul,←sum_const]
    exact sum_congr rfl (fun _ hi => row_card hp (he hi))
  rw [hall] at h
  have hq : (E.card*(P.card-2))^2 ≤ U.card * (E.card * (2*H*P.card)) :=
    h.trans (Nat.mul_le_mul_left _ (sum_le_card_nsmul _ _ _ (fun _ hi => thin_row hp he (ht hi))))
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.pos_of_ne_zero hE)
    (show 0<P.card by omega))
  calc
    _ = (E.card*P.card)^2 := by ring
    _ ≤ (E.card*(2*(P.card-2)))^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
    _ = 4*(E.card*(P.card-2))^2 := by ring
    _ ≤ 4*(U.card*(E.card*(2*H*P.card))) := Nat.mul_le_mul_left _ hq
    _ = 8*H*U.card*(E.card*P.card) := by ring

end Directions.ViewPencils
