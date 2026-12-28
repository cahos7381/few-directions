module

public import Directions.Occupancy.Parabola
public import Directions.Occupancy.Hyperbola

/-!
# Lower bounds on the two unbounded real conics

At an extreme parameter, count a fan and then a second disjoint fan.
This proves 2a-3 for a parabola. For the hyperbola we count positive
products on each branch and negative products across the two branches.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {S T A : Finset ℂ} {P D E : Finset ℝ} {w u v : ℂ → ℝ}

theorem count_disjoint (hs : Set.InjOn u ↑S) (ht : Set.InjOn v ↑T)
    (hu : ∀ x ∈ S, u x ∈ D) (hv : ∀ y ∈ T, v y ∈ D)
    (hsep : ∀ x ∈ S, ∀ y ∈ T, u x < v y) :
    S.card + T.card ≤ D.card := by
  have hd : Disjoint (S.image u) (T.image v) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨y, hy, he⟩ := mem_image.mp hz'
    exact (hsep x hx y hy).ne he.symm
  have := card_le_card (union_subset (image_subset_iff.mpr hu) (image_subset_iff.mpr hv))
  rwa [card_union_of_disjoint hd, card_image_of_injOn hs, card_image_of_injOn ht] at this

theorem ordered_restricted {op : ℝ → ℝ → ℝ} (hw : Set.InjOn w ↑S)
    (hs : ∀ x ∈ S, StrictMono (op (w x))) (hc : ∀ a b, op a b = op b a)
    (hmem : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → op (w x) (w y) ∈ D) :
    2 * S.card ≤ D.card + 3 := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp
  obtain ⟨x, hx, hmin⟩ := S.exists_min_image w h
  obtain ⟨y, hy, hmax⟩ := S.exists_max_image w h
  let U := S.erase x
  let V := U.erase y
  have hu : U ⊆ S := erase_subset ..
  have hv : V ⊆ U := erase_subset ..
  have hbound : U.card + V.card ≤ D.card := by
    apply count_disjoint (u := fun t => op (w x) (w t)) (v := fun t => op (w y) (w t))
    · exact fun _ ha _ hb he => hw (hu ha) (hu hb) ((hs x hx).injective he)
    · exact fun _ ha _ hb he => hw (hu (hv ha)) (hu (hv hb)) ((hs y hy).injective he)
    · exact fun _ ht => hmem _ hx _ (hu ht) (mem_erase.mp ht).1.symm
    · exact fun _ ht => hmem _ hy _ (hu (hv ht)) (mem_erase.mp ht).1.symm
    · intro a ha b hb
      have hlt : w x < w b := (hmin b (hu (hv hb))).lt_of_ne
        (fun he => (mem_erase.mp (hv hb)).1 (hw (hu (hv hb)) hx he.symm))
      exact ((hs x hx).monotone (hmax a (hu ha))).trans_lt
        ((hc (w x) (w y)).trans_lt ((hs y hy) hlt))
  have hcu : U.card = S.card - 1 := card_erase_of_mem hx
  have hcv : U.card - 1 ≤ V.card := by
    unfold V
    rw [card_erase_eq_ite (s := U) (a := y)]
    split <;> omega
  omega

theorem positive_products (hs : S.Nonempty) (ht : T.Nonempty)
    (hu : Set.InjOn u ↑S) (hv : Set.InjOn v ↑T)
    (hpu : ∀ x ∈ S, 0 < u x) (hpv : ∀ y ∈ T, 0 < v y)
    (hm : ∀ x ∈ S, ∀ y ∈ T, u x * v y ∈ D) :
    S.card + T.card ≤ D.card + 1 := by
  obtain ⟨x, hx, hmin⟩ := S.exists_min_image u hs
  obtain ⟨y, hy, hmax⟩ := T.exists_max_image v ht
  have hbound : T.card + (S.erase x).card ≤ D.card := by
    apply count_disjoint (u := fun t => u x * v t) (v := fun s => u s * v y)
    · exact fun _ ha _ hb he => hv ha hb (mul_left_cancel₀ (hpu _ hx).ne' he)
    · exact fun _ ha _ hb he => hu (mem_erase.mp ha).2 (mem_erase.mp hb).2
        (mul_right_cancel₀ (hpv _ hy).ne' he)
    · exact hm _ hx
    · exact fun _ ha => hm _ (mem_erase.mp ha).2 _ hy
    · intro a ha b hb
      obtain ⟨hne, hb'⟩ := mem_erase.mp hb
      have hlt := (hmin b hb').lt_of_ne (fun he => hne (hu hb' hx he.symm))
      exact (mul_le_mul_of_nonneg_left (hmax _ ha) (hpu _ hx).le).trans_lt
        (mul_lt_mul_of_pos_right hlt (hpv _ hy))
  rw [card_erase_of_mem hx] at hbound
  omega

theorem para_lower (ha : ∀ x ∈ A, Par x) :
    2 * A.card ≤ (codes A).card + 3 := by
  refine le_trans ?_ (Nat.add_le_add_right
    (show ((codes A).image chart).card ≤ (codes A).card from card_image_le) 3)
  apply ordered_restricted (w := Complex.re) (op := (· + ·))
    (fun _ hx _ hy => (ha _ hx).eq (ha _ hy)) (fun _ _ _ _ h => add_lt_add_right h _) add_comm
  intro x hx y hy hn
  exact mem_image.mpr ⟨_, code_sub_mem hx hy hn, (ha _ hx).slope (ha _ hy) hn⟩

end Directions
