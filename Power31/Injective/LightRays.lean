/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.LightLines

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rich.Witness

variable {ι α : Type*} {L : Finset ι} {X Y : Finset α} {A B : ι → Finset α}
variable {s n m K H : ℕ}

theorem Separated.of_subset (h : Separated L A) (hs : ∀ l ∈ L, B l ⊆ A l) :
    Separated L B := by
  intro l hl j hj ne
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hp
  obtain ⟨hx',hy',_⟩ := mem_offDiag.mp hq
  exact disjoint_left.mp (h hl hj ne) (mem_offDiag.mpr ⟨hs l hl hx,hs l hl hy,hne⟩)
    (mem_offDiag.mpr ⟨hs j hj hx',hs j hj hy',hne⟩)

theorem Separated.small_pairs (h : Separated L B)
    {E : Finset (α × α)} (he : ∀ l ∈ L, (B l).offDiag ⊆ E) :
    ∑ l ∈ L, (B l).offDiag.card ≤ E.card := by
  rw [←card_biUnion h]
  exact card_le_card (biUnion_subset.mpr he)

/-- The number of labels incident at each target controls its contribution. -/
theorem tag_count {β : Type*} (J : Finset β) (tag : ι → β)
    (ht : ∀ l ∈ L, tag l ∈ J)
    (ha : ∀ l ∈ L, A l ⊆ X)
    (hu : ∀ l ∈ L, ∀ j ∈ L, ∀ x ∈ A l, x ∈ A j → tag l=tag j → l=j) :
    weight L A ≤ J.card * X.card := by
  have hu' : (L : Set ι).PairwiseDisjoint (fun l => ({tag l} : Finset β) ×ˢ A l) := by
    intro l hl j hj ne
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    obtain ⟨h₃,h₄⟩ := mem_product.mp hq
    exact ne (hu l hl j hj _ h₂ h₄ ((mem_singleton.mp h₁).symm.trans (mem_singleton.mp h₃)))
  have hs : (L.biUnion (fun l => ({tag l} : Finset β) ×ˢ A l)) ⊆ J ×ˢ X := by
    refine biUnion_subset.mpr fun l hl => ?_
    exact product_subset_product (singleton_subset_iff.mpr (ht l hl)) (ha l hl)
  simpa only [weight,card_biUnion hu',card_product,card_singleton,one_mul] using card_le_card hs

theorem ray_lower {cover : α → Finset α}
    (hc : ∀ x ∈ X, m ≤ (cover x).card)
    (hp : ∀ x ∈ X, ∀ y ∈ cover x, ∃ l ∈ L, x ∈ A l ∧ y ∈ B l) :
    m * X.card ≤ rays L A B := by
  have h : (X.biUnion (fun x => ({x} : Finset α) ×ˢ cover x)) ⊆
      L.biUnion (fun l => A l ×ˢ B l) := by
    intro p hp'
    obtain ⟨x,hx,hh⟩ := mem_biUnion.mp hp'
    obtain ⟨ha,hb⟩ := mem_product.mp hh
    obtain ⟨l,hl,h₁,h₂⟩ := hp x hx _ hb
    exact mem_biUnion.mpr ⟨l,hl,mem_product.mpr ⟨(mem_singleton.mp ha).symm ▸ h₁,h₂⟩⟩
  have hd : (X : Set α).PairwiseDisjoint (fun x => ({x} : Finset α) ×ˢ cover x) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro p hp hq
    exact ne ((mem_singleton.mp (mem_product.mp hp).1).symm.trans
      (mem_singleton.mp (mem_product.mp hq).1))
  have hw := (card_le_card h).trans card_biUnion_le
  simp only [card_biUnion hd,card_product,card_singleton,one_mul] at hw
  apply le_trans _ hw
  simpa only [sum_const,smul_eq_mul,mul_comm m] using sum_le_sum hc

variable {P : Finset ℂ} {F : ι → Finset ℂ} {J : ℕ}

/-- A second-moment estimate for any selected family of genuine lines. -/
theorem squares (h : Separated L F) (hs : ∀ l ∈ L, F l ⊆ P)
    (hc : ∀ l ∈ L, Collinear ℝ (F l : Set ℂ)) (hk : 0<K) :
    ∑ l ∈ L, (F l).card^2 ≤ K*weight L F + (richPairs P K).card := by
  let U := L.filter fun l => K ≤ (F l).card
  have hd : Separated U F :=
    fun _ hl _ hj => h (mem_filter.mp hl).1 (mem_filter.mp hj).1
  have hb : ∑ l ∈ U, (F l).offDiag.card ≤ (richPairs P K).card := by
    apply hd.small_pairs
    intro l hl p hp
    obtain ⟨hl,hn⟩ := mem_filter.mp hl
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hp
    refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨hs _ hl hx,hs _ hl hy,hne⟩,hn.trans ?_⟩
    refine card_le_card ?_
    intro z hz
    refine mem_filter.mpr ⟨hs _ hl hz,(hc _ hl).subset ?_⟩
    intro w hw
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hi : ∑ l ∈ L, (F l).card^2 ≤ K*weight L F + ∑ l ∈ U, (F l).offDiag.card := by
    unfold weight U
    rw [mul_sum,sum_filter,←sum_add_distrib]
    refine sum_le_sum ?_
    intro l _
    rw [offDiag_card,sq]
    split
    · have hh := Nat.mul_le_mul_right (F l).card (show (1:ℕ) ≤ K from hk)
      rw [one_mul] at hh
      omega
    exact le_add_right (Nat.mul_le_mul_right _ (by omega))
  exact hi.trans (Nat.add_le_add_left hb _)

theorem exceptions_on_lines (h : Separated L F)
    {R : Finset ℂ} {V : ι → Finset ℂ}
    (hs : ∀ l ∈ L, F l ⊆ P)
    (hc : ∀ l ∈ L, Collinear ℝ (F l : Set ℂ)) (hk : 0<K)
    (hp : LineBound P J)
    (hR : ∀ l ∈ L, V l ⊆ R) (hV : ∀ l ∈ L, V l ⊆ F l)
    (hr : 2 * m * R.card ≤ rays L V F)
    (ht : K*(K*weight L F) + 9*K*J*P.card + 1152*P.card^2 ≤ K * m^2) :
    m * R.card ≤ weight L F := by
  refine exceptional (h.of_subset hV) hR hr ?_
  apply le_of_mul_le_mul_left _ hk
  have h₁ := Nat.mul_le_mul_left K (squares h hs hc hk)
  have h₂ := richPairs_size hp hk
  linarith only [ht,h₁,h₂]

end Directions.BandGap.Lift.Rich.Witness
