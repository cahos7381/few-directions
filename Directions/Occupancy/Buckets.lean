module

public import Directions.Occupancy.Basic

/-!
# Counting triples in small blocks

In a family of sets with pairwise intersections of size at most two, a
triple of distinct elements belongs to at most one set. A coarse label
and a short within-block label suffice to bound the number of triples
whose three coarse labels agree.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Blocks

variable {α β γ ι : Type*} [DecidableEq β] {B : Finset α} {f : α → β} {k : ℕ}

def bucket (f : α → β) (B : Finset α) (b : β) := B.filter fun x => f x = b

def rich (f : α → β) (B : Finset α) (k : ℕ) :=
  B.filter fun x => k < (bucket f B (f x)).card

theorem mem_bucket {b : β} {x : α} : x ∈ bucket f B b ↔ x ∈ B ∧ f x = b := mem_filter

theorem mem_rich {x : α} : x ∈ rich f B k ↔ x ∈ B ∧ k < (bucket f B (f x)).card := mem_filter

theorem rich_bound (f : α → β) (B : Finset α) (k : ℕ) :
    B.card ≤ k * (B.image f).card + (rich f B k).card := by
  let light := B.filter fun x => ¬ k < (bucket f B (f x)).card
  have hl : light.card ≤ k * (B.image f).card := by
    apply card_le_mul_card_image_of_maps_to (fun x hx => mem_image_of_mem f (mem_filter.mp hx).1)
    intro b _
    by_cases hb : (bucket f B b).card ≤ k
    · exact (card_le_card (show (light.filter fun x => f x = b) ⊆ bucket f B b from
        fun _ hx => mem_bucket.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩)).trans hb
    · have hem : (light.filter fun x => f x = b) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨h, rfl⟩ := mem_filter.mp hx
        exact (mem_filter.mp h).2 (lt_of_not_ge hb)
      rw [hem, card_empty]
      omega
  have he : (rich f B k).card + light.card = B.card :=
    card_filter_add_card_filter_not _
  omega

section Triples
variable [DecidableEq α]

def triples (f : α → β) (B : Finset α) : Finset (α × α × α) :=
  (B ×ˢ B ×ˢ B).filter fun p =>
    f p.2.1 = f p.1 ∧ f p.2.2 = f p.1 ∧
    p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

theorem mem_triples {p : α × α × α} : p ∈ triples f B ↔
    (p.1 ∈ B ∧ p.2.1 ∈ B ∧ p.2.2 ∈ B) ∧
    f p.2.1 = f p.1 ∧ f p.2.2 = f p.1 ∧
    p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 := by
  simp only [triples, mem_filter, mem_product]

theorem rich_le_triples (f : α → β) (B : Finset α) :
    (rich f B 2).card ≤ (triples f B).card := by
  apply card_le_card_of_surjOn Prod.fst
  intro x hx
  obtain ⟨hm, ht⟩ := mem_rich.mp hx
  have hxb : x ∈ bucket f B (f x) := mem_bucket.mpr ⟨hm, rfl⟩
  have he : 1 < ((bucket f B (f x)).erase x).card := by
    rw [card_erase_of_mem hxb]; omega
  obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp he
  obtain ⟨hyx, hy'⟩ := mem_erase.mp hy
  obtain ⟨hzx, hz'⟩ := mem_erase.mp hz
  obtain ⟨hyB, hyf⟩ := mem_bucket.mp hy'
  obtain ⟨hzB, hzf⟩ := mem_bucket.mp hz'
  exact ⟨(x, y, z), mem_triples.mpr ⟨⟨hm, hyB, hzB⟩, hyf, hzf, hyx.symm, hzx.symm, hyz⟩, rfl⟩

theorem triples_mono {S : Finset α} (h : B ⊆ S) : triples f B ⊆ triples f S := by
  intro p hp
  obtain ⟨⟨hx, hy, hz⟩, hrest⟩ := mem_triples.mp hp
  exact mem_triples.mpr ⟨⟨h hx, h hy, h hz⟩, hrest⟩

theorem triples_disjoint {S : Finset α} (h : (B ∩ S).card ≤ 2) :
    Disjoint (triples f B) (triples f S) := by
  intro T ht hu
  rw [le_bot_iff]
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨⟨hx, hy, hz⟩, _, _, hxy, hxz, hyz⟩ := mem_triples.mp (ht hp)
  obtain ⟨⟨hx', hy', hz'⟩, _⟩ := mem_triples.mp (hu hp)
  exact (not_lt.mpr h) (two_lt_card.mpr ⟨_, mem_inter.mpr ⟨hx, hx'⟩,
    _, mem_inter.mpr ⟨hy, hy'⟩, _, mem_inter.mpr ⟨hz, hz'⟩, hxy, hxz, hyz⟩)

theorem triples_upper {short : α → γ} {C : Finset γ}
    (hc : ∀ x ∈ B, short x ∈ C)
    (hi : ∀ x ∈ B, ∀ y ∈ B, f x = f y → short x = short y → x = y) :
    (triples f B).card ≤ B.card * C.card ^ 2 := by
  rw [sq, ← card_product, ← card_product]
  apply card_le_card_of_injOn (fun p => (p.1, short p.2.1, short p.2.2))
  · intro p hp
    obtain ⟨⟨hx, hy, hz⟩, _⟩ := mem_triples.mp hp
    exact mem_product.mpr ⟨hx, mem_product.mpr ⟨hc _ hy, hc _ hz⟩⟩
  · rintro ⟨x, y, z⟩ hp ⟨x', y', z'⟩ hp' he
    obtain ⟨⟨_, hy, hz⟩, hyf, hzf, _⟩ := mem_triples.mp hp
    obtain ⟨⟨_, hy', hz'⟩, hyf', hzf', _⟩ := mem_triples.mp hp'
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, hey, hez⟩ := he
    exact Prod.ext rfl (Prod.ext (hi _ hy _ hy' (hyf.trans hyf'.symm) hey)
      (hi _ hz _ hz' (hzf.trans hzf'.symm) hez))

theorem pack {I : Finset ι} {S : ι → Finset α} {s : ℕ} {short : α → γ} {C : Finset γ}
    (hc : ∀ x ∈ B, short x ∈ C)
    (hi : ∀ x ∈ B, ∀ y ∈ B, f x = f y → short x = short y → x = y)
    (hsub : ∀ i ∈ I, S i ⊆ B)
    (hsize : ∀ i ∈ I, 2 * ((S i).image f).card + s ≤ (S i).card)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (S i ∩ S j).card ≤ 2) :
    I.card * s ≤ B.card * C.card ^ 2 := by
  have hd : (I : Set ι).PairwiseDisjoint fun i => triples f (S i) :=
    fun i hi j hj hne => triples_disjoint (hpair i hi j hj hne)
  have hle : I.biUnion (fun i => triples f (S i)) ⊆ triples f B := by
    intro p hp
    obtain ⟨i, hi', hm⟩ := mem_biUnion.mp hp
    exact triples_mono (hsub i hi') hm
  refine le_trans ?_ ((card_le_card hle).trans (triples_upper hc hi))
  rw [card_biUnion hd, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi'
  have := hsize i hi'
  have := rich_bound f (S i) 2
  have := rich_le_triples f (S i)
  omega

end Triples
end Blocks
end Directions
