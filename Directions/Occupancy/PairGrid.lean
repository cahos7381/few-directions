module

public import Directions.Occupancy.GraphFamily
public import Directions.Occupancy.Intersections

/-!
# A two-sample grid estimate for a family of bounded multiplicity

In this variant any pair of distinct samples lies on at most two graphs.
It saves two powers of the block length compared with the three-sample estimate.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Blocks
variable {α β γ ι : Type*} [DecidableEq α] [DecidableEq β]
variable {B : Finset α} {f : α → β}

def pairs (f : α → β) (B : Finset α) : Finset (α × α) :=
  (B ×ˢ B).filter fun p => f p.2 = f p.1 ∧ p.1 ≠ p.2

theorem mem_pairs {p : α × α} : p ∈ pairs f B ↔
    (p.1 ∈ B ∧ p.2 ∈ B) ∧ f p.2 = f p.1 ∧ p.1 ≠ p.2 := by
  simp only [pairs, mem_filter, mem_product]

theorem many_pairs (f : α → β) (B : Finset α) :
    B.card ≤ (B.image f).card + (pairs f B).card := by
  have hl : (rich f B 1).card ≤ (pairs f B).card := by
    apply card_le_card_of_surjOn Prod.fst
    intro x hx
    obtain ⟨hm, ht⟩ := mem_rich.mp hx
    obtain ⟨y, hy, z, hz, hn⟩ := one_lt_card.mp ht
    have he : ∃ y ∈ bucket f B (f x), x ≠ y := by
      by_cases h : x = y
      · subst x; exact ⟨z, hz, hn⟩
      · exact ⟨y, hy, h⟩
    obtain ⟨w, hw, hn⟩ := he
    obtain ⟨hw, hf⟩ := mem_bucket.mp hw
    exact ⟨(x, w), mem_pairs.mpr ⟨⟨hm, hw⟩, hf, hn⟩, rfl⟩
  have := rich_bound f B 1
  omega

theorem pairs_upper {short : α → γ} {C : Finset γ}
    (hc : ∀ x ∈ B, short x ∈ C)
    (hi : ∀ x ∈ B, ∀ y ∈ B, f x = f y → short x = short y → x = y) :
    (pairs f B).card ≤ B.card * C.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => (p.1, short p.2))
  · intro p hp
    obtain ⟨⟨hx, hy⟩, _⟩ := mem_pairs.mp hp
    exact mem_product.mpr ⟨hx, hc _ hy⟩
  · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' he
    obtain ⟨⟨_, hy⟩, hyf, _⟩ := mem_pairs.mp hp
    obtain ⟨⟨_, hy'⟩, hyf', _⟩ := mem_pairs.mp hp'
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, hey⟩ := he
    exact Prod.ext rfl (hi _ hy _ hy' (hyf.trans hyf'.symm) hey)

theorem pack_pairs {M : ℕ} {I : Finset ι} {S : ι → Finset α} {s : ℕ} {short : α → γ} {C : Finset γ}
    (hc : ∀ x ∈ B, short x ∈ C)
    (hi : ∀ x ∈ B, ∀ y ∈ B, f x = f y → short x = short y → x = y)
    (hsub : ∀ i ∈ I, S i ⊆ B)
    (hsize : ∀ i ∈ I, ((S i).image f).card + s ≤ (S i).card)
    (hpair : ∀ p q, p ≠ q → (I.filter fun i => p ∈ S i ∧ q ∈ S i).card ≤ M) :
    I.card * s ≤ B.card * C.card * M := by
  have hm (i : ι) (h : i ∈ I) : pairs f (S i) ⊆ pairs f B := by
    intro p hp
    obtain ⟨⟨hx, hy⟩, hr⟩ := mem_pairs.mp hp
    exact mem_pairs.mpr ⟨⟨hsub i h hx, hsub i h hy⟩, hr⟩
  calc
    _ ≤ ∑ i ∈ I, (pairs f (S i)).card := by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun i h => ?_
      have := hsize i h
      have := many_pairs f (S i)
      omega
    _ ≤ (pairs f B).card * M := by
      rw [Incidence.count_both _ _ _ hm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun p hp => ?_
      refine le_trans (card_le_card ?_) (hpair p.1 p.2 (mem_pairs.mp hp).2.2)
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_pairs.mp (mem_filter.mp hi).2).1⟩
    _ ≤ _ := Nat.mul_le_mul_right _ (pairs_upper hc hi)

end Blocks

namespace Grid

variable {ι : Type*} {R : ι → Pt → Prop} {I : Finset ι}
variable {X Y : Finset ℝ} {s K : ℕ}

def TwoPerPair (R : ι → Pt → Prop) (I : Finset ι) : Prop :=
  ∀ p q : Pt, p ≠ q → ∀ J ⊆ I, (∀ i ∈ J, R i p ∧ R i q) → J.card ≤ 2

theorem ordered_pair_bound {M : ℕ} {T : ι → Finset Pt}
    (hK : 0 < K) (hs : 8 ≤ s)
    (hx : X.card ≤ K * s) (hy : Y.card ≤ K * s)
    (hsub : ∀ i ∈ I, T i ⊆ X ×ˢ Y)
    (hord : ∀ i ∈ I, Ordered (T i))
    (hsize : ∀ i ∈ I, 2 * s ≤ (T i).card)
    (hrel : ∀ i ∈ I, ∀ p ∈ T i, R i p)
    (hd : ∀ p q : Pt, p ≠ q → ∀ J ⊆ I, (∀ i ∈ J, R i p ∧ R i q) → J.card ≤ M) :
    I.card * s ≤ X.card * Y.card * ((K * 8) * (K * 8)) * M := by
  classical
  let L := K * 8
  have hL : 0 < L := by unfold L; positivity
  have hc : ∀ p ∈ X ×ˢ Y, offset X Y L p ∈ range L ×ˢ range L :=
    fun p _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hL), mem_range.mpr (Nat.mod_lt _ hL)⟩
  have hi : ∀ p ∈ X ×ˢ Y, ∀ q ∈ X ×ˢ Y,
      coarse X Y L p = coarse X Y L q → offset X Y L p = offset X Y L q → p = q := by
    intro p hp q hq hb hr
    obtain ⟨hpx, hpy⟩ := mem_product.mp hp
    obtain ⟨hqx, hqy⟩ := mem_product.mp hq
    exact Prod.ext (rank_recover hpx hqx (congrArg Prod.fst hb) (congrArg Prod.fst hr))
      (rank_recover hpy hqy (congrArg Prod.snd hb) (congrArg Prod.snd hr))
  have hB (i : ι) (hi : i ∈ I) : ((T i).image (coarse X Y L)).card + s ≤ (T i).card := by
    have := occupied hK hx hy (hord i hi)
    have := hsize i hi
    unfold L
    omega
  have hp (p q : Pt) (hn : p ≠ q) : (I.filter fun i => p ∈ T i ∧ q ∈ T i).card ≤ M := by
    apply hd p q hn _ (filter_subset ..)
    intro i hi
    obtain ⟨hi, h, h'⟩ := mem_filter.mp hi
    exact ⟨hrel _ hi _ h, hrel _ hi _ h'⟩
  have hb := Blocks.pack_pairs hc hi hsub hB hp
  rwa [card_product, card_product, card_range] at hb

theorem pair_bound (hK : 0 < K) (hs : 8 ≤ s)
    (hx : X.card ≤ K * s) (hy : Y.card ≤ K * s)
    (hh : ∀ i ∈ I, Hits (R i) X Y (32 * s))
    (ho : ∀ i ∈ I, Orderable (R i)) (hd : TwoPerPair R I) :
    I.card * s ≤ X.card * Y.card * ((K * 8) * (K * 8)) * 2 := by
  classical
  have hT : ∀ i ∈ I, ∃ T : Finset Pt, T ⊆ X ×ˢ Y ∧ Ordered T ∧
      2 * s ≤ T.card ∧ ∀ p ∈ T, R i p := by
    intro i hi
    obtain ⟨S, hS, hn, hr⟩ := hh i hi
    obtain ⟨T, ht, hc, hto⟩ := ho i hi S hr
    exact ⟨T, ht.trans hS, hto, by omega, fun _ he => hr _ (ht he)⟩
  choose! T hsub hord hsize hrel using hT
  exact ordered_pair_bound hK hs hx hy hsub hord hsize hrel hd

end Grid
end Directions
