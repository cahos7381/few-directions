module

public import Directions.Occupancy.Buckets

/-!
# A grid bound for monotone graphs

Partition both axes into consecutive blocks of length 8K. On each monotone
graph the block indices move in predictable directions, hence at most
2 floor(s/8) + 1 cells are visited. The triple count gives a linear bound
for any family of such graphs determined by three samples.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Grid

section Ranks
variable {α : Type*} [LinearOrder α] {X : Finset α} {x y : α} {K s : ℕ}

def rank (X : Finset α) (x : α) : ℕ := (X.filter (· < x)).card

theorem rank_mono (X : Finset α) (h : x ≤ y) : rank X x ≤ rank X y := by
  apply card_le_card
  intro z hz
  exact mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans_le h⟩

theorem rank_strict (hx : x ∈ X) (h : x < y) : rank X x < rank X y := by
  apply card_lt_card
  refine ⟨?_, ?_⟩
  · intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans h⟩
  · intro hs
    exact (lt_irrefl _) (mem_filter.mp (hs (mem_filter.mpr ⟨hx, h⟩))).2

theorem rank_inj (X : Finset α) : Set.InjOn (rank X) ↑X := by
  intro x hx y hy he
  exact le_antisymm (le_of_not_gt fun h => (rank_strict hy h).ne he.symm)
    (le_of_not_gt fun h => (rank_strict hx h).ne he)

theorem rank_lt (hx : x ∈ X) : rank X x < X.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _, fun hs => (lt_irrefl _) (mem_filter.mp (hs hx)).2⟩

theorem block_le (hK : 0 < K) (hX : X.card ≤ K * s) (x : α) :
    rank X x / (K * 8) ≤ s / 8 := by
  have hl : rank X x ≤ K * s := (card_le_card (filter_subset _ _)).trans hX
  exact (Nat.div_le_div_right hl).trans_eq (Nat.mul_div_mul_left _ _ hK)

theorem rank_recover (hx : x ∈ X) (hy : y ∈ X)
    (hb : rank X x / K = rank X y / K) (hr : rank X x % K = rank X y % K) : x = y := by
  apply rank_inj X hx hy
  calc
    _ = K * (rank X x / K) + rank X x % K := (Nat.div_add_mod _ _).symm
    _ = K * (rank X y / K) + rank X y % K := by rw [hb, hr]
    _ = _ := Nat.div_add_mod _ _

end Ranks

abbrev Pt := ℝ × ℝ

/-- The samples are allowed to run in either vertical direction. -/
def Ordered (S : Finset Pt) : Prop :=
  (∀ p ∈ S, ∀ q ∈ S, p.1 ≤ q.1 → p.2 ≤ q.2) ∨
   ∀ p ∈ S, ∀ q ∈ S, p.1 ≤ q.1 → q.2 ≤ p.2

def coarse (X Y : Finset ℝ) (L : ℕ) (p : Pt) : ℕ × ℕ :=
  (rank X p.1 / L, rank Y p.2 / L)

def offset (X Y : Finset ℝ) (L : ℕ) (p : Pt) : ℕ × ℕ :=
  (rank X p.1 % L, rank Y p.2 % L)

variable {S : Finset Pt} {X Y : Finset ℝ} {K s : ℕ}

theorem occupied (hK : 0 < K) (hx : X.card ≤ K * s) (hy : Y.card ≤ K * s) (ho : Ordered S) :
    (S.image (coarse X Y (K * 8))).card ≤ 2 * (s / 8) + 1 := by
  let f := coarse X Y (K * 8)
  have hle (p : Pt) : (f p).1 ≤ s / 8 ∧ (f p).2 ≤ s / 8 :=
    ⟨block_le hK hx _, block_le hK hy _⟩
  have hm (p q : Pt) (h : p.1 ≤ q.1) : (f p).1 ≤ (f q).1 :=
    Nat.div_le_div_right (rank_mono _ h)
  have hv (p q : Pt) (h : p.2 ≤ q.2) : (f p).2 ≤ (f q).2 :=
    Nat.div_le_div_right (rank_mono _ h)
  rw [← card_range (2 * (s / 8) + 1)]
  rcases ho with h | h
  · apply card_le_card_of_injOn (fun p => p.1 + p.2)
    · intro c hc
      obtain ⟨p, _, rfl⟩ := mem_image.mp hc
      change (f p).1 + (f p).2 ∈ _
      apply mem_range.mpr
      have := hle p
      omega
    · intro c hc d hd he
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hd
      change (f p).1 + (f p).2 = (f q).1 + (f q).2 at he
      change f p = f q
      rcases le_total p.1 q.1 with h1 | h1
      · have := hm p q h1
        have := hv p q (h p hp q hq h1)
        exact Prod.ext (by omega) (by omega)
      · have := hm q p h1
        have := hv q p (h q hq p hp h1)
        exact Prod.ext (by omega) (by omega)
  · apply card_le_card_of_injOn (fun p => p.1 + (s / 8 - p.2))
    · intro c hc
      obtain ⟨p, _, rfl⟩ := mem_image.mp hc
      change (f p).1 + (s / 8 - (f p).2) ∈ _
      apply mem_range.mpr
      have := hle p
      omega
    · intro c hc d hd he
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hd
      change (f p).1 + (s / 8 - (f p).2) = (f q).1 + (s / 8 - (f q).2) at he
      change f p = f q
      have := hle p
      have := hle q
      rcases le_total p.1 q.1 with h1 | h1
      · have := hm p q h1
        have := hv q p (h p hp q hq h1)
        exact Prod.ext (by omega) (by omega)
      · have := hm q p h1
        have := hv p q (h q hq p hp h1)
        exact Prod.ext (by omega) (by omega)

def constant (K : ℕ) : ℕ := K ^ 2 * (K * 8) ^ 4

theorem linear_bound {ι : Type*} {I : Finset ι} {T : ι → Finset Pt}
    (hK : 0 < K) (hs : 8 ≤ s) (hx : X.card ≤ K * s) (hy : Y.card ≤ K * s)
    (hsub : ∀ i ∈ I, T i ⊆ X ×ˢ Y)
    (ho : ∀ i ∈ I, Ordered (T i)) (ht : ∀ i ∈ I, 2 * s ≤ (T i).card)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (T i ∩ T j).card ≤ 2) :
    I.card ≤ constant K * s := by
  let L := K * 8
  have hL : 0 < L := by unfold L; positivity
  have hc : ∀ p ∈ X ×ˢ Y, offset X Y L p ∈ range L ×ˢ range L :=
    fun p _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hL),
      mem_range.mpr (Nat.mod_lt _ hL)⟩
  have hi : ∀ p ∈ X ×ˢ Y, ∀ q ∈ X ×ˢ Y,
      coarse X Y L p = coarse X Y L q → offset X Y L p = offset X Y L q → p = q := by
    intro p hp q hq hb hr
    obtain ⟨hpx, hpy⟩ := mem_product.mp hp
    obtain ⟨hqx, hqy⟩ := mem_product.mp hq
    exact Prod.ext (rank_recover hpx hqx (congrArg Prod.fst hb) (congrArg Prod.fst hr))
      (rank_recover hpy hqy (congrArg Prod.snd hb) (congrArg Prod.snd hr))
  have hsize : ∀ i ∈ I, 2 * ((T i).image (coarse X Y L)).card + s ≤ (T i).card := by
    intro i hi'
    have := occupied hK hx hy (ho i hi')
    have := ht i hi'
    unfold L
    omega
  have hb := Blocks.pack hc hi hsub hsize hpair
  rw [card_product, card_product, card_range] at hb
  apply Nat.le_of_mul_le_mul_right _ (show 0 < s by omega)
  calc
    _ ≤ X.card * Y.card * (L * L) ^ 2 := hb
    _ ≤ (K * s) * (K * s) * (L * L) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hy)
    _ = constant K * s * s := by unfold constant L; ring

end Grid
end Directions
