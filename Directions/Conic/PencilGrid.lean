module

public import Directions.Occupancy.GraphFamily

/-!
# A uniform incidence count for ordered graphs determined by three points
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Directions.ViewPencils
open Grid

variable {D : Finset ℝ} {L R : ℕ} {u v w e f g : ℝ}

open Blocks

variable {ι : Type*} {I : Finset ι} {T : ι → Finset Pt} {Rel : ι → Pt → Prop}

/-- The term involving triples is paid only once on the whole grid. -/
theorem ordered_total (hr : 0 < R) (hd : D.card ≤ R^5)
    (hs : ∀ i ∈ I, T i ⊆ D ×ˢ D) (ho : ∀ i ∈ I, Ordered (T i))
    (hp : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (T i ∩ T j).card ≤ 2) :
    ∑ i ∈ I, (T i).card ≤ I.card * (4*R^4) + 4096*R^14 := by
  let b := coarse D D (R*8)
  let a := offset D D (R*8)
  have hlen : 0 < R*8 := by omega
  have hc : ∀ p ∈ D ×ˢ D, a p ∈ range (R*8) ×ˢ range (R*8) :=
    fun p _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hlen),
      mem_range.mpr (Nat.mod_lt _ hlen)⟩
  have hi : ∀ p ∈ D ×ˢ D, ∀ q ∈ D ×ˢ D, b p = b q → a p = a q → p = q := by
    intro p hp q hq hb ha
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hx',hy'⟩ := mem_product.mp hq
    exact Prod.ext (rank_recover hx hx' (congrArg Prod.fst hb) (congrArg Prod.fst ha))
      (rank_recover hy hy' (congrArg Prod.snd hb) (congrArg Prod.snd ha))
  have hdis : (I : Set ι).PairwiseDisjoint fun i => triples b (T i) :=
    fun i hi j hj hn => triples_disjoint (hp i hi j hj hn)
  have hsub : I.biUnion (fun i => triples b (T i)) ⊆ triples b (D ×ˢ D) := by
    intro p hp
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hp
    exact triples_mono (hs i hi) ht
  have he := (card_le_card hsub).trans (triples_upper hc hi)
  rw [card_biUnion hdis,card_product,card_product,card_range] at he
  have hx : D.card ≤ R*R^4 := hd.trans_eq (by ring)
  calc
    _ ≤ ∑ i ∈ I, (4*R^4 + (triples b (T i)).card) := by
      apply sum_le_sum
      intro i hi
      have hh : ((T i).image b).card ≤ 2*(R^4 / 8)+1 := occupied hr hx hx (ho i hi)
      have ht := rich_bound b (T i) 2
      have hu := rich_le_triples b (T i)
      have : 0 < R^4 := pow_pos hr _
      omega
    _ ≤ I.card * (4*R^4) + D.card * D.card * (R*8 * (R*8))^2 := by
      rw [sum_add_distrib,sum_const,smul_eq_mul]
      exact Nat.add_le_add_left he _
    _ ≤ I.card * (4*R^4) + R^5 * R^5 * (R*8 * (R*8))^2 :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul hd hd)) _
    _ = _ := by ring

theorem grid_total (hr : 0 < R) (hd : D.card ≤ R^5)
    (ho : ∀ i ∈ I, Orderable (Rel i)) (hp : DeterminedByThree Rel I)
    (hs : ∀ i ∈ I, T i ⊆ D ×ˢ D) (ht : ∀ i ∈ I, ∀ p ∈ T i, Rel i p) :
    ∑ i ∈ I, (T i).card ≤ 16*(I.card * (4*R^4) + 4096*R^14) := by
  have hx : ∀ i ∈ I, ∃ U ⊆ T i, (T i).card ≤ 16 * U.card ∧ Ordered U :=
    fun i hi => ho i hi (T i) (ht i hi)
  choose! U hu hcard hord using hx
  have hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (U i ∩ U j).card ≤ 2 := by
    intro i hi j hj hn
    by_contra! h
    obtain ⟨p,hp',q,hq,r,hr',hpq,hpr,hqr⟩ := two_lt_card.mp h
    exact hn (hp i hi j hj p q r hpq hpr hqr
      (ht i hi _ (hu i hi (mem_inter.mp hp').1)) (ht i hi _ (hu i hi (mem_inter.mp hq).1))
      (ht i hi _ (hu i hi (mem_inter.mp hr').1)) (ht j hj _ (hu j hj (mem_inter.mp hp').2))
      (ht j hj _ (hu j hj (mem_inter.mp hq).2)) (ht j hj _ (hu j hj (mem_inter.mp hr').2)))
  refine (sum_le_sum hcard).trans ?_
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (ordered_total hr hd (fun i hi => (hu i hi).trans (hs i hi))
    hord hpair)

end Directions.ViewPencils
