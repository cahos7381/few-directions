/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftNearby
public import Lift30.Fields.RealRow

/-!
# Extending labelled tuples after a small number of forbidden times
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Incidence

open MeasureTheory Topology Function Rank
open Directions.LatticeGap


variable {α β : Type*}

/-- Dependent product as an ordinary finset of pairs. -/
def chain (S : Finset α) (T : α → Finset β) : Finset (α × β) :=
  S.biUnion fun a => (T a).image (a,·)

theorem chain_mem {S : Finset α} {T : α → Finset β} {a : α} {b : β} :
    (a,b) ∈ chain S T ↔ a ∈ S ∧ b ∈ T a := by
  simp [chain]

theorem chain_lower {S : Finset α} {T : α → Finset β} {m k : ℕ}
    (hs : m ≤ S.card) (ht : ∀ a ∈ S, k ≤ (T a).card) :
    m*k ≤ (chain S T).card := by
  have hd : Set.PairwiseDisjoint (↑S) (fun a => (T a).image (a,·)) := by
    intro x _ y _ hne
    apply disjoint_left.mpr
    rintro p hp hq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    obtain ⟨b,_,he⟩ := mem_image.mp hq
    exact hne (congrArg Prod.fst he.symm)
  rw [chain,card_biUnion hd]
  refine (Nat.mul_le_mul_right k hs).trans ?_
  rw [← Nat.nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro a ha
  rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  exact ht a ha

variable {g : Tail.Grid ℤ} {S E : Finset ℤ} {x y : ℤ} {n m B : ℕ}

def ban (g : Tail.Grid ℤ) (n : ℕ) (E : Finset ℤ) (x : ℤ) :=
  (Tail.axis n).filter fun y => x ≠ y ∧ g.hit x y ∈ E

def band (B : ℕ) (t : ℤ) := (Tail.axis B).image (t+·)

theorem ban_small (g : Tail.Grid ℤ) (n : ℕ) (E : Finset ℤ) (x : ℤ) :
    (ban g n E x).card ≤ E.card := by
  refine card_le_card_of_injOn (g.hit x) (fun y hy => (mem_filter.mp hy).2.2) ?_
  intro y hy z hz he
  exact g.matching (mem_filter.mp hy).2.1 (mem_filter.mp hz).2.1 he

theorem band_small (B : ℕ) (t : ℤ) : (band B t).card ≤ 2*B+1 :=
  card_image_le.trans_eq (Tail.size_axis B)

theorem ban_clear (hy : y ∈ Tail.axis n) (he : y ∉ ban g n E x) (hxy : x ≠ y) :
    g.hit x y ∉ E :=
  fun hh => he (mem_filter.mpr ⟨hy,hxy,hh⟩)

theorem remove_small (h : 6*m ≤ S.card) (he : E.card ≤ 5*m) :
    m ≤ (S \ E).card := by
  have : S.card ≤ (S \ E).card + E.card := card_le_card_sdiff_add_card
  omega

end Directions.BandGap.Lift.Incidence
