/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.ProjectionRank

/-!
# Integer ranks before entire blocks of simultaneous crossings
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection.Raw

open Wiring Function

variable {P : Finset ℂ} {i j k l : ℤ} {x y : ℂ}

def rank (P : Finset ℂ) (j i : ℤ) :=
  if live P i then spot P (column P j * slots P) (point P i) else i

theorem rank_eq (hi : live P i) (j : ℤ) :
    rank P j i = spot P (column P j * slots P) (point P i) := by rw [rank,ite_eq_left hi]

theorem rank_ext (hi : ¬live P i) (j : ℤ) : rank P j i = i := by rw [rank,ite_eq_right hi]

theorem rank_place (hp : Clean P) (hx : x ∈ P) (j : ℤ) :
    rank P j (spot P (Projection.first P) x) = spot P (column P j * slots P) x := by
  rw [rank_eq (place_live hp _ hx),point_place hp hx]

theorem rank_live (hp : Clean P) (j : ℤ) (hi : live P i) : live P (rank P j i) := by
  rw [rank_eq hi]
  exact place_live hp _ (point_spec hp hi).1

theorem live_iff (hp : Clean P) : live P (rank P j i) ↔ live P i := by
  by_cases hi : live P i
  · exact iff_of_true (rank_live hp j hi) hi
  rw [rank_ext hi]

theorem rank_injective (hp : Clean P) (j : ℤ) : Injective (rank P j) := by
  intro i k he
  by_cases hi : live P i
  · have hk : live P k := (live_iff (i:=k) (j:=j) hp).mp (he ▸ rank_live hp j hi)
    rw [rank_eq hi,rank_eq hk] at he
    exact point_injective hp hi hk (hp.place_inj _ (point_spec hp hi).1
      (point_spec hp hk).1 he)
  have hk : ¬live P k := fun hh => hi ((live_iff (i:=i) (j:=j) hp).mp
    (he.symm ▸ rank_live hp j hh))
  rwa [rank_ext hi,rank_ext hk] at he

theorem rank_bij (hp : Clean P) (j : ℤ) : Bijective (rank P j) := by
  refine ⟨rank_injective hp j,?_⟩
  intro i
  by_cases hi : live P i
  · obtain ⟨x,hx,he⟩ := place_get hp (column P j * slots P) hi
    exact ⟨_,(rank_place hp hx j).trans he⟩
  exact ⟨i,rank_ext hi j⟩

theorem initial (hp : Clean P) (i : ℤ) : rank P 0 i = i := by
  by_cases hi : live P i
  · rw [rank_eq hi,show column P 0 * slots P = Projection.first P by simp [column,Projection.first]]
    exact (point_spec hp hi).2
  exact rank_ext hi _

theorem moment_lt (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y) (a : ℕ) :
    moment P x y < a * slots P ↔ tick P x y < a := by
  have hs : offset P x y < slots P :=
    (show Event P (moment P x y) x y from ⟨hx,hy,hn,rfl⟩).small
  unfold moment
  constructor
  · intro h
    exact Nat.lt_of_mul_lt_mul_right ((Nat.le_add_right _ _).trans_lt h)
  intro h
  have hl := Nat.mul_le_mul_right (slots P) h
  rw [Nat.succ_mul] at hl
  exact lt_of_lt_of_le (Nat.add_lt_add_left hs _) hl

theorem before_block (hx : x ∈ P) (hy : y ∈ P) (a : ℕ) :
    beforeAt P (a*slots P) x y ↔ precedes P a x y := by
  by_cases hn : x = y
  · simp [hn,beforeAt,precedes]
  unfold beforeAt precedes
  rw [← not_lt, moment_lt hx hy hn,not_lt]

theorem rank_order (hp : Clean P) (hi : live P i) (hk : live P k) (j : ℤ) :
    rank P j i < rank P j k ↔ precedes P (column P j) (point P i) (point P k) := by
  rw [rank_eq hi,rank_eq hk,← before_block (point_spec hp hi).1 (point_spec hp hk).1]
  exact Int.ofNat_lt.trans (hp.iff (point_spec hp hi).1 (point_spec hp hk).1)

theorem rank_value (hp : Clean P) (hi : live P i) (j : ℤ) :
    rank P j i = place P (column P j) (point P i) := by
  have he : prev P (column P j * slots P) (point P i) =
      Wiring.lower P (column P j) (point P i) := by
    ext x
    rw [prev_iff,Wiring.lower,mem_filter]
    exact and_congr_right fun hx => before_block hx (point_spec hp hi).1 _
  rw [rank_eq hi,spot,place,he]

end Directions.BandGap.Lift.Rank.Projection.Raw
