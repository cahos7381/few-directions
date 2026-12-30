/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.ProjectionLabels

/-!
# Integer ranks of all particles with fixed exterior sites
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection

open Wiring

variable {P : Finset ℂ} {i j k : ℤ} {x : ℂ}

def live (P : Finset ℂ) (i : ℤ) := 0 ≤ i ∧ i < P.card

def sites (P : Finset ℂ) := Ico (0:ℤ) (P.card:ℤ)

def point (P : Finset ℂ) (i : ℤ) :=
  if h : ∃ x ∈ P, spot P (first P) x = i then h.choose else 0

def rank (P : Finset ℂ) (j i : ℤ) :=
  if live P i then spot P (column P j) (point P i) else i

@[simp] theorem mem_sites : i ∈ sites P ↔ live P i := mem_Ico

@[simp] theorem sites_card (P : Finset ℂ) : (sites P).card = P.card := by
  rw [sites,Int.card_Ico]
  omega

theorem place_live (hp : Clean P) (j : ℕ) (hx : x ∈ P) : live P (spot P j x) := by
  have hb := (hp.board j).bound x hx
  change (prev P j x).card < P.card at hb
  unfold live spot
  omega

theorem place_get (hp : Clean P) (j : ℕ) (hi : live P i) : ∃ x ∈ P, spot P j x = i := by
  obtain ⟨x,hx,hh⟩ := (hp.board j).get
    (show i.toNat < P.card by obtain ⟨_,_⟩ := hi; omega)
  refine ⟨x,hx,?_⟩
  change (prev P j x).card = i.toNat at hh
  rw [spot,hh,Int.toNat_of_nonneg hi.1]

theorem point_spec (hp : Clean P) (hi : live P i) :
    point P i ∈ P ∧ spot P (first P) (point P i) = i := by
  have he := place_get hp (first P) hi
  rw [point,dite_eq_left he]
  exact he.choose_spec

theorem point_place (hp : Clean P) (hx : x ∈ P) : point P (spot P (first P) x) = x := by
  obtain ⟨hy,he⟩ := point_spec hp (place_live hp (first P) hx)
  exact hp.place_inj _ hy hx he

theorem point_injective (hp : Clean P) (hi : live P i) (hk : live P k)
    (he : point P i = point P k) : i = k := by
  have hh := (point_spec hp hi).2
  rw [he,(point_spec hp hk).2] at hh
  exact hh.symm

theorem points (hp : Clean P) : (sites P).image (point P) = P := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (point_spec hp (mem_sites.mp hi)).1
  intro hx
  exact mem_image.mpr ⟨_,mem_sites.mpr (place_live hp (first P) hx),point_place hp hx⟩

theorem rank_eq (hi : live P i) (j : ℤ) :
    rank P j i = spot P (column P j) (point P i) := by rw [rank,ite_eq_left hi]

theorem rank_ext (hi : ¬live P i) (j : ℤ) : rank P j i = i := by rw [rank,ite_eq_right hi]

theorem rank_place (hp : Clean P) (hx : x ∈ P) (j : ℤ) :
    rank P j (spot P (first P) x) = spot P (column P j) x := by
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
  · obtain ⟨x,hx,he⟩ := place_get hp (column P j) hi
    exact ⟨_,(rank_place hp hx j).trans he⟩
  exact ⟨i,rank_ext hi j⟩

theorem initial (hp : Clean P) (i : ℤ) : rank P 0 i = i := by
  by_cases hi : live P i
  · rw [rank_eq hi,show column P 0 = first P by simp [column]]
    exact (point_spec hp hi).2
  exact rank_ext hi _

theorem rank_order (hp : Clean P) (hi : live P i) (hk : live P k) (j : ℤ) :
    rank P j i < rank P j k ↔ beforeAt P (column P j) (point P i) (point P k) := by
  rw [rank_eq hi,rank_eq hk]
  exact Int.ofNat_lt.trans (hp.iff (point_spec hp hi).1 (point_spec hp hk).1)

end Directions.BandGap.Lift.Rank.Projection
