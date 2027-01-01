/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderRowCount

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

namespace Census

/-! A finite list of family codes at each admissible odd cardinality.
Sizes five and seven use the same endpoint assignments as FamilyKey. -/

variable {full : Bool} {N r s m n : ℕ} {t : FamilyCode}

def axesSet (N : ℕ) : Finset FamilyCode :=
  (Icc 1 (min (N-2) (N/2))).image fun a => .axes a (N-a)

def rowStart (N : ℕ) := if 4≤N then 2 else 3

def rowCodes (full : Bool) (N : ℕ) : Finset FamilyCode :=
  (Ico (rowStart N) (N+1)).biUnion fun r => rowSet full r (N-r)

def inventory (full : Bool) (N : ℕ) : Finset FamilyCode :=
  insert (.polygon N) (axesSet N ∪ rowCodes full N)

theorem mem_axes : t ∈ axesSet N ↔
    ∃ m n : ℕ, 1≤m ∧ 2≤n ∧ m≤n ∧ m+n=N ∧ t=.axes m n := by
  constructor
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    rw [mem_Icc] at hm
    exact ⟨m,N-m,by omega,by omega,by omega,by omega,rfl⟩
  rintro ⟨m,n,hm,hn,hs,rfl,rfl⟩
  exact mem_image.mpr ⟨m,mem_Icc.mpr (by omega),by rw [Nat.add_sub_cancel_left]⟩

theorem mem_row_index : r ∈ Ico (rowStart N) (N+1) ↔
    2≤r ∧ r≤N ∧ (3≤r ∨ 2≤N-r) := by
  rw [mem_Ico,rowStart]
  split <;> omega

theorem mem_row_codes : t ∈ rowCodes full N ↔
    ∃ r m n : ℕ, 2≤r ∧ (3≤r ∨ 2≤m+n) ∧ m+n+r=N ∧ t=rowCode full r m n := by
  constructor
  · intro h
    obtain ⟨r,hr,ht⟩ := mem_biUnion.mp h
    obtain ⟨hr,hs,hb⟩ := mem_row_index.mp hr
    obtain ⟨m,n,hk,he⟩ := (mem_rows hr).mp ht
    exact ⟨r,m,n,hr,by omega,by omega,he⟩
  rintro ⟨r,m,n,hr,hb,rfl,rfl⟩
  refine mem_biUnion.mpr ⟨r,mem_row_index.mpr (by omega),?_⟩
  rw [Nat.add_sub_cancel]
  exact code_mem full hr m n

theorem mem_inventory (hN : 2≤N) : t ∈ inventory full N ↔
    ∃ k : FamilyKey, k.model.card=2*N+1 ∧ k.signature full=t := by
  rw [inventory,mem_insert,mem_union,mem_axes,mem_row_codes]
  constructor
  · rintro (rfl|⟨m,n,hm,hn,hs,he,rfl⟩|⟨r,m,n,hr,hb,he,rfl⟩)
    · exact ⟨.polygon N hN,FamilyKey.polygon_card hN,rfl⟩
    · by_cases hh : m=1
      · subst m
        have hq : (1:ℝ)<2 := by norm_num
        have ha := FamilyKey.based_powers hq (show 0<n by omega)
        have hc := powers_card hq n
        let k := FamilyKey.pencil (powers 2 n) ha.one ha.min (by omega)
        refine ⟨k,?_,?_⟩
        · rw [←FamilyKey.signature_size full,show k.signature full =
            .axes 1 (powers 2 n).card from rfl,hc,FamilyCode.size,he]
        change FamilyCode.axes 1 (powers 2 n).card = _
        rw [hc]
      let k := FamilyKey.cross 2 m n (by norm_num) (by omega) hs
      exact ⟨k,by rw [←FamilyKey.signature_size full];change 2*(m+n)+1=_;rw [he],rfl⟩
    exact ⟨.rows r m n hr hb,by rw [FamilyKey.model,rows_card,he],rfl⟩
  rintro ⟨k,hc,rfl⟩
  rw [←FamilyKey.signature_size full] at hc
  cases k with
  | polygon s hs =>
    rw [FamilyKey.signature,FamilyCode.size] at hc
    exact Or.inl (by rw [FamilyKey.signature,show s=N by omega])
  | pencil A _ _ ha =>
    rw [FamilyKey.signature,FamilyCode.size] at hc
    exact Or.inr (Or.inl ⟨1,A.card,le_rfl,ha,by omega,by omega,rfl⟩)
  | cross q m n hq hm hn =>
    rw [FamilyKey.signature,FamilyCode.size] at hc
    exact Or.inr (Or.inl ⟨m,n,by omega,by omega,hn,by omega,rfl⟩)
  | rows r m n hr hb =>
    rw [FamilyKey.signature,rowCode_size] at hc
    exact Or.inr (Or.inr ⟨r,m,n,hr,hb,by omega,rfl⟩)

theorem axes_count (N : ℕ) : (axesSet N).card = min (N-2) (N/2) := by
  have hi : Function.Injective (fun a => FamilyCode.axes a (N-a)) :=
    fun _ _ h => (FamilyCode.axes.inj h).1
  rw [axesSet,card_image_of_injective _ hi,Nat.card_Icc,Nat.add_sub_cancel]

theorem rows_count (full : Bool) (N : ℕ) :
    (rowCodes full N).card = ∑ r ∈ Ico (rowStart N) (N+1), (cap full r (N-r)+1) := by
  rw [rowCodes,card_biUnion]
  · exact sum_congr rfl (fun r _ => card_rows full r (N-r))
  intro a ha b hb hab
  apply disjoint_left.mpr
  intro t ht hu
  obtain ⟨m,n,_,rfl⟩ := (mem_rows (mem_row_index.mp ha).1).mp ht
  obtain ⟨i,j,_,he⟩ := (mem_rows (mem_row_index.mp hb).1).mp hu
  exact hab (FamilyCode.rows.inj he).1

theorem inventory_card (full : Bool) (N : ℕ) :
    (inventory full N).card = min (N-2) (N/2) +
      (∑ r ∈ Ico (rowStart N) (N+1), (cap full r (N-r)+1)) + 1 := by
  have hs : Disjoint (axesSet N) (rowCodes full N) := by
    apply disjoint_left.mpr
    intro t ha hb
    obtain ⟨m,n,_,_,_,_,rfl⟩ := mem_axes.mp ha
    obtain ⟨_,_,_,_,_,_,he⟩ := mem_row_codes.mp hb
    contradiction
  have hn : FamilyCode.polygon N ∉ axesSet N ∪ rowCodes full N := by
    intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨_,_,_,_,_,_,he⟩ := mem_axes.mp h
      contradiction
    obtain ⟨_,_,_,_,_,_,he⟩ := mem_row_codes.mp h
    contradiction
  rw [inventory,card_insert_of_notMem hn,card_union_of_disjoint hs,axes_count,rows_count]

end Census

end OrderTypes

end Directions.Critical
