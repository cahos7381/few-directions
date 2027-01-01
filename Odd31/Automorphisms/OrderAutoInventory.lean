/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Automorphisms.OrderAutoIndex
public import Odd31.OrderTotal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Symmetry

open Atlas Directions.Critical.System OrderTypes

/-! Counting signed group orders among types in the four families. -/

open OrderTypes.Census

def multiplicity : FamilyCode → ℕ
  | .polygon s => 2*s
  | .axes m n => if m=n then 4 else 2
  | .rows r k a _ => if r=3 ∧ k=1 ∧ a=1 then 4 else 2

def familyStats (t : FamilyCode) : ℕ × ℕ := (multiplicity t,multiplicity t)

variable {P Q : Finset ℂ} {N : ℕ} {full : Bool} {t : FamilyCode}

theorem mult_row (full : Bool) (r m n : ℕ) :
    multiplicity (rowCode full r m n) = if r=3 ∧ m=1 ∧ n=0 then 4 else 2 := by
  cases full <;> simp only [rowCode,multiplicity,ite_true,Bool.false_eq_true,ite_false]
    <;> split_ifs <;> omega

theorem mult_correct (k : FamilyKey) (full : Bool) :
    multiplicity (k.signature full) = k.rotations := by
  cases k with
  | pencil A _ _ ha =>
    exact ite_eq_right (show 1 ≠ A.card by omega)
  | cross => rfl
  | rows r m n _ _ => exact mult_row full r m n
  | polygon => rfl

theorem stats_same (h : SameOrder P Q) : stats P = stats Q :=
  Prod.ext (count_same h _) (count_same h _)

theorem stats_family {k : FamilyKey} (hk : k.Realizes P) (full : Bool) :
    stats P = familyStats (k.signature full) := by
  rw [stats_same hk.chord.parallel.order,k.model_profile.stats_eq,familyStats,mult_correct]

def nonPolygon (full : Bool) (N : ℕ) : Finset FamilyCode := axesSet N ∪ rowCodes full N

def squareCount (N : ℕ) :=
  (if 4≤N ∧ N%2=0 then 1 else 0) + (if N=4 then 1 else 0)

theorem no_polygon (full : Bool) (N : ℕ) : FamilyCode.polygon N ∉ nonPolygon full N := by
  rw [nonPolygon,mem_union,mem_axes,mem_row_codes]
  simp [rowCode]

theorem nonPolygon_size (full : Bool) (hn : 2≤N) :
    (nonPolygon full N).card = familyCount full N - 1 := by
  have he := count_forms full hn
  change (insert (.polygon N) (nonPolygon full N)).card=_ at he
  rw [card_insert_of_notMem (no_polygon _ _)] at he
  omega

theorem alternatives (ht : t ∈ nonPolygon full N) :
    multiplicity t=4 ∨ multiplicity t=2 := by
  rw [nonPolygon,mem_union,mem_axes,mem_row_codes] at ht
  rcases ht with ⟨_,_,_,_,_,_,rfl⟩|⟨_,_,_,_,_,_,rfl⟩
  · rw [multiplicity];split <;> simp
  rw [mult_row];split <;> simp

theorem big_axes (N : ℕ) :
    (axesSet N).filter (fun t => multiplicity t=4) =
      if 4≤N ∧ N%2=0 then {.axes (N/2) (N/2)} else ∅ := by
  ext t
  rw [mem_filter,mem_axes]
  constructor
  · rintro ⟨⟨m,n,hm,hn,_,he,rfl⟩,ht⟩
    rw [multiplicity] at ht
    split at ht
    · rw [ite_eq_left (by omega),mem_singleton,FamilyCode.axes.injEq]
      omega
    contradiction
  split
  · intro ht
    obtain rfl := mem_singleton.mp ht
    exact ⟨⟨N/2,N/2,by omega,by omega,le_rfl,by omega,rfl⟩,by simp [multiplicity]⟩
  simp

theorem grid_code (full : Bool) : rowCode full 3 1 0 = .rows 3 1 1 0 := by
  cases full <;> rfl

theorem big_rows (full : Bool) (N : ℕ) :
    (rowCodes full N).filter (fun t => multiplicity t=4) =
      if N=4 then {.rows 3 1 1 0} else ∅ := by
  ext t
  rw [mem_filter,mem_row_codes]
  constructor
  · rintro ⟨⟨r,m,n,_,_,he,rfl⟩,ht⟩
    rw [mult_row] at ht
    split at ht
    · next h =>
        obtain ⟨rfl,rfl,rfl⟩ := h
        rw [ite_eq_left (by omega),mem_singleton,grid_code]
    contradiction
  split
  · intro ht
    obtain rfl := mem_singleton.mp ht
    exact ⟨⟨3,1,0,by decide,by decide,by omega,(grid_code full).symm⟩,rfl⟩
  simp

theorem heavy_count (full : Bool) (N : ℕ) :
    ((nonPolygon full N).filter fun t => multiplicity t=4).card = squareCount N := by
  rw [nonPolygon,filter_union,big_axes,big_rows,squareCount]
  split_ifs <;> simp

def familyPart (full : Bool) (N : ℕ) (p : ℕ × ℕ) : ℕ :=
  (if p=(2*N,2*N) then 1 else 0) +
  (if p=(4,4) then squareCount N
   else if p=(2,2) then familyCount full N-1-squareCount N else 0)

theorem nonPolygon_count (full : Bool) (hn : 2≤N) (p : ℕ × ℕ) :
    ((nonPolygon full N).filter fun t => familyStats t=p).card =
      if p=(4,4) then squareCount N
      else if p=(2,2) then familyCount full N-1-squareCount N else 0 := by
  split
  · next he =>
      rw [←heavy_count]
      exact congrArg Finset.card (filter_congr fun t _ => by simp [he,familyStats])
  split
  · next he =>
      have ht := card_filter_add_card_filter_not (s:=nonPolygon full N)
        (fun t => multiplicity t=4)
      rw [heavy_count,nonPolygon_size full hn] at ht
      have heq : (nonPolygon full N).filter (fun t => familyStats t=p) =
          (nonPolygon full N).filter (fun t => ¬multiplicity t=4) := by
        apply filter_congr
        intro t ht
        rcases alternatives ht with hv|hv <;> simp [he,familyStats,hv]
      rw [heq]
      omega
  next ha hb =>
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro t ht
    rcases alternatives ht with hv|hv <;> simp [familyStats,hv,Ne.symm ha,Ne.symm hb]

theorem family_count (full : Bool) (hn : 2≤N) (p : ℕ × ℕ) :
    ((inventory full N).filter fun t => familyStats t=p).card = familyPart full N p := by
  have hn' : FamilyCode.polygon N ∉
      (nonPolygon full N).filter (fun t => familyStats t=p) := by
    exact fun h => no_polygon full N (mem_filter.mp h).1
  change ((insert (.polygon N) (nonPolygon full N)).filter fun t => familyStats t=p).card=_
  rw [filter_insert,familyPart,show familyStats (.polygon N)=(2*N,2*N) by rfl]
  split
  · next he =>
      rw [card_insert_of_notMem hn',nonPolygon_count full hn,ite_eq_left he.symm,add_comm]
  next he =>
    rw [nonPolygon_count full hn,ite_eq_right (Ne.symm he),zero_add]

end Symmetry

end Directions.Critical
