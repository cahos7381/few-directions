/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryIndex

/-!
# Affine classes for one radius index
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Wheel

open LinearBound Chord
open scoped ComplexConjugate

namespace Census

abbrev Class := Set (Finset ℂ)

def family (w : ℂ) (B n h : ℕ) (i : Index) : Finset Class :=
  let p := pole w B n i
  if n%2=0 then
    if B=4 then (axisFive p 1).image (deletion h p) else (points h p).image (deletion h p)
  else {affineClass (points h p)}

def placeCount (B n h : ℕ) : ℕ :=
  if n%2=0 then if B=4 then 3 else h/4+3 else 1

variable {P : Finset ℂ} {w p : ℂ} {B n h : ℕ} {i : Index} {X : Class}

def Placed (P : Finset ℂ) (B n h : ℕ) (p : ℂ) : Prop :=
  Near P h p ∧ P.card=n ∧ (B=4 → 4+n%2 ≤ B → ∃ x∈axisFive p 1, x∉P)

namespace Plan
variable (a : Plan w B n h)
include a

theorem full_card (i : Index) : (points h (pole w B n i)).card = h+3 := (a.valid i).size

theorem one : (1:ℂ) ∈ roots h := (mem_roots a.pos).mpr (one_pow _)

theorem place_iff :
    X ∈ family w B n h i ↔
      ∃ P, Placed P B n h (pole w B n i) ∧ X = affineClass P := by
  let p := pole w B n i
  let W := points h p
  have v : Valid h p := a.valid i
  have hc : W.card=h+3 := v.size
  have hn := a.size
  have hs : axisFive p 1 ⊆ W := v.axisFive_sub a.one
  have ht (x) (hx : x∈W) (he : n%2=0) : (W.erase x).card=n := by
    rw [card_erase_of_mem hx,hc];omega
  have herase {P : Finset ℂ} (hP : P⊆W) (hp : P.card=n) (he : n%2=0) :
      ∃ x∈W, P=W.erase x := by
    have := card_sdiff_add_card_eq_card hP
    obtain ⟨x,hx⟩ := card_eq_one.mp (show (W\P).card=1 by omega)
    have hy : x ∈ W \ P := by rw [hx];simp
    refine ⟨x,(mem_sdiff.mp hy).1,?_⟩
    rw [←sdiff_singleton_eq_erase,←hx,Finset.sdiff_sdiff_eq_self hP]
  change X ∈ (if n%2=0 then (if B=4 then (axisFive p 1).image (deletion h p)
    else W.image (deletion h p)) else {affineClass W}) ↔ _
  split
  · rename_i he
    split
    · rename_i hB
      rw [mem_image]
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨W.erase x,⟨v.erase_near _,ht x (hs hx) he,
          fun _ _ => ⟨x,hx,notMem_erase _ _⟩⟩,rfl⟩
      rintro ⟨P,⟨g,hp,hx⟩,rfl⟩
      obtain ⟨x,hx,hno⟩ := hx hB (by omega)
      obtain ⟨y,hy,hP⟩ := herase g.sub hp he
      have ht : x=y := by
        by_contra h
        exact hno (hP.symm ▸ mem_erase.mpr ⟨h,hs hx⟩)
      exact ⟨x,hx,by rw [ht,hP];rfl⟩
    rename_i hB
    rw [mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨W.erase x,⟨v.erase_near _,ht x hx he,fun e => (hB e).elim⟩,rfl⟩
    rintro ⟨P,⟨g,hp,_⟩,rfl⟩
    obtain ⟨y,hy,hP⟩ := herase g.sub hp he
    exact ⟨y,hy,by rw [hP];rfl⟩
  rename_i he
  rw [mem_singleton]
  constructor
  · rintro rfl
    exact ⟨W,⟨⟨v,Subset.refl _,by omega⟩,by omega,by omega⟩,rfl⟩
  rintro ⟨P,⟨g,hp,_⟩,rfl⟩
  have : P=W := eq_of_subset_of_card_le g.sub (by rw [hp,v.size];omega)
  rw [this]

theorem family_count (hi : i ∈ indices B n h) :
    (family w B n h i).card = placeCount B n h := by
  let p := pole w B n i
  have v : Valid h p := a.valid i
  unfold family placeCount
  dsimp only
  split_ifs
  · exact v.axial_deletions a.big a.one
  · rename_i he hB
    have hn : ((points h p).erase 0).card = n := by
      rw [card_erase_of_mem (mem.mpr (Or.inl rfl)),v.size]
      have := a.size
      omega
    exact (a.marked hi hn (fun e => (hB e).elim)).deletion_classes v
  exact card_singleton _

theorem family_placed (hi : i ∈ indices B n h) (hX : X ∈ family w B n h i) :
    ∃ P, Near P h (pole w B n i) ∧ P.card=n ∧
      Marked P B h (pole w B n i) ∧ X = affineClass P := by
  obtain ⟨P,⟨g,hp,he⟩,rfl⟩ := a.place_iff.mp hX
  exact ⟨P,g,hp,a.marked hi hp he,rfl⟩

theorem complete (v : Near P h p) (hm : Marked P B h p) (hn : P.card=n) :
    ∃ i∈indices B n h, affineClass P ∈ family w B n h i := by
  obtain ⟨i,hi,he⟩ := a.representative hm hn
  have g := a.valid i
  obtain ⟨F,hF,_⟩ := v.exists_motion g he (x:=0) (y:=0) (by rw [zero_div,zero_div])
  have hc : (P.image F).card=n := (card_image_of_injective _ F.injective).trans hn
  have ht : Near (P.image F) h (pole w B n i) := by
    refine ⟨g,?_,by rw [hc];have := a.size;omega⟩
    rw [← hF.full v.toValid g]
    exact image_mono _ v.sub
  refine ⟨i,hi,a.place_iff.mpr ⟨P.image F,⟨ht,hc,?_⟩,affineClass_eq_iff.mpr ⟨F,rfl⟩⟩⟩
  intro hb hl
  have hu : (1:ℂ)^2 = code (pole w B n i) := by rw [one_pow,a.code_pole,ite_eq_left hl]
  apply (ht.axis_four a.one hu).mp
  have hh := ((v.of_marked hm).2 a.cap).image_affine F
  rwa [hb] at hh

theorem families_disjoint :
    (↑(indices B n h) : Set Index).PairwiseDisjoint (family w B n h) := by
  intro i hi j hj hij
  apply disjoint_left.mpr
  intro X hx hy
  obtain ⟨P,v,_,_,rfl⟩ := a.family_placed hi hx
  obtain ⟨Q,g,_,_,he⟩ := a.family_placed hj hy
  exact hij (a.distinct (((v.class_iff g a.big).mp he).1))

end Plan
end Census


end Wheel

end Directions.BandGap.Lift

