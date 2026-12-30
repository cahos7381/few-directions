module

public import Lift30.Background.Structure.BloomFamily

/-!
# Families with many directions and the even critical example
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Moduli

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Cardinal
variable {P Q S V R A B : Finset ℂ} {F L : PlaneMap}
  {x y z p q g α β : ℂ} {i j k l h n m N r : ℕ}

theorem pure_arc (hn : 5≤n) : Family n (2*n-3) := by
  refine ⟨∅,fun g hg _ => ⟨arc g n,single_unit hg.1,mem_arc.mpr ⟨0,by omega,pow_zero _⟩,
    mem_arc.mpr ⟨1,by omega,pow_one _⟩,(hg.plain n).card (unit_ne hg.1) le_rfl,?_⟩⟩
  rw [card_lines,←prod_card,single_labels hg.1 (hg.plain _) (by omega),innerRun,
    tile_size (hg.plain (2*n)) (unit_ne hg.1) (by simpa using unit_ne hg.1) (by omega)]

theorem paired (hn : 5≤n) (he : Even n) : Family n (2*n-4) := by
  obtain ⟨k,rfl⟩ := he
  refine ⟨∅,fun g hg _ => ⟨twinSet g (-1) k k,Shapes.paired_unit hg.1,
    mem_twinSet.mpr (.inl ⟨0,by omega,pow_zero _⟩),
    mem_twinSet.mpr (.inl ⟨1,by omega,pow_one _⟩),
    Shapes.paired_size hg.1 (hg.sep (by decide) _) (by omega) (by omega),?_⟩⟩
  rw [card_lines,←prod_card,Shapes.paired_count hg.1 (hg.sep (by decide) _)
    (by omega) le_rfl (by omega)]
  omega

theorem add_one (hu : UnitSet A) (h₁ : 1∈A) :
    Family (A.card+1) ((lines A).card+A.card) := by
  refine ⟨A ∪ products A / A,?_⟩
  intro g hg h
  obtain ⟨ha,hb⟩ := not_or.mp (mt mem_union.mpr h)
  have hf : Fresh A g := by
    refine ⟨ha,?_⟩
    intro a ha' ht
    rw [fan,code_chord (hu _ ha') hg.1 (fun h => ha (h ▸ ha'))] at ht
    have hm : a*g ∈ products A :=
      mem_image.mpr ⟨_,ht,neg_neg _⟩
    exact hb (mem_div.mpr ⟨_,hm,_,ha',mul_div_cancel_left₀ _ (unit_ne (hu _ ha'))⟩)
  refine ⟨insert g A,?_,mem_insert_of_mem h₁,mem_insert_self ..,card_insert_of_notMem ha,hf.count⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact hg.1
  exact hu _ hx

theorem high (hn : 5≤n) (hl : 2*n≤m+3) (hh : m≤n.choose 2) : Family n m := by
  rcases hl.eq_or_lt with he|he
  · rw [show m=2*n-3 by omega]
    exact pure_arc hn
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [Nat.choose_succ_succ,Nat.choose_one_right] at hh
  change m≤a+a.choose 2 at hh
  obtain ⟨S,hS,hu,hm⟩ := circle_range (a:=a) (k:=m-a) (by omega) (by omega) (by omega)
  obtain ⟨F,-,hf,h₁⟩ := normalize_circle hu (card_pos.mp (by omega))
  have hv : UnitSet (S.image F) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [hf,hu _ hy]
  have hh' := add_one hv h₁
  rwa [card_image_of_injective _ F.injective,card_lines,card_codes_affine,←card_lines,
    hS,hm,Nat.sub_add_cancel (by omega)] at hh'

end Turn.Moduli

end Directions
