/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Heights.FreeHeightExtremal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

open Label

namespace Heights

/-! Equality is equivalent to uniqueness of each cross-row chord.
Account separately for the horizontal direction. -/

theorem pair_exact {T : Finset Point} :
    2*((directions T).erase none).card=(cross T).card ↔ DistinctCross T := by
  refine ⟨fun h => ?_,(nonhorizontal T).2⟩
  have he : 2*((directions T).erase none).card=∑ _s∈(directions T).erase none, (2:ℕ) := by
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
  rw [he,cross_count] at h
  have hc : ∀ s∈(directions T).erase none,
      2=((cross T).filter fun a => chord a=s).card :=
    (sum_eq_sum_iff_of_le (fun _ hs => (fiber hs).1)).mp h
  intro x hx y hy z hz w hw hxy hzw hs
  let Y := (cross T).filter fun a => chord a=chord (x,y)
  have hu : (x,y)∈cross T := mem_cross.mpr ⟨hx,hy,hxy⟩
  have hv : (z,w)∈Y := mem_filter.mpr ⟨mem_cross.mpr ⟨hz,hw,hzw⟩,hs.symm⟩
  have hn : (x,y)≠(y,x) := fun h => hxy (congrArg Prod.snd (Prod.mk.inj h).1)
  have hd : 2=Y.card := hc _ (by rw [←cross_direction];exact mem_image_of_mem _ hu)
  have he' : {(x,y),(y,x)}=Y := by
    refine eq_of_subset_of_card_le ?_ (by rw [←hd,card_pair hn])
    refine insert_subset (mem_filter.mpr ⟨hu,rfl⟩) (singleton_subset_iff.mpr ?_)
    exact mem_filter.mpr ⟨mem_cross.mpr ⟨hy,hx,hxy.symm⟩,slope_symm y x⟩
  rw [←he',mem_insert,mem_singleton] at hv
  rcases hv with he|he
  · exact Or.inl (Prod.mk.inj he.symm)
  exact Or.inr (Prod.mk.inj he.symm).symm

def horizontal (T : Finset Point) := if (T.image Prod.snd).card<T.card then 1 else 0

theorem corrected (T : Finset Point) :
    ((directions T).erase none).card+horizontal T=(directions T).card := by
  unfold horizontal
  by_cases h : none∈directions T
  · rw [ite_eq_left ((horizontal_iff T).mp h)]
    exact card_erase_add_one h
  rw [ite_eq_right (mt (horizontal_iff T).mpr h),erase_eq_of_notMem h,Nat.add_zero]

theorem total_upper (T : Finset Point) :
    2*(directions T).card+(∑ y∈T.image Prod.snd,(multiplicity T y)^2)
      ≤T.card^2+2*horizontal T := by
  rw [←corrected]
  have hu := upper T
  omega

theorem total_exact (T : Finset Point) :
    2*(directions T).card+(∑ y∈T.image Prod.snd,(multiplicity T y)^2)
      =T.card^2+2*horizontal T ↔ DistinctCross T := by
  rw [←pair_exact,←corrected]
  have hu := pair_count T
  omega

end Heights

end Directions.Critical.ComplexGap.Levels.Free
