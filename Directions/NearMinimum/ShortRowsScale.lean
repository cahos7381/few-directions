module

public import Directions.NearMinimum.ShortRowsPair

/-!
# A side-parallel partner must have reversed scale
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Narrow
variable (c₀ : Narrow P I T s)
include c₀

theorem enlarged (hi : i ∈ I) (j : ℕ) :
    insert (T i).a (coincide P (T i) (T j)) ⊆ P ∧
    (insert (T i).a (coincide P (T i) (T j))).card=(coincide P (T i) (T j)).card+1 :=
  ⟨insert_subset (c₀.proper _ hi).1 (fun _ h => (reaches h).1),
    card_insert_of_notMem (fun h => (reaches h).2.1 (by simp [Tri.pts]))⟩

theorem both_ways (hi : i ∈ I) (hj : j ∈ I) :
    ∃ y ∈ insert (T i).a (coincide P (T i) (T j)),
      y ∈ insert (T j).a (coincide P (T j) (T i)) := by
  obtain ⟨ha,hA⟩ := c₀.enlarged hi j
  obtain ⟨hb,hB⟩ := c₀.enlarged hj i
  have h₁ := c₀.many hi hj
  have h₂ := c₀.many hj hi
  have h₄ := card_le_card (union_subset ha hb)
  have h₃ := card_inter_add_card_union (insert (T i).a (coincide P (T i) (T j)))
    (insert (T j).a (coincide P (T j) (T i)))
  have h₅ := c₀.large
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<(insert (T i).a (coincide P (T i) (T j)) ∩
    insert (T j).a (coincide P (T j) (T i))).card by omega)
  exact ⟨y,mem_inter.mp hy⟩

theorem reverse (hi : i ∈ I) (hj : j ∈ I) (hne : i≠j)
    (hs : sides (T i)=sides (T j)) :
    (T j).b-(T j).a=(-1:ℝ) • ((T i).b-(T i).a) := by
  have ha := c₀.proper i hi
  have hb := c₀.proper j hj
  obtain ⟨t,ht,ht'⟩ := factor (sub_ne_zero.mpr hb.2.2.2.1.symm)
    (sub_ne_zero.mpr ha.2.2.2.1.symm) (congrArg Prod.fst hs.symm)
  obtain ⟨y,hy,hy'⟩ := c₀.both_ways hi hj
  have hh : (T i).a ≠ (T j).a := fun h =>
    hne (c₀.unique hi hj (side_root c₀.gen ha hb hs h))
  have hy₀ := (c₀.enlarged hi j).1 hy
  have hz : ∃ z ∈ P, z≠y ∧ z-(T j).a=t • (y-(T i).a) := by
    rcases mem_insert.mp hy with h|h
    · exact ⟨_,hb.1,by rw [h];exact hh.symm,by rw [h,sub_self,sub_self,smul_zero]⟩
    obtain ⟨_,hy₁,z,hz,hz',he⟩ := reaches h
    refine ⟨z,hz,?_,rescale c₀.gen ha hy₀ hy₁ hz' ht' ((ink_eq hy₁ hz').mpr he)⟩
    rintro rfl
    exact hne (c₀.fixed_observer hi hj hy₀ hy₁ hz' he)
  have hx : ∃ x ∈ P, x≠y ∧ y-(T j).a=t • (x-(T i).a) := by
    rcases mem_insert.mp hy' with h|h
    · exact ⟨_,ha.1,by rw [h];exact hh,by rw [h,sub_self,sub_self,smul_zero]⟩
    obtain ⟨_,hy₂,x,hx,hx',hf⟩ := reaches h
    refine ⟨x,hx,?_,rescale c₀.gen ha hx hx' hy₂ ht' ((ink_eq hx' hy₂).mpr hf.symm)⟩
    rintro rfl
    exact hne (c₀.fixed_observer hi hj hy₀ hx' hy₂ hf.symm)
  obtain ⟨x,hx,hx₀,h₂⟩ := hx
  obtain ⟨z,hz,hz₀,h₁⟩ := hz
  have ht₀ : z-y=t • (y-x) := by
    rw [smul_sub] at h₁ h₂ ⊢
    linear_combination (norm:=abel) h₁-h₂
  have he' : z=x :=
    c₀.gen.fan_injective hy₀ (erase_subset y P) (notMem_erase _ _)
      (mem_erase.mpr ⟨hz₀,hz⟩) (mem_erase.mpr ⟨hx₀,hx⟩)
      (by rw [fan,fan,ht₀,code_smul _ ht,code_sub_swap])
  have hv : t=(-1:ℝ) := (smul_left_inj (sub_ne_zero.mpr hx₀.symm)).mp
    (by rw [←ht₀,he',neg_one_smul,neg_sub])
  rwa [←hv]

end Narrow

end CompleteViews

end Directions
