module

public import Directions.NearMinimum.ShortRowsParity

/-!
# Equal row palettes force a fixed-point-free central symmetry of the point set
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

theorem separating (hi : i ∈ I) (hj : j ∈ I) (hne : i≠j) (hs : sides (T i)=sides (T j)) :
    (T i).a ≠ (T j).a ∧ (T i).b ≠ (T j).b ∧ (T i).c ≠ (T j).c := by
  have ha := c₀.proper _ hi
  have hb := c₀.proper _ hj
  have hh : (T i).a ≠ (T j).a := fun h =>
    hne (c₀.unique hi hj (side_root c₀.gen ha hb hs h))
  simp only [sides,Prod.mk.injEq] at hs
  refine ⟨hh,?_,?_⟩
  · intro h
    apply hh
    apply same_point c₀.gen ha.2.1 ha.1 hb.1 ha.2.2.2.1
    · rw [h];exact hb.2.2.2.1
    exact hs.1.trans (by rw [h])
  intro h
  apply hh
  apply same_point c₀.gen ha.2.2.1 ha.1 hb.1 ha.2.2.2.2.1
  · rw [h];exact hb.2.2.2.2.1
  rw [ray_swap _ _ ha.2.2.2.2.1.symm,h,ray_swap _ _ hb.2.2.2.2.1.symm]
  exact h ▸ hs.2.2

theorem except_last (hi : i ∈ I) (hj : j ∈ I) (hne : i≠j) (hs : sides (T i)=sides (T j))
    (he : base P (T i)=base P (T j)) (hx : x ∈ P) (hn : x≠(T i).c) :
    (T i).a+(T j).a-x ∈ P ∧ (T i).a+(T j).a-x≠x := by
  have hb := c₀.proper _ hj
  have ht := c₀.separating hi hj hne hs
  by_cases h : x=(T i).a
  · rw [h,add_sub_cancel_left]
    exact ⟨hb.1,ht.1.symm⟩
  by_cases h' : x=(T i).b
  · have hh : (T i).a+(T j).a-(T i).b=(T j).b := by
      have hr := c₀.reverse hi hj hne hs
      rw [neg_one_smul] at hr
      linear_combination (norm:=abel) -hr
    rw [h',hh]
    exact ⟨hb.2.1,ht.2.1.symm⟩
  have h₀ : x ∉ (T i).pts := by simp [Tri.pts,hn,h,h']
  have hu : ink (T i) x ∈ base P (T j) := he ▸ mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,h₀⟩)
  obtain ⟨y,hy,hh⟩ := mem_image.mp hu
  obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
  rw [←c₀.reflected hi hj hne hs hx h₀ hy' hh.symm]
  exact ⟨hy,fun h => hne (c₀.fixed_observer hi hj hx h₀ (h ▸ hy') (by rw [h] at hh;exact hh.symm))⟩

theorem point_parity (hi : i ∈ I) (hj : j ∈ I) (hne : i≠j) (hs : sides (T i)=sides (T j))
    (he : base P (T i)=base P (T j)) : Even P.card := by
  let f := fun x => (T i).a+(T j).a-x
  have hu (x) (hx : x ∈ P) : f x ∈ P ∧ f x ≠ x := by
    by_cases h : x=(T i).c
    · unfold f
      rw [add_comm]
      exact c₀.except_last hj hi hne.symm hs.symm he.symm hx
        (h ▸ (c₀.separating hi hj hne hs).2.2)
    exact c₀.except_last hi hj hne hs he hx h
  exact even_paired P f (fun _ h => (hu _ h).1) (fun _ _ => by unfold f;abel)
    (fun _ h => (hu _ h).2)

end Narrow

end CompleteViews

end Directions
