module

public import Directions.Reduction.MiddleBalance

/-!
# The ray condition is invariant under affine changes of coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Median

open scoped Classical
open Wiring Ungar
variable {P Q A B V : Finset ℂ} {x y z p q a b c : ℂ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

theorem affine_rays (F : PlaneMap) (P : Finset ℂ) (a x : ℂ) (R : ℝ → Prop) :
    ((P.image F).filter fun y => ∃ r : ℝ, R r ∧ y - F a = r • (F x - F a)) =
    (P.filter fun y => ∃ r : ℝ, R r ∧ y-a = r • (x-a)).image F := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz,r,hr,hh⟩ := mem_filter.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    rw [affine_sub,affine_sub,←F.linear.map_smul] at hh
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,r,hr,F.linear.injective hh⟩,rfl⟩
  intro hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  obtain ⟨hy,r,hr,hh⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_image_of_mem F hy,r,hr,by rw [affine_sub,affine_sub,hh,F.linear.map_smul]⟩

theorem affine_balance (F : PlaneMap) (ha : a∈P) :
    Balanced (P.image F) (F a) ↔ Balanced P a := by
  have hx (x : ℂ) :
      (forward (P.image F) (F a) (F x)).card = (backward (P.image F) (F a) (F x)).card ↔
        (forward P a x).card = (backward P a x).card := by
    unfold forward backward
    rw [affine_rays F P a x (fun r => 0<r),affine_rays F P a x (fun r => r<0),
      card_image_of_injective _ F.injective,card_image_of_injective _ F.injective]
  constructor
  · intro hs
    exact ⟨ha,fun x hu hn => (hx x).mp (hs.2 _ (mem_image_of_mem F hu) (F.injective.ne hn))⟩
  intro hs
  refine ⟨mem_image_of_mem F ha,fun y hy hn => ?_⟩
  obtain ⟨x,hu,rfl⟩ := mem_image.mp hy
  exact (hx x).mpr (hs.2 _ hu (ne_of_apply_ne F hn))

theorem Balanced.opp (ha : Balanced P a) (hx : x∈P) (hne : x≠a) :
    ∃ y∈P, ∃ r : ℝ, r<0 ∧ y-a=r • (x-a) := by
  have hs : x∈forward P a x := mem_filter.mpr ⟨hx,1,one_pos,by simp⟩
  have hh := card_pos.mpr (show (forward P a x).Nonempty from ⟨x,hs⟩)
  rw [ha.2 x hx hne] at hh
  obtain ⟨y,hy⟩ := card_pos.mp hh
  exact ⟨y,mem_filter.mp hy⟩

end Median

end Directions
