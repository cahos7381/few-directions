module

public import Lift30.Background.Groups.BoundedCoverCube

/-!
# A bound on the contraction of the cubing map
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q : G} {l i j : ℕ}
variable {H X Y U V : Finset G}
def cubes (A : Finset G) := A.image (fun x => x^3)
def cubics (A : Finset G) := (A/A).filter fun z => z^3=1
def countAt (A : Finset G) (t : G) := (A.filter fun x => x^3=t).card

theorem cube_sum (A : Finset G) : (∑ t∈cubes A, countAt A t)=A.card :=
  (card_eq_sum_card_fiberwise (f:=fun x => x^3) (fun _ hx => mem_image_of_mem _ hx)).symm

theorem cube_at (hx : x∈A) : countAt A (x^3)=((cubics A).filter fun z => x∈translate z A).card := by
  refine card_bij' (fun y _ => x/y) (fun d _ => d⁻¹*x) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨div_mem_div hx hy,by rw [div_pow,he,div_self']⟩,
      mem_translate_iff.mpr ⟨_,hy,div_mul_cancel ..⟩⟩
  · intro z hz
    obtain ⟨h,h'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_translate_inv.mp h',by
      rw [mul_pow,inv_pow,(mem_filter.mp h).2,inv_one,one_mul]⟩
  · intro y _
    rw [inv_div,div_mul_cancel]
  intro z _
  rw [div_eq_iff_eq_mul]
  simp only [mul_inv_cancel_left]

theorem cube_energy (A : Finset G) :
    (∑ t∈cubes A, countAt A t^2)=∑ z∈cubics A, r A z := by
  calc
    _ = ∑ x∈A, countAt A (x^3) := by
      rw [←sum_fiberwise_of_maps_to (s:=A) (t:=cubes A) (g:=fun x => x^3)
        (fun _ hx => mem_image_of_mem _ hx)]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_const_nat (m:=countAt A z) (fun _ hx => by rw [(mem_filter.mp hx).2]),sq]
      rfl
    _ = _ := by
      let D := fun x : G => (cubics A).filter fun z => x∈translate z A
      have h := count_both A (cubics A) D (fun _ _ => filter_subset ..)
      refine (sum_congr rfl (fun _ hx => cube_at hx)).trans (h.trans ?_)
      refine sum_congr rfl fun z hz => ?_
      simp only [D,mem_filter,hz,true_and,r,filter_mem_eq_inter]

theorem Centered.contraction (bnd : Centered A k) :
    2*A.card≤2*(cubes A).card+3*((cubics A).card-1) := by
  have h (t : G) : 3*countAt A t≤(countAt A t)^2+2 := by
    rcases le_or_gt (countAt A t) 1 with h|h
    · interval_cases countAt A t <;> decide
    nlinarith
  have h₁ := sum_le_sum (s:=cubes A) (fun x _ => h x)
  rw [←mul_sum,cube_sum,sum_add_distrib,cube_energy,sum_const,smul_eq_mul] at h₁
  have ho : (1:G)∈cubics A :=
    mem_filter.mpr ⟨by simpa using div_mem_div bnd.one bnd.one,one_pow _⟩
  have h₂ := sum_le_card_nsmul ((cubics A).erase 1) (fun z => r A z) 3
    (fun _ hx => bnd.max_three (mem_erase.mp hx).1)
  rw [card_erase_of_mem ho,smul_eq_mul] at h₂
  rw [←sum_erase_add _ _ ho,show r A 1=A.card by simp [r,translate_one]] at h₁
  omega

end Pressure.Cover

end Directions
