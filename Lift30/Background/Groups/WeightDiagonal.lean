module

public import Lift30.Background.Results.JamisonUniversal

/-!
# Aligning the diagonal product moment with involutory quotients
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure

open scoped Classical Pointwise
open Energy Incidence
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}

def diag (A : Finset G) (z : G) := (A.filter fun x => x*x=z).card

def torsion (A : Finset G) := (A/A).filter fun z => z*z=1

theorem diag_sum (A : Finset G) : ∑ z∈A*A, diag A z=A.card := by
  symm
  exact card_eq_sum_card_fiberwise (f:=fun x => x*x) (fun _ hx => mul_mem_mul hx hx)

theorem diag_change (A : Finset G) :
    ∑ z∈A*A, (diag A z)^2=∑ x∈A, diag A (x*x) := by
  rw [←sum_fiberwise_of_maps_to (s:=A) (t:=A*A) (g:=fun x => x*x) (fun _ hx => mul_mem_mul hx hx)]
  refine sum_congr rfl ?_
  intro z hz
  rw [sum_const_nat (m:=diag A z) (fun x hx => by rw [(mem_filter.mp hx).2])]
  rw [sq];rfl

theorem diag_at (hx : x∈A) :
    diag A (x*x)=((torsion A).filter fun z => z∈translate x⁻¹ A).card := by
  unfold diag
  refine card_bij' (fun y _ => y/x) (fun y _ => x*y) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨div_mem_div hy hx,by rw [div_mul_div_comm,he,div_self']⟩,
      mem_translate_iff.mpr ⟨y,hy,by rw [div_eq_mul_inv,mul_comm]⟩⟩
  · intro y hy
    obtain ⟨h,h'⟩ := mem_filter.mp hy
    have he := (mem_filter.mp h).2
    have hf := mem_translate_inv.mp h'
    rw [inv_inv] at hf
    exact mem_filter.mpr ⟨hf,by rw [mul_mul_mul_comm,he,mul_one]⟩
  · intro y _
    simp [mul_comm x]
  intro y _
  exact mul_div_cancel_left _ _

theorem diagonal_moment (A : Finset G) :
    ∑ z∈A*A, (diag A z)^2=∑ z∈torsion A, r A z := by
  rw [diag_change]
  let B := fun x : G => (torsion A).filter fun z => z∈translate x⁻¹ A
  have h := count_both A (torsion A) B (fun _ _ => filter_subset ..)
  refine (sum_congr rfl (fun _ hx => diag_at hx)).trans (h.trans ?_)
  apply sum_congr rfl
  intro z hz
  rw [r_filter]
  simp only [B,mem_filter,hz,true_and]

end Pressure

end Directions
