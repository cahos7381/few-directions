module

public import Directions.Conic.SpinApart

/-!
# A singleton orbit cannot coexist with any antipodal pair
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring
variable {P Q V X : Finset ℂ} {A E : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z p q : ℂ} {a b c : ℝ} {i j k n m D W : ℕ} {F : PlaneMap}

open Phase
variable {r w d z₁ z₂ : ℂˣ}

theorem transfer_single (hs : PairedEnds A s) (hx : u∈A) (hn : -u∉A) :
    s/u∈A ∧ -(s/u)∉A := by
  have hp := outside hx (show u∉defect A s from fun h => hn (mem_filter.mp (hs _ h)).1)
  refine ⟨hp,fun he => ?_⟩
  have hb : -(s/u)∈defect A s := mem_filter.mpr ⟨he,by rwa [div_neg,div_div_cancel]⟩
  have hc := (mem_filter.mp (hs _ hb)).2
  rw [neg_neg,div_div_cancel] at hc
  exact hc hx

theorem two_orbits (hP : Regular P) (hs : coords A ⊆ P.image F)
    (hu : ∀ z∈coords A, ‖z‖=1) (ha : At P i a) (hb : At P (i+1) b)
    (he : PairedEnds A (label F a)) (hf : PairedEnds A (label F b))
    (hr : r∈A) (hr' : -r∈A) : ∀ u∈A, -u∈A := by
  intro u hu'
  by_contra hn
  let C := A.filter fun w => -w∉A
  let f := fun w : ℂˣ => value (vec F a) (vec F b) (↑(r/w) : ℂ)
  obtain ⟨x,hx,hm⟩ := C.exists_max_image f ⟨u,mem_filter.mpr ⟨hu',hn⟩⟩
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := transfer_single he hx hx'
  obtain ⟨hz,hz'⟩ := transfer_single hf hy hy'
  have h₁ : r/x≠1 := fun e => hx' ((div_eq_one.mp e) ▸ hr')
  have hi : r/x/(label F b/label F a)=r/(label F b/(label F a/x)) := by
    simp [div_eq_mul_inv,mul_comm,mul_assoc]
  have h₂ : r/x≠label F b/label F a := by
    intro e
    have ht := div_eq_one.mp (hi.symm.trans (div_eq_one.mpr e))
    exact hz' (ht ▸ hr')
  have h₃ : label F a*(r/x)∈restricted A :=
    mem_restricted.mpr ⟨_,hy,_,hr,fun e => hy' (e.symm ▸ hr'),by
      rw [div_mul_eq_mul_div,←mul_div_assoc]⟩
  have hlt := rises hP hs hu ha hb h₁ h₂ h₃
  rw [hi] at hlt
  exact hlt.not_ge (hm _ (mem_filter.mpr ⟨hz,hz'⟩))

end Turn

end Directions
