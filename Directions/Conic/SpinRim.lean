module

public import Directions.Conic.SpinSingle

/-!
# Missing squares lie among the four possible ends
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

def rim (A : Finset ℂˣ) (s t : ℂˣ) := defect A s ∪ A.filter fun x => s/x∈defect A t

theorem rim_small (h : SmallHoles A s t) : (rim A s t).card≤2 := by
  have hl : (A.filter fun x => s/x∈defect A t).card≤(defect A t).card :=
    card_le_card_of_injOn (fun x => s/x) (fun _ hx => (mem_filter.mp hx).2)
      (fun _ _ _ _ he => div_right_injective he)
  exact (card_union_le ..).trans (Nat.add_le_add h.fst (hl.trans h.snd))

theorem advance (hx : u∈A) (hn : u∉rim A s t) : t/s*u∈A := by
  rw [rim,mem_union,not_or] at hn
  have he := outside (outside hx hn.1)
    (show s/u∉defect A t from fun h => hn.2 (mem_filter.mpr ⟨hx,h⟩))
  rw [div_mul_eq_mul_div,←div_div_eq_mul_div]
  exact he

theorem owner_ends (hd : (t/s)*(t/s)≠1) : owners A ⊆ rim A s t ∪ rim A t s := by
  intro x hx
  obtain ⟨hx,hn⟩ := mem_owners.mp hx
  by_contra he
  rw [mem_union,not_or] at he
  have hu := advance hx he.1
  have hv := advance hx he.2
  have hne : t/s*x≠s/t*x := by
    intro hh
    apply hd
    calc
      _ = t/s*(s/t) := congrArg (t/s * ·) (mul_right_cancel hh)
      _ = 1 := by rw [←inv_div t s,mul_inv_cancel]
  exact hn (mem_restricted.mpr ⟨_,hu,_,hv,hne,by
    rw [mul_mul_mul_comm,←inv_div t s,mul_inv_cancel,one_mul]⟩)

end Turn

end Directions
