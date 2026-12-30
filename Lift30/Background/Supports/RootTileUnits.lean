module

public import Lift30.Background.Supports.RootTileMap

/-!
# Signed coordinate vectors and their restricted sums
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell

open scoped Classical Pointwise
open Pressure Pressure.Cover
open Multiplicative
variable {r : ℕ}
abbrev Grid (r : ℕ) := Fin r → ℤ
abbrev Label (r : ℕ) := Fin r × Bool

def sign (b : Bool) : ℤ := if b then 1 else -1
def unitVec (i : Fin r) (b : Bool) : Grid r := Pi.single i (sign b)
def tip (t : Label r) : Multiplicative (Grid r) := ofAdd (unitVec t.1 t.2)
def tips (r : ℕ) := (univ : Finset (Label r)).image tip
def tile (r : ℕ) := (restricted (tips r)).image toAdd
def evenGrid (r : ℕ) : AddSubgroup (Grid r) where
  carrier := {v | 2 ∣ (∑ i, v i)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change 2 ∣ ∑ i, (a+b) i
    simp only [Pi.add_apply,sum_add_distrib]
    exact dvd_add ha hb
  neg_mem' := by
    intro a ha
    change 2 ∣ ∑ i, (-a) i
    simp only [Pi.neg_apply,sum_neg_distrib,dvd_neg]
    exact ha

theorem even_iff {v : Grid r} : v∈evenGrid r ↔ 2 ∣ (∑ i, v i) := Iff.rfl

theorem sign_ne (b : Bool) : sign b≠0 := by cases b <;> decide

theorem tip_inj : Function.Injective (tip (r:=r)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  have hv : unitVec i b=unitVec j c := congrArg toAdd he
  have h := congrFun hv i
  rw [unitVec,unitVec,Pi.single_eq_same] at h
  by_cases hn : i=j
  · subst j
    rw [Pi.single_eq_same] at h
    cases b <;> cases c <;> first | rfl | contradiction
  rw [Pi.single_eq_of_ne hn] at h
  exact (sign_ne b h).elim

theorem tip_card (r : ℕ) : (tips r).card=2*r := by
  rw [tips,card_image_of_injective _ tip_inj]
  simp [Label,mul_comm]

theorem tip_mem (t : Label r) : tip t∈tips r := mem_image_of_mem _ (mem_univ _)

theorem tip_neg (i : Fin r) (b : Bool) : tip (i,!b)=(tip (i,b))⁻¹ := by
  change ofAdd (unitVec i (!b))=ofAdd (-(unitVec i b))
  rw [unitVec,unitVec,←Pi.single_neg]
  cases b <;> rfl

theorem tip_ninv (t : Label r) : tip t≠(tip t)⁻¹ := by
  rcases t with ⟨i,b⟩
  rw [←tip_neg]
  intro h
  have := tip_inj h
  cases b <;> simp at this

end Shell

end Directions
