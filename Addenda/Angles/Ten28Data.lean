module

public import Addenda.Angles.Ten28Symmetry

/-!
# Trace coordinates and finite fibres
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.Ten28

variable {h : ℕ} {S : Finset (ℂ × ℂ)} {d e f D : ℂ}
variable {z w : ℂ} {σ : ℂ ≃+* ℂ}
variable {a b c r t u v : ℂ}
variable {x y k : ℂ} {Y : Finset ℂ}


def tr (x : ℂ) := x+x⁻¹
def slot (a b c y : ℂ) := a*y+b+c/y
def read (a b c y : ℂ) := 2-(slot a b c y)⁻¹

structure Sample (Y : Finset ℂ) (h : ℕ) (a b c : ℂ) : Prop where
  odd : Odd h
  first : a ≠ 0
  last : c ≠ 0
  root : ∀ y ∈ Y, y^h = 1
  data : ∀ y ∈ Y, ∃ x : ℂ, x^h = 1 ∧ (2-tr x)*slot a b c y = 1

theorem root_ne (ho : Odd h) (hx : x^h = 1) : x ≠ 0 :=
  unit_ne (norm_eq_one_of_pow_eq_one hx ho.pos.ne')

theorem tr_real (ho : Odd h) (hx : x^h = 1) : conj (tr x) = tr x := by
  rw [tr,map_add,map_inv₀,←Complex.inv_eq_conj (norm_eq_one_of_pow_eq_one hx ho.pos.ne'),
    inv_inv,add_comm]

theorem index (ho : Odd h) (hs : Square h σ) (hx : x^h = 1) : Index h σ (tr x) := by
  refine ⟨?_,?_,tr_real ho hx⟩
  · have hn := root_ne ho hx
    rw [tr,next,map_add,map_inv₀,hs x hx]
    field_simp
    ring
  rw [tr,map_add,map_inv₀,reset ho hs hx]

theorem slot_eq (h₁ : a ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (he : slot a b c x = slot a b c y) : x = y ∨ x = c/a/y := by
  unfold slot at he
  have hf : (x-y)*(a*x*y-c) = 0 := by
    field_simp at he
    linear_combination he
  rcases mul_eq_zero.mp hf with hf|hf
  · exact .inl (sub_eq_zero.mp hf)
  right
  field_simp
  linear_combination hf

theorem tr_eq (hx : x ≠ 0) (hy : y ≠ 0) (he : tr x = tr y) : x = y ∨ x = y⁻¹ := by
  have hh : slot 1 0 1 x = slot 1 0 1 y := by simpa [tr,slot,one_div] using he
  simpa only [div_one,one_div] using slot_eq one_ne_zero hx hy hh

theorem read_eq (he : (2-tr x)*slot a b c y = 1) : read a b c y = tr x := by
  rw [read,←eq_inv_of_mul_eq_one_left he]
  ring

theorem Sample.ne (s : Sample Y h a b c) (hy : y ∈ Y) : y ≠ 0 :=
  root_ne s.odd (s.root y hy)

theorem Sample.level (s : Sample Y h a b c) (hs : Square h σ) (hy : y ∈ Y) :
    Index h σ (read a b c y) ∧ (2-read a b c y)*slot a b c y = 1 := by
  obtain ⟨x,hx,he⟩ := s.data y hy
  rw [read_eq he]
  exact ⟨index s.odd hs hx,he⟩

end Directions.Ten28
