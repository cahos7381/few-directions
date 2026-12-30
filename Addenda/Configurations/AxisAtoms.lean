module

public import Addenda.Configurations.AxisExamples

/-!
# Eight labelled terms and the involution induced by conjugation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Atoms

abbrev Mark := ℂ × Bool
variable {S T : Finset Mark} {i j f g : Mark} {K : ℕ}


def marks (X : Finset ℂ) := X ×ˢ (univ : Finset Bool)

def mon (r : ℂ) (i : Mark) := if i.2 then i.1 else r/i.1

def val (p r : ℂ) (i : Mark) := (if i.2 then p else 1) * mon r i

def rev (i : Mark) : Mark := (i.1,!i.2)

theorem mem_marks : i ∈ marks X ↔ i.1 ∈ X := by simp [marks]

theorem mark_size (X : Finset ℂ) : (marks X).card = X.card*2 := by simp [marks]

theorem rev_rev (i : Mark) : rev (rev i) = i := by simp [rev]

theorem rev_ne (i : Mark) : rev i ≠ i := by
  rcases i with ⟨x,_|_⟩ <;> simp [rev]

theorem rev_inj : Function.Injective rev := Function.Involutive.injective rev_rev

theorem rev_mem (hi : i ∈ marks X) : rev i ∈ marks X := mem_marks.mpr ((mem_marks (i := i)).mp hi)

theorem total (p r : ℂ) (X : Finset ℂ) : ∑ i ∈ marks X, val p r i = moment X p r := by
  rw [marks,sum_product,moment,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_bool]
  simp [val,mon,div_eq_mul_inv]

theorem mon_mem (hh : 0 < h) (hs : X ⊆ roots h) (hr : r ∈ roots h) (hi : i ∈ marks X) :
    mon r i ∈ roots h := by
  have hx := hs (mem_marks.mp hi)
  unfold mon
  split
  · exact hx
  rw [div_eq_mul_inv]
  exact mul_mem_roots hh hr (inv_mem_roots hh hx)

theorem val_norm (hp : ‖p‖ = 1) (hm : ‖mon r i‖ = 1) : ‖val p r i‖ = 1 := by
  rw [val,norm_mul,hm,mul_one]
  split <;> simp [hp]

theorem flip_product (hx : i.1 ≠ 0) (p r : ℂ) : val p r i * val p r (rev i) = p*r := by
  rcases i with ⟨x,_|_⟩ <;> simp [val,rev,mon] at * <;> field_simp

theorem flip_sum (h₁ : ∀ i ∈ S, ‖val p r i‖ = 1) (h₂ : ∀ i ∈ S, i.1 ≠ 0)
    (h₃ : ∑ i ∈ S, val p r i = 0) : ∑ i ∈ S.image rev, val p r i = 0 := by
  have he (i : Mark) (hi : i ∈ S) : val p r (rev i) = p*r*conj (val p r i) := by
    rw [←flip_product (h₂ i hi) p r,mul_comm (val p r i),mul_assoc,unit_conj (h₁ _ hi),mul_one]
  rw [sum_image rev_inj.injOn,sum_congr rfl he,←mul_sum,←map_sum,h₃,map_zero,mul_zero]

end Atoms

end Trace

end Directions
