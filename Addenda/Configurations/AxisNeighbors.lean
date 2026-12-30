module

public import Addenda.Configurations.AxisFrequency

/-!
# Two kinds of bounded-degree relation among the original vertices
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

namespace Frequency

variable {K : ℕ} {i j : ℂ × ℂ × Bool}

def options (K : ℕ) (Y : Finset ℂ) (v x : ℂ) : Finset ℂ :=
  let S := (Y ×ˢ Y) ×ˢ roots K
  (S.image fun q => x*q.1.2/q.1.1*q.2) ∪
  (S.image fun q => v/(x*q.1.1*q.1.2)*q.2)

def cap (K m : ℕ) := 2*m^2*K

theorem size (hk : 0 < K) (Y : Finset ℂ) (v x : ℂ) :
    (options K Y v x).card ≤ cap K Y.card := by
  unfold options
  apply (card_union_le ..).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  rw [card_product,card_product,card_roots hk,cap]
  exact le_of_eq (by ring)

theorem flip {z w a b : ℂ} (hf : z*a = w*b) (ha : a ≠ 0) (hw : w ≠ 0)
    (h : (w/z)^K = 1) : (b/a)^K = 1 := by
  have he : b/a = z/w := by
    rw [div_eq_div_iff ha hw];linear_combination -hf
  rw [he,←inv_div,inv_pow,h,inv_one]

theorem normalize (hx : x ≠ 0) (hz : z ≠ 0) (hr : r ≠ 0) (hv : v ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) {f g : Bool}
    (he : (term r v (z,b,g) / term r v (x,a,f))^K = 1) :
    ((z*v/b)/(x*v/a))^K = 1 ∨ ((r*b/z)/(x*v/a))^K = 1 := by
  cases f <;> cases g <;> simp only [term,Bool.false_eq_true,ite_false,ite_true] at he
  · left
    apply flip _ (div_ne_zero (mul_ne_zero hx hv) ha) (div_ne_zero (mul_ne_zero hr hb) hz) he
    field_simp
  · right
    apply flip _ (div_ne_zero (mul_ne_zero hx hv) ha) (div_ne_zero (mul_ne_zero hz hv) hb) he
    field_simp
  · exact Or.inr he
  exact Or.inl he

theorem same (hk : 0 < K) (ha : a ∈ Y) (hb : b ∈ Y) (hx : x ≠ 0) (hv : v ≠ 0)
    (ha' : a ≠ 0) (hb' : b ≠ 0) (he : ((z*v/b)/(x*v/a))^K = 1) :
    z ∈ options K Y v x := by
  let e := z*v/b/(x*v/a)
  exact mem_union_left _ (mem_image.mpr ⟨((a,b),e),mem_product.mpr ⟨mem_product.mpr
    ⟨ha,hb⟩,(mem_roots hk).mpr he⟩,by dsimp [e];field_simp⟩)

theorem opposite (hk : 0 < K) (ha : a ∈ Y) (hb : b ∈ Y)
    (hx : x ≠ 0) (hz : z ≠ 0) (hy : y ≠ 0) (hv : v ≠ 0)
    (ha' : a ≠ 0) (hb' : b ≠ 0) (he : ((r*b/z)/(x*v/a))^K = 1)
    (hr : r = x*y*z*w) : w ∈ options K Y v y := by
  let e := r*b/z/(x*v/a)
  apply mem_union_right
  refine mem_image.mpr ⟨((a,b),e),mem_product.mpr ⟨mem_product.mpr
    ⟨ha,hb⟩,(mem_roots hk).mpr he⟩,?_⟩
  dsimp [e]
  rw [hr]
  field_simp

end Frequency

end Trace

end Directions
