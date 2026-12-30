module

public import Addenda.Incidence.TriplePivot

/-!
# Four unit terms force two cancelling vertex pairs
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

namespace Triple

open Atoms Frequency

variable {K : ℕ} {i j : Mark} {S T : Finset Mark} {f g : ℂ}

variable {l' : ℂ → ℂ}

theorem mass_flip (h₁ : r ≠ 0) (h₂ : p ≠ 0) (hx : x ≠ 0)
    (hg : g = p*x ∨ g = r/x) : mass p r x = g + p*r/g := by
  unfold mass
  rcases hg with rfl | rfl <;> field_simp
  ring

namespace Scene

variable (q : Scene O A X u h)
include q

theorem base_nz : productOf X ≠ 0 := unit_ne (roots_unit q.pos (products q.pos q.poly))

theorem no_transversal (ht : transversal X (code u) (productOf X) l') : False := by
  have hu (x) (hx : x ∈ X) : ‖l' x‖ = 1 := by
    have h₁ := roots_unit q.pos (q.poly hx)
    rcases ht.1 _ hx with h|h
    · rw [h,norm_mul,roots_unit q.pos q.old,h₁,one_mul]
    rw [h,norm_div,roots_unit q.pos (products q.pos q.poly),h₁,div_one]
  have hc (x) (hx : x ∈ X) (y) (hy : y ∈ X) (hd : x ≠ y) : l' x + l' y ≠ 0 := by
    intro he
    apply q.pair_ne hx hy hd
    rw [mass_flip q.base_nz q.code_nz (q.nz hx) (ht.1 _ hx),
      mass_flip q.base_nz q.code_nz (q.nz hy) (ht.1 _ hy),
      eq_neg_of_add_eq_zero_right he,div_neg]
    ring
  obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄,h₅,h₆,he⟩ := card_eq_four.mp q.size
  have ha : a ∈ X := by rw [he];simp
  have hb : b ∈ X := by rw [he];simp
  have hh : c ∈ X := by rw [he];simp
  have hd : d ∈ X := by rw [he];simp
  have ht' := ht.2
  simp [he,h₁,h₂,h₃,h₄,h₅,h₆,←add_assoc] at ht'
  rcases Atoms.four (hu _ ha) (hu _ hb) (hu _ hh) (hu _ hd) ht' with h|h|h
  · exact hc _ ha _ hb h₁ h
  · exact hc _ ha _ hh h₂ h
  exact hc _ ha _ hd h₃ h

theorem one_frequency (hn : ∀ x ∈ X, ¬pivot X (code u) x) :
    single X (code u) (productOf X) 210 :=
  (q.four hn).dichotomy.resolve_right (fun ⟨_,ht⟩ => q.no_transversal ht)

end Scene

theorem power_eq (hs : single Y p r K) (hx : x ∈ Y) (hy : y ∈ Y) (hp : p ≠ 0) :
    x^K = y^K := by
  have he := (hs x hx y hy).1
  rw [mul_pow,mul_pow] at he
  exact mul_left_cancel₀ (pow_ne_zero _ hp) he

theorem power_base (hs : single Y p r K) (hx : x ∈ Y) (hn : x ≠ 0) :
    p^K*(x^K)^2 = r^K := by
  have he := (hs x hx x hx).2
  rw [mul_pow,div_pow,eq_div_iff (pow_ne_zero _ hn)] at he
  rwa [pow_two,←mul_assoc]

theorem power_product (hs : single Y p r K) (hx : x ∈ Y) (hp : p ≠ 0) :
    (productOf Y)^K = (x^K)^Y.card := by
  rw [productOf,←prod_pow,prod_congr rfl (fun _ hy => power_eq hs hy hx hp),prod_const]

end Triple

end Trace

end Directions
