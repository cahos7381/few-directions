module

public import Addenda.Incidence.TripleFour

/-!
# The exceptional vertices have bounded order relative to the axis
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

def bounded (x p : ℂ) (k : ℕ) : Prop := (x^2)^k = p^k

def small (X : Finset ℂ) (p : ℂ) (k : ℕ) : Prop := ∀ x ∈ X, bounded x p k

theorem bounded.raise (hf : bounded x p k) (hm : k ∣ n) : bounded x p n := by
  obtain ⟨m,rfl⟩ := hm
  unfold bounded at *
  rw [pow_mul,pow_mul,hf]

theorem small.raise (hf : small X p k) (hm : k ∣ n) : small X p n :=
  fun _ hx => (hf _ hx).raise hm

theorem pivot_eq (hx : x ≠ 0) : pivot X p x ↔ p*x^2 = -productOf X := by
  rw [pivot,mass]
  field_simp
  constructor <;> intro he <;> linear_combination he

theorem erase_prod (hx : x ∈ X) : productOf X = x*productOf (X.erase x) := by
  rw [productOf,productOf,←mul_prod_erase _ _ hx]

namespace Scene

variable (q : Scene O A X u h)
include q

theorem small_four (hn : ∀ x ∈ X, ¬pivot X (code u) x) : small X (code u) 210 := by
  have hs := q.one_frequency hn
  intro x hx
  have h₁ := power_base hs hx (q.nz hx)
  rw [power_product hs hx q.code_nz,q.size] at h₁
  rw [bounded,←pow_mul,mul_comm 2,pow_mul]
  apply mul_right_cancel₀ (pow_ne_zero 2 (pow_ne_zero 210 (q.nz hx)))
  rw [h₁]
  ring

theorem small_three (hx : x ∈ X) (hp : pivot X (code u) x)
    (hs : single (X.erase x) (code u) (productOf X) 30) :
    small X (code u) 60 := by
  have h₁ := congrArg (fun t : ℂ => t^30) ((pivot_eq (q.nz hx)).mp hp)
  rw [mul_pow,Even.neg_pow (by decide : Even 30),←pow_mul,mul_comm 2,pow_mul] at h₁
  have hy : (X.erase x).card = 3 := by rw [card_erase_of_mem hx,q.size]
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (X.erase x).card by omega)
  have hb := q.nz (erase_subset _ _ ha)
  have h₂ := power_base hs ha hb
  have he := mul_left_cancel₀ (pow_ne_zero 30 q.code_nz) (h₁.trans h₂.symm)
  have ht : code u ^ 30 = x^30*a^30 := by
    rw [erase_prod hx,mul_pow,power_product hs ha q.code_nz,hy] at h₂
    apply mul_right_cancel₀ (pow_ne_zero 2 (pow_ne_zero 30 hb))
    rw [h₂];ring
  intro y hY
  have h₃ : (y^30)^2 = (a^30)^2 := by
    by_cases e : y = x
    · rwa [e]
    rw [power_eq hs (mem_erase.mpr ⟨e,hY⟩) ha q.code_nz]
  unfold bounded
  rw [show 60=30*2 by decide,pow_mul,pow_mul,←pow_mul y,mul_comm 2 30,pow_mul,ht,mul_pow,he,h₃]
  ring

end Scene

end Triple

end Trace

end Directions
