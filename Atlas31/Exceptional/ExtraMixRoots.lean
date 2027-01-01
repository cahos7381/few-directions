/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Exceptional.ExtraMixNum

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Seven possible values for the second radius minus one. -/

namespace Cert.Mixed.Extras

variable {m r : List ℕ} {w : Window} {f : Image} {R : Table}
  {t x y : ℝ} {z u v : ℂ} {i j a b : ℕ}

inductive Root
  | silver
  | longGold
  | gold
  | shortGold
  | longSilver
  | four
  | bronze
  deriving DecidableEq, Repr

namespace Root

def field : Root → ℕ
  | .silver | .longSilver => 2
  | .longGold | .gold | .shortGold => 5
  | .four => 1
  | .bronze => 3

def raw : Root → Scalar
  | .silver => ⟨0,1,1⟩
  | .longGold => ⟨1,1,1⟩
  | .gold => ⟨1,1,2⟩
  | .shortGold => ⟨-1,1,2⟩
  | .longSilver => ⟨2,2,1⟩
  | .four => ⟨4,0,1⟩
  | .bronze => ⟨1,1,1⟩

def value (k : Root) := k.raw.val k.field

def coeff : Root → List ℤ
  | .silver => [-2,0,1]
  | .longGold => [-4,-2,1]
  | .gold => [-1,-1,1]
  | .shortGold => [-1,1,1]
  | .longSilver => [-4,-4,1]
  | .four => [-4,1]
  | .bronze => [-2,-2,1]

def poly (k : Root) := Poly.coeffs k.coeff

theorem at_value (k : Root) : k.raw.At k.field k.value := by
  refine ⟨?_,rfl⟩
  cases k <;> norm_num [raw]

private theorem quadratic {a b : ℝ} (hx : 0 < x) (hy : 0 < y) (hb : 0 < b)
    (hx' : x*x-a*x-b=0) (hy' : y*y-a*y-b=0) : x = y := by
  have h : (x-y)*(x*y+b) = 0 := by linear_combination y*hx' - x*hy'
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (add_pos (mul_pos hx hy) hb).ne')

theorem unique {k : Root} (ht : 0 < t) (h : k.poly.At t 0) : t = k.value := by
  have hs : Scalar.safe k.coeff = true := by cases k <;> decide +kernel
  have he := (h.same (Scalar.value_at t k.coeff) hs).symm
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  cases k <;> norm_num [coeff,Scalar.value,value,raw,field,Scalar.val] at he ⊢
  · apply quadratic (a:=0) (b:=2) ht (by positivity) (by norm_num) <;> linarith
  · apply quadratic (a:=2) (b:=4) ht (by positivity) (by norm_num) <;> nlinarith
  · apply quadratic (a:=1) (b:=1) ht (by positivity) (by norm_num) <;> nlinarith
  · apply quadratic (a:=-1) (b:=1) ht (by nlinarith [Real.sqrt_nonneg 5]) (by norm_num) <;>
      nlinarith
  · apply quadratic (a:=4) (b:=4) ht (by positivity) (by norm_num) <;> nlinarith
  · linarith
  apply quadratic (a:=2) (b:=2) ht (by positivity) (by norm_num) <;> nlinarith

theorem ne {k : Root} (ht : 0 < t) (h : t ≠ k.value) : k.poly.Ne t := by
  obtain ⟨a,ha⟩ := Poly.atCoeffs t k.coeff
  exact ⟨_,ha,fun he => h (unique ht (he ▸ ha))⟩

end Root

end Cert.Mixed.Extras


end Directions.Critical
