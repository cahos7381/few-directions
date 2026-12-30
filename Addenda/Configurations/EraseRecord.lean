module

public import Addenda.Limits.Packed

/-!
# Counting residual quadrangles through a fixed vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Deletion

variable {h i j k l n m d e f : ℕ} {z x y p u v w a b c t : ℂ}
variable {O A B X Y U : Finset ℂ} {S T : Finset (Finset ℂ)}

open Packing

abbrev Row := ℕ × ℕ × ℕ × ℕ

def ok (h s : ℕ) (r : Row) : Bool :=
  let (i,j,k,l) := r
  decide (i < j ∧ j < k ∧ k < l ∧ l < h) && probe h s i j k l

def occurs (n : ℕ) (r : Row) : Bool :=
  let (i,j,k,l) := r
  n == i || n == j || n == k || n == l

def points (z : ℂ) (r : Row) := quad z r.1 r.2.1 r.2.2.1 r.2.2.2

def through (S : Finset (Finset ℂ)) (t : ℂ) := S.filter fun X => t ∈ X

def degree (A : Finset ℂ) (p t : ℂ) := (through (tests A p) t).card

def scale (p t : ℂ) := orderOf (t^2/p)

theorem test_scale (hp : p ≠ 0) : scale p t ∣ k ↔ bounded t p k := by
  rw [scale,orderOf_dvd_iff_pow_eq_one,div_pow,div_eq_one_iff_eq (pow_ne_zero _ hp)]
  rfl

theorem at_power (hh : 2 < h) (hz : IsPrimitiveRoot z h) (n : ℕ) :
    scale z (z^n) = h / Nat.gcd h (2*n+h-1) := by
  have he : (z^n)^2/z = z^(2*n+h-1) := by
    rw [div_eq_iff (hz.ne_zero (by omega)),←pow_succ,Nat.sub_add_cancel (by omega),
      pow_add,hz.pow_eq_one,mul_one,←pow_mul,mul_comm]
  rw [scale,he,orderOf_pow' z (by omega : 2*n+h-1 ≠ 0),←hz.eq_orderOf]

def price (d e : ℕ) : ℕ :=
  match d with
  | 12 => if e = 4 then 2 else 1
  | 30 => if e = 2 then 0 else if e = 30 then 12 else 16
  | 42 => if e = 2 then 0 else 8
  | 60 => if e = 4 then 2 else if e = 12 then 1 else 8
  | _ => 0

def report (h : ℕ) (D : List Row) (n : ℕ) : Bool :=
  D.countP (occurs n) == price h (h / Nat.gcd h (2*n+h-1))

end Deletion
end Triple

end Trace

end Directions
