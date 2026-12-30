module

public import Addenda.Incidence.TripleShapes

/-!
# Seven fibres of an eight-term vanishing sum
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
namespace Seven

open Atoms Frequency

variable {φ : Mark → ℂ} {K : ℕ} {i j : Mark} {S T : Finset Mark}

structure Row (S : Finset Mark) (φ : Mark → ℂ) : Prop where
  size : S.card = 8
  sub : ∀ i ∈ S, φ i ∈ roots 210
  zero : ∑ i ∈ S, φ i = 0

def part (S : Finset Mark) (φ : Mark → ℂ) (w : ℂ) := S.filter fun i => (φ i)^30 = w
def mean (S : Finset Mark) (φ : Mark → ℂ) := (∑ i ∈ S, (φ i)^91)/7

theorem filter7 (hx : x ∈ roots 7) (hy : y ∈ roots 7) :
    (∑ k ∈ range 7, (x/y)^k) = if x = y then 7 else 0 := by
  have hn := unit_ne (roots_unit (by decide) hy)
  split
  next h => simp [h,div_self hn]
  next h =>
    rw [geom_sum_eq (mt (div_eq_one_iff_eq hn).mp h),div_pow,
      (mem_roots (by decide)).mp hx,(mem_roots (by decide)).mp hy,div_one,sub_self,zero_div]

namespace Row

variable (q : Row S φ)
include q

theorem maps (hi : i ∈ S) : (φ i)^30 ∈ roots 7 := by
  rw [mem_roots (by decide),←pow_mul]
  exact (mem_roots (by decide)).mp (q.sub i hi)

theorem twist7 (hk : k < 6) :
    ∑ i ∈ S, (φ i)^91*((φ i)^30/w)^(k+1) = 0 := by
  have ho : ∀ j : Fin 6, (91+30*((j:ℕ)+1)).Coprime 210 := by decide
  have ht := Frequency.twist (weight := fun _ => 1) (by decide) (ho ⟨k,hk⟩)
    q.sub (by simpa using q.zero)
  simp only [Rat.cast_one,one_mul] at ht
  simp_rw [div_pow,←pow_mul,←mul_div_assoc,←pow_add,←sum_div]
  rw [ht,zero_div]

theorem constant (hw : w ∈ roots 7) :
    ∑ i ∈ part S φ w, (φ i)^91 = mean S φ := by
  let a := fun (i : Mark) (j : ℕ) => (φ i)^91*((φ i)^30/w)^j
  have ht : ∑ i ∈ S, ∑ j ∈ range 7, a i j = ∑ i ∈ S, (φ i)^91 := by
    rw [sum_comm,sum_range_succ',sum_eq_zero (fun j hj => q.twist7 (w := w) (mem_range.mp hj))]
    simp [a]
  have hi (i : Mark) (hi : i ∈ S) :
      ∑ j ∈ range 7, a i j = (if (φ i)^30 = w then (φ i)^91 else 0) * 7 := by
    unfold a
    rw [←mul_sum,filter7 (q.maps hi) hw]
    split <;> simp
  rw [sum_congr rfl hi,←sum_mul] at ht
  rw [part,sum_filter,mean,eq_div_iff (by norm_num)]
  exact ht

end Row

end Seven
end Triple

end Trace

end Directions
