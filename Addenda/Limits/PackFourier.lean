module

public import Addenda.Limits.PackWord

/-!
# Orthogonality recovers the digits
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
namespace Packing

variable {h i j k l n m a b c d t : ℕ} {z x y p : ℂ}
variable {L R W : List ℕ} {A X : Finset ℂ}

theorem kernelSum (hh : 0 < h) (hz : IsPrimitiveRoot z h) (hi : i < h) (hj : j < h) :
    ∑ k ∈ range h, (z^i/z^j)^k = if i = j then (h:ℂ) else 0 := by
  have hn := pow_ne_zero j (hz.ne_zero hh.ne')
  split
  next e => simp [e,div_self hn]
  next e =>
    have hx : z^i/z^j ≠ 1 := mt (fun he => hz.pow_inj hi hj ((div_eq_one_iff_eq hn).mp he)) e
    rw [geom_sum_eq hx,div_pow,←pow_mul,←pow_mul,mul_comm i,mul_comm j,
      pow_mul,pow_mul z h j,hz.pow_eq_one,one_pow,one_pow,div_one,sub_self,zero_div]

theorem recover (hh : 0 < h) (hz : IsPrimitiveRoot z h) (hj : j < h) (L : List ℕ) :
    ∑ k ∈ range h, evalAt (z^k) L / (z^j)^k = (digit h L j : ℂ)*h := by
  have hr (k : ℕ) : (z^k)^h = 1 := by rw [←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  simp_rw [read_complex hh (hr _),sum_div]
  rw [sum_comm]
  have hi (i) (h' : i ∈ range h) :
      ∑ k ∈ range h, (digit h L i : ℂ)*(z^k)^i / (z^j)^k =
      if j = i then (digit h L i : ℂ)*h else 0 := by
    have he (k : ℕ) : (z^k)^i = (z^i)^k := by rw [←pow_mul,←pow_mul,mul_comm]
    simp_rw [he,mul_div_assoc,←div_pow,←mul_sum]
    rw [kernelSum hh hz (mem_range.mp h') hj,mul_ite,mul_zero]
    simp only [eq_comm (a := i)]
  rw [sum_congr rfl hi,sum_ite_eq,ite_eq_left (mem_range.mpr hj)]

theorem exact_test (hh : 0 < h) (hz : IsPrimitiveRoot z h) (hl : L.length ≤ 32)
    (hr : R.length ≤ 32) :
    evalAt (64:ℕ) L ≡ evalAt (64:ℕ) R [MOD 64^h-1] ↔
      ∀ k < h, evalAt (z^k) L = evalAt (z^k) R := by
  constructor
  · intro he k _
    have he := (read_nat hh L).symm.trans (he.trans (read_nat hh R))
    have hd := injective (digit_bound hl) (digit_bound hr)
      (he.eq_of_lt_of_lt (small _ (digit_bound hl) hh) (small _ (digit_bound hr) hh))
    have hx : (z^k)^h = 1 := by rw [←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    rw [read_complex hh hx,read_complex hh hx]
    exact sum_congr rfl (fun i hi => by rw [hd _ (mem_range.mp hi)])
  intro he
  refine (read_nat hh L).trans (Nat.ModEq.trans ?_ (read_nat hh R).symm)
  unfold Nat.ModEq
  apply congrArg (· % (64^h-1))
  unfold pack
  apply sum_congr rfl
  intro i hi
  have ht := recover hh hz (mem_range.mp hi) L
  rw [sum_congr rfl (fun k hk => congrArg (· / (z^i)^k) (he k (mem_range.mp hk))),
    recover hh hz (mem_range.mp hi)] at ht
  have hd := mul_right_cancel₀ (show (h:ℂ) ≠ 0 by exact_mod_cast hh.ne') ht
  rw [show digit h R i = digit h L i by exact_mod_cast hd]

end Packing
end Triple

end Trace

end Directions
