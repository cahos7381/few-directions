module

public import Directions.NearMinimum.PhaseOrders
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Möbius inversion for antipodal patterns

There are 2^(q/2−1) marked transversals. A transversal occurs at every
odd divisor of its period, so the sum weighted by the Möbius function
selects precisely the transversals with trivial rotation group.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

open ArithmeticFunction

variable {q r h : ℕ} {p : ℂ}

/-- The number of primitive antipodal patterns up to rotations and reflections. -/
def patternCount (q : ℕ) : ℕ :=
  (∑ d ∈ q.divisors with Odd d, moebius d * 2^((q/d)/2-1)).toNat

theorem isolate (hr : Odd r) (hd : r ∣ q) (hq : 0 < q) :
    (∑ d ∈ q.divisors with Odd d, if d ∣ r then moebius d else 0) =
      if r = 1 then 1 else 0 := by
  have he : (q.divisors.filter Odd).filter (· ∣ r) = r.divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors]
    refine ⟨fun h => ⟨h.2,hr.pos.ne'⟩,fun h => ⟨⟨⟨h.1.trans hd,hq.ne'⟩,?_⟩,h.1⟩⟩
    obtain ⟨b,hb⟩ := h.1
    rw [hb] at hr
    exact (Nat.odd_mul.mp hr).1
  rw [← sum_filter,he,← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]

theorem primitive_sum (he : Even q) (hq : 2 ≤ q) (hp : p^q = -1) :
    ∑ d ∈ q.divisors with Odd d, moebius d * 2^((q/d)/2-1) =
      ((stratum q p 1).card : ℤ) := by
  have aux (d) (hd : d ∈ q.divisors.filter Odd) :
      moebius d * 2^((q/d)/2-1) =
      ∑ S ∈ markedSets q p, if d ∣ (holes S q).card then moebius d else 0 := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hd
    have hh := multiple_card he hq hp (Nat.mem_divisors.mp h1).1 h2
    rw [← sum_filter,sum_const,nsmul_eq_mul,← multiples,hh]
    push_cast
    rw [mul_comm]
  rw [sum_congr rfl aux,sum_comm,stratum,← sum_boole]
  refine sum_congr rfl fun S hs => ?_
  have hm := mem_markedSets.mp hs
  obtain ⟨ho,hd⟩ := hm.order hm.gap
  exact isolate ho hd (by omega)

theorem primitive_count (he : Even q) (hq : 2 ≤ q) (hp : p^q = -1) :
    (stratum q p 1).card = patternCount q := by
  rw [patternCount,primitive_sum he hq hp,Int.toNat_natCast]

theorem order_count (he : Even q) (hq : 2 ≤ q) (hp : p^(q*h) = -1) (ho : Odd h) :
    (stratum (q*h) p h).card = patternCount q := by
  rw [stratum_card ho,primitive_count he hq]
  rwa [← pow_mul,mul_comm h]

end Phase

end Directions
