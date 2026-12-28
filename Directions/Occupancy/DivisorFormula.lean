module

public import Directions.Occupancy.OrbitFormula

/-!
# An integer-only formula for all affine class counts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Symmetry

def cyclicContribution (h t : ℕ) : ℕ :=
  ∑ d ∈ (h.gcd t).divisors, d.totient * (2 * h / d).choose (t / d)

def reflectionContribution (h t : ℕ) : ℕ :=
  if 2 ∣ t then h * h.choose (t / 2) else 0

/-- Computable from h and the number of deletions. -/
def orbitCount (h t : ℕ) : ℕ :=
  (cyclicContribution h t + reflectionContribution h t) / (2 * h)

variable {h n t d : ℕ}

theorem roots_of_order (h0 : 0 < h) (hd : d ∣ h) :
    ((roots h).filter (fun c => orderOf c = d)).card = d.totient := by
  have hd0 := Nat.pos_of_dvd_of_pos hd h0
  have he : (roots h).filter (fun c => orderOf c = d) = primitiveRoots d ℂ := by
    ext c
    rw [mem_filter, mem_roots h0, mem_primitiveRoots hd0]
    constructor
    · rintro ⟨_, rfl⟩
      exact IsPrimitiveRoot.orderOf c
    · intro hp
      have he := (IsPrimitiveRoot.orderOf c).unique hp
      exact ⟨orderOf_dvd_iff_pow_eq_one.mp (he ▸ hd), he⟩
  rw [he, (isPrimitiveRoot_exp d hd0.ne').card_primitiveRoots]

theorem cyclic_eq (h0 : 0 < h) (t : ℕ) : rotationSum h t = cyclicContribution h t := by
  have hg := Nat.gcd_pos_of_pos_left t h0
  have hm (c : ℂ) (hc : c ∈ roots h) : orderOf c ∈ h.divisors :=
    Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one ((mem_roots h0).mp hc), h0.ne'⟩
  have he := sum_fiberwise_of_maps_to (g := orderOf) hm
    (fun c => Cycles.count (2 * h) t (orderOf c))
  have hs : (h.gcd t).divisors ⊆ h.divisors := fun d hd => Nat.mem_divisors.mpr
    ⟨(Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hd).1).1, h0.ne'⟩
  calc
    rotationSum h t = ∑ d ∈ h.divisors, d.totient * Cycles.count (2 * h) t d := by
      rw [rotationSum, ← he]
      refine sum_congr rfl fun d hd => ?_
      have hu := roots_of_order h0 (Nat.mem_divisors.mp hd).1
      rw [← hu]
      exact sum_const_nat (fun c hc => by rw [(mem_filter.mp hc).2])
    _ = ∑ d ∈ (h.gcd t).divisors, d.totient * Cycles.count (2 * h) t d := by
      symm
      apply sum_subset hs
      intro d hd hn
      have hdt : ¬d ∣ t := fun hdt => hn (Nat.mem_divisors.mpr
        ⟨Nat.dvd_gcd_iff.mpr ⟨(Nat.mem_divisors.mp hd).1, hdt⟩, hg.ne'⟩)
      rw [Cycles.count, ite_eq_right hdt, mul_zero]
    _ = cyclicContribution h t := by
      refine sum_congr rfl fun d hd => ?_
      have hdt := (Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hd).1).2
      rw [Cycles.count, ite_eq_left hdt]

theorem reflection_eq (h t : ℕ) :
    h * Cycles.count (2 * h) t 2 = reflectionContribution h t := by
  simp only [Cycles.count, reflectionContribution, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  split <;> simp

theorem count_shapes_divisors (hn : threshold ≤ n) (ho : Odd h)
    (hm : 4 * (3 * h) < 7 * (n-1)) (ht : t + n = 2 * h + 1) :
    (shapes n (3 * h)).Finite ∧ (shapes n (3 * h)).ncard * (2 * h) =
      cyclicContribution h t + reflectionContribution h t := by
  rw [← cyclic_eq ho.pos, ← reflection_eq]
  exact count_shapes hn ho hm ht

theorem orbitCount_eq (hn : threshold ≤ n) (ho : Odd h)
    (hm : 4 * (3 * h) < 7 * (n-1)) (ht : t + n = 2 * h + 1) :
    (shapes n (3 * h)).ncard = orbitCount h t := by
  rw [orbitCount, ← (count_shapes_divisors hn ho hm ht).2, Nat.mul_div_cancel _ (by
    have := ho.pos; omega)]

end Directions
