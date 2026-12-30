module

public import Addenda.Configurations.WitnessTable

/-!
# Exact complex identities for the surviving pairs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PolygonTest

open Directions.Torsion

variable {z p q : ℂ} {i j a b : ℕ}

theorem phi (hz : IsPrimitiveRoot z 120) :
    z^32+z^28-z^20-z^16-z^12+z^4+1 = 0 := by
  have h : z^8-z^4+1 ≠ 0 := by
    intro he
    apply hz.pow_ne_one_of_pos_of_lt (show 24 ≠ 0 by decide) (by decide)
    linear_combination (z^12-1)*(z^4+1)*he
  have ht : z^20 + 1 ≠ 0 := by
    intro he
    apply hz.pow_ne_one_of_pos_of_lt (show 40 ≠ 0 by decide) (by decide)
    linear_combination (z^20-1)*he
  apply mul_left_cancel₀ (mul_ne_zero h ht)
  linear_combination half hz

def short (z : ℂ) (e : ℕ) := (-1 : ℂ)^(e/60)*z^(e%60)

theorem reduce_power (hz : IsPrimitiveRoot z 120) (e : ℕ) : z^e = short z e := by
  rw [short,←half hz,←pow_mul,←pow_add,Nat.div_add_mod]

theorem expand_row (hz : IsPrimitiveRoot z 120) (a b i j : ℕ) :
    row z a b i j = short z (2*i+7) + short z (2*i+53) +
      (short z (i+2*j+a) + short z (i+2*j+(60-a))) +
      (short z (j+b) + short z (j+(60-b))) := by
  simp only [←reduce_power hz,row,sine,mul_add,←pow_add]

set_option maxHeartbeats 1800000 in
theorem sufficient (hz : IsPrimitiveRoot z 120) (h : (i,j) ∈ candidates) :
    row z 28 25 i j = row z 25 28 j i := by
  simp only [candidates,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | 
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | 
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | 
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | 
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp only [expand_row hz,short]
    norm_num
    ring
  · simp only [expand_row hz,short]
    norm_num
    ring
  · simp only [expand_row hz,short]
    norm_num
  · simp only [expand_row hz,short]
    norm_num
    ring
  · simp only [expand_row hz,short]
    norm_num
    ring
  · simp only [expand_row hz,short]
    norm_num
    ring
  · simp only [expand_row hz,short]
    norm_num
    ring
  · simp only [expand_row hz,short]
    norm_num
    linear_combination (z + (-2) * z^5 + (2) * z^9 - z^13 + z^21 - z^25) * phi hz
  · simp only [expand_row hz,short]
    norm_num
    ring
  · simp only [expand_row hz,short]
    norm_num
    linear_combination (z^11 + z^19 - z^23 + z^27) * phi hz
  · simp only [expand_row hz,short]
    norm_num
  · simp only [expand_row hz,short]
    norm_num
    ring
  · simp only [expand_row hz,short]
    norm_num
    ring
  · simp only [expand_row hz,short]
    norm_num
    ring
  · simp only [expand_row hz,short]
    norm_num
    linear_combination (z - z^5 + z^9 + z^17) * phi hz
  · simp only [expand_row hz,short]
    norm_num
  · simp only [expand_row hz,short]
    norm_num
    linear_combination (- z^3 + z^7 - z^15 + (2) * z^19 + (-2) * z^23 + z^27) * phi hz
  · simp only [expand_row hz,short]
    norm_num
    ring
  · simp only [expand_row hz,short]
    norm_num
    ring
  · simp only [expand_row hz,short]
    norm_num
    ring
  · simp only [expand_row hz,short]
    norm_num
    ring
  · simp only [expand_row hz,short]
    norm_num
    ring

theorem collapse (hz : IsPrimitiveRoot z 120)
    (h : (i,j) ∈ [(25,21),(60,0),(99,95)]) :
    row z 28 28 i j = row z 28 28 j i := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp only [expand_row hz,short]
    norm_num
    ring
  · simp only [expand_row hz,short]
    norm_num
    ring
  · simp only [expand_row hz,short]
    norm_num
    ring

end PolygonTest

end Directions
