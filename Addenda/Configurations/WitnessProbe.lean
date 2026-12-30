module

public import Lift30.Background.Orders.Torsion
public import Mathlib.Tactic.NormNum.Prime

/-!
# A finite field test for vanishing at a primitive 120th root
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PolygonTest

open Directions.Torsion

variable {z p q : ℂ} {i j a b : ℕ}

open Polynomial

private theorem probe_prime : Nat.Prime 298801 := by norm_num

theorem probe_root : IsPrimitiveRoot (3 : ZMod 298801) 120 := by
  have hp : (3 : ZMod 298801) ^ 120 = 1 := by
    have ht : (3:ℕ)^120 ≡ 1 [MOD 298801] := by decide +kernel
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr ht
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) hp
  have hv : (List.range 120).all (fun i => decide (i = 0 ∨ 3^i % 298801 ≠ 1)) = true := by
    decide +kernel
  intro l hl hlt
  have ht := (of_decide_eq_true (List.all_eq_true.mp hv l (List.mem_range.mpr hlt))).resolve_left hl.ne'
  have he : ¬(3:ℕ)^l ≡ 1 [MOD 298801] := ht
  simpa using mt (ZMod.natCast_eq_natCast_iff ..).mp he

/-- Only the forward implication is needed. We prove the actual matches in ℂ. -/
theorem probe (hz : IsPrimitiveRoot z 120) (f : ℤ[X]) (he : aeval z f = 0) :
    aeval (3 : ZMod 298801) f = 0 := by
  let _ : Fact (Nat.Prime 298801) := ⟨probe_prime⟩
  have hu : NeZero (120 : ZMod 298801) := by
    constructor
    change (↑(120:ℕ) : ZMod 298801) ≠ 0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    decide
  have hd := minpoly.isIntegrallyClosed_dvd (hz.isIntegral (by decide)) he
  rw [← cyclotomic_eq_minpoly hz (by decide)] at hd
  obtain ⟨g,rfl⟩ := hd
  have hl : aeval (3 : ZMod 298801) (cyclotomic 120 ℤ) = 0 := by
    rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic,← IsRoot.def,isRoot_cyclotomic_iff]
    exact probe_root
  rw [map_mul,hl,zero_mul]

def sine {R : Type*} [Semiring R] (z : R) (a : ℕ) := z^a + z^(60-a)

def row {R : Type*} [Semiring R] (z : R) (a b i j : ℕ) :=
  z^(2*i)*sine z 7 + z^(i+2*j)*sine z a + z^j*sine z b

theorem cast_row (a b i j : ℕ) :
    (↑(row 3 a b i j : ℕ) : ZMod 298801) = row 3 a b i j := by
  simp only [row,sine,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem detect (hz : IsPrimitiveRoot z 120) (he : row z a b i j = row z b a j i) :
    row 3 a b i j % 298801 = row 3 b a j i % 298801 := by
  have hf : aeval z (row (X : ℤ[X]) a b i j - row X b a j i) = 0 := by
    simp only [row,sine,map_sub,map_pow,aeval_X,map_mul,map_add,sub_eq_zero]
    exact he
  have hd := probe hz _ hf
  simp only [row,sine,map_sub,map_pow,aeval_X,map_mul,map_add,sub_eq_zero] at hd
  change (row 3 a b i j : ℕ) ≡ row 3 b a j i [MOD 298801]
  rw [←ZMod.natCast_eq_natCast_iff,cast_row,cast_row]
  exact hd

end PolygonTest

end Directions
