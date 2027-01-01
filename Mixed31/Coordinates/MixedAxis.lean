/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Coordinates.MixedProduct
public import Toric31.ToricBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The saturated rank-one algebraic axis. -/

namespace ComplexGap

namespace Mixed

open Label IntermediateField
open scoped Pointwise Topology

variable {L : Finset ℂ} {u : ℂ} {d f n m : ℕ} {q : Fin d → ℂ}
  {B : Finset (Grid (d+1))}

namespace SplitAxis

open Shape
variable {a u x : ℂ} {g : Fin d → ℂ}

def line (L : Finset ℂ) (ha : a≠0) (m : ℕ) : AddSubgroup ℤ where
  carrier := {z | ∃ x∈generated L,x^m=a^z}
  zero_mem' := ⟨1,one_mem _,by simp⟩
  add_mem' := by
    rintro b c ⟨x,hx,he⟩ ⟨y,hy,hf⟩
    exact ⟨x*y,mul_mem hx hy,by rw [mul_pow,he,hf,zpow_add₀ ha]⟩
  neg_mem' := by
    rintro b ⟨x,hx,he⟩
    exact ⟨x⁻¹,Toric.Basis.inv_mem hx,by rw [inv_pow,he,zpow_neg]⟩

theorem generator (ha : a≠0) (hg : a∈generated L) (hm : 0<m) :
    ∃ j : ℕ,0<j ∧ j∣m ∧ AddSubgroup.zmultiples (j:ℤ) = line L ha m := by
  let H := line L ha m
  have hmem : (m:ℤ)∈H := ⟨a,hg,by rw [zpow_natCast]⟩
  obtain ⟨t,ht⟩ := (H.isAddCyclic_iff_exists_zmultiples_eq).mp H.isAddCyclic
  have he := (Int.zmultiples_natAbs t).trans ht
  have hd : (↑t.natAbs:ℤ)∣(m:ℤ) := Int.mem_zmultiples_iff.mp (he ▸ hmem)
  have hd' : t.natAbs∣m := by exact_mod_cast hd
  exact ⟨t.natAbs,Nat.pos_of_dvd_of_pos hd' hm,hd',he⟩

theorem vertical (ha : a≠0) (hg : a∈generated L) (hi : Infinite a)
    (halg : IsAlgebraic ℚ a) (hm : 0<m) :
    ∃ u∈generated L,u≠0 ∧ Infinite u ∧ IsAlgebraic ℚ u ∧
      (∃ j : ℕ,0<j ∧ j∣m ∧ u^m=a^j) ∧
      ∀ x∈generated L,∀ z : ℤ,x^m=a^z → ∃ t : ℤ,x^m=(u^t)^m := by
  obtain ⟨j,hj,hd,he⟩ := generator ha hg hm
  have hj' : (j:ℤ)∈line L ha m := by rw [←he];exact Int.mem_zmultiples_iff.mpr dvd_rfl
  obtain ⟨u,hu,heq⟩ := hj'
  rw [zpow_natCast] at heq
  refine ⟨u,hu,?_,?_,IsAlgebraic.of_pow hm (heq.symm ▸ halg.pow j),⟨j,hj,hd,heq⟩,?_⟩
  · intro h₀
    rw [h₀,zero_pow hm.ne'] at heq
    exact pow_ne_zero _ ha heq.symm
  · intro n hn ht
    apply hi (j*n) (Nat.mul_pos hj hn)
    rw [pow_mul,←heq,pow_right_comm,ht,one_pow]
  intro x hx z hz
  have hv : z∈line L ha m := ⟨x,hx,hz⟩
  obtain ⟨t,rfl⟩ := Int.mem_zmultiples_iff.mp (he ▸ hv)
  refine ⟨t,?_⟩
  rw [hz,zpow_mul,zpow_natCast,←heq,←zpow_natCast,←zpow_natCast,←zpow_mul,←zpow_mul,mul_comm]

end SplitAxis

end Mixed

end ComplexGap

end Directions.Critical
