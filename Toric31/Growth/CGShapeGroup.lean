/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Growth.CGShapeReps

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A common denominator for a finite subset of the multiplier group. -/

namespace ComplexGap

namespace Shape

open Wulff
open scoped Topology

open scoped Pointwise

variable {L E : Finset ℂ} {x : ℂ} {f : ℕ}

def generated (L : Finset ℂ) : Submonoid ℂ :=
  Submonoid.closure ((L:Set ℂ) ∪ (L:Set ℂ)⁻¹)

theorem denominator (hL : ∀ z∈L,z≠0) (hx : x∈generated L) :
    ∃ n : ℕ, ∃ a∈(insert 1 L)^n,a≠0 ∧ a*x∈(insert 1 L)^n := by
  induction hx using Submonoid.closure_induction with
  | mem x h =>
    rcases h with h|h
    · refine ⟨1,1,?_,one_ne_zero,?_⟩
      · rw [pow_one];exact mem_insert_self ..
      rw [pow_one,one_mul]
      exact mem_insert_of_mem h
    have hh : x⁻¹∈L := Set.mem_inv.mp h
    have hn : x≠0 := fun h => hL _ hh (by rw [h,inv_zero])
    refine ⟨1,x⁻¹,?_,inv_ne_zero hn,?_⟩
    · rw [pow_one];exact mem_insert_of_mem hh
    rw [pow_one,inv_mul_cancel₀ hn]
    exact mem_insert_self ..
  | one =>
    exact ⟨0,1,one_mem_pow (mem_insert_self ..),one_ne_zero,by
      rw [mul_one];exact one_mem_pow (mem_insert_self ..)⟩
  | mul x y _ _ ha hb =>
    obtain ⟨n,a,ha,ha',hx⟩ := ha
    obtain ⟨m,b,hb,hb',hy⟩ := hb
    refine ⟨n+m,a*b,?_,mul_ne_zero ha' hb',?_⟩
    · rw [pow_add]
      exact mul_mem_mul ha hb
    rw [pow_add,mul_mul_mul_comm a b x y]
    exact mul_mem_mul hx hy

theorem uniform_denominator (hL : ∀ z∈L,z≠0) (hE : ∀ z∈E,z∈generated L) :
    ∃ n : ℕ, ∃ a∈(insert 1 L)^n,a≠0 ∧ ∀ z∈E,a*z∈(insert 1 L)^n := by
  induction E using Finset.induction_on with
  | empty => exact ⟨0,1,one_mem_pow (mem_insert_self ..),one_ne_zero,by simp⟩
  | @insert x E _ ih =>
    obtain ⟨n,a,ha,ha',hx⟩ := denominator hL (hE x (mem_insert_self ..))
    obtain ⟨m,b,hb,hb',he⟩ := ih (fun z hz => hE z (mem_insert_of_mem hz))
    refine ⟨n+m,a*b,?_,mul_ne_zero ha' hb',?_⟩
    · rw [pow_add]
      exact mul_mem_mul ha hb
    intro z hz
    rw [pow_add]
    rcases mem_insert.mp hz with rfl|h
    · rw [mul_right_comm];exact mul_mem_mul hx hb
    rw [mul_assoc];exact mul_mem_mul ha (he z h)

theorem all_phases (hf : 0<f) (hp : IsPrimitiveRoot x f) (hx : x∈generated L) :
    ∀ y : ℂ,y^f=1 → y∈generated L := by
  have : NeZero f := ⟨hf.ne'⟩
  intro y hy
  obtain ⟨i,_,rfl⟩ := hp.eq_pow_of_pow_eq_one hy
  exact (generated L).pow_mem hx i

theorem from_phases (hf : 0<f) (hL : ∀ z∈L,z≠0)
    (ht : ∀ y : ℂ,y^f=1 → y∈generated L)
    (D : ℕ) (q : Fin D → ℂˣ) (hq : values q=L) : Nonempty (Cover q (f.totient/f)) := by
  obtain ⟨m,a,_,ha,hm⟩ := uniform_denominator hL (E:=phases f)
    (fun z hz => ht z ((phase_iff hf).mp hz))
  apply phase_cover hf (m:=m) ha
  intro z hz
  rw [levels_eq,hq]
  exact hm z hz

end Shape

end ComplexGap

end Directions.Critical
