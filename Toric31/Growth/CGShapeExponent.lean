/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Growth.CGShapeTorsion

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A common exponent for torsion in any finitely generated scalar monoid. -/

namespace ComplexGap

namespace Shape

open Wulff
open scoped Topology

open Khovanskii

def torsion (x : ℂ) := ∃ n : ℕ,0<n ∧ x^n=1

variable {d : ℕ} {x y : ℂ} {n : ℕ}

theorem torsion.mul (hx : torsion x) (hy : torsion y) : torsion (x*y) := by
  obtain ⟨m,hm,hx⟩ := hx
  obtain ⟨n,hn,hy⟩ := hy
  refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
  rw [mul_pow,pow_mul,hx,one_pow,mul_comm m,pow_mul,hy,one_pow,one_mul]

theorem torsion.cancel (hx : x^n=1) (hn : 0<n) (hy : torsion (x*y)) : torsion y := by
  obtain ⟨m,hm,h⟩ := hy
  refine ⟨n*m,Nat.mul_pos hn hm,?_⟩
  have he : (x*y)^(n*m)=1 := by rw [mul_comm n,pow_mul,h,one_pow]
  rwa [mul_pow,pow_mul,hx,one_pow,one_mul] at he

theorem uniform_exp {G : Type*} (u : G → ℂ) (E : Finset G) (h : ∀ a∈E,torsion (u a)) :
    ∃ n : ℕ,0<n ∧ ∀ a∈E,(u a)^n=1 := by
  induction E using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert a E _ ih =>
    obtain ⟨m,hm,hx⟩ := h a (mem_insert_self ..)
    obtain ⟨n,hn,hy⟩ := ih (fun b hb => h b (mem_insert_of_mem hb))
    refine ⟨m*n,Nat.mul_pos hm hn,fun b hb => ?_⟩
    rcases mem_insert.mp hb with rfl|h
    · rw [pow_mul,hx,one_pow]
    rw [mul_comm m,pow_mul,hy b h,one_pow]

theorem mon_exponent (p : Fin (d+1) → ℂ) :
    ∃ n : ℕ,0<n ∧ ∀ a : TaperD.Word d,torsion (mon p a) → mon p a ^ n=1 := by
  let B := {a : TaperD.Word d | a≠0 ∧ torsion (mon p a)}
  let C := {a : TaperD.Word d | Minimal (·∈B) a}
  have hp : B.IsPWO := Set.isPWO_of_wellQuasiOrderedLE _
  have hc : C.Finite := by
    apply IsAntichain.finite_of_partiallyWellOrderedOn (r:=(·≤·)) _
      (Set.isPWO_of_wellQuasiOrderedLE C)
    intro a ha b hb hne hab
    exact hne (le_antisymm hab (hb.2 ha.1 hab))
  obtain ⟨n,hn,he⟩ := uniform_exp (mon p) hc.toFinset
    (fun a ha => (show a∈C from hc.mem_toFinset.mp ha).1.2)
  refine ⟨n,hn,?_⟩
  suffices h : ∀ k : ℕ, ∀ a : TaperD.Word d, Khovanskii.weight a=k → torsion (mon p a) → mon p a ^ n=1 from
    fun a => h _ a rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a ha ht
    by_cases hz : a=0
    · simp [hz,mon]
    obtain ⟨b,hb,hc'⟩ := hp.exists_le_minimal (show a∈B from ⟨hz,ht⟩)
    have hp : mon p b ^ n=1 := he b (hc.mem_toFinset.mpr hc')
    have hw : 0<Khovanskii.weight b := by
      by_contra! h
      apply hc'.1.1
      funext i
      exact Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h)
    let c := a-b
    have heq : b+c=a := by
      funext i
      exact Nat.add_sub_of_le (hb i)
    have hlt : Khovanskii.weight c<k := by
      rw [←ha,←heq,weight_add]
      exact Nat.lt_add_of_pos_left hw
    rw [←heq,mon_add] at ht ⊢
    rw [mul_pow,hp,ih _ hlt c rfl (torsion.cancel hp hn ht),one_mul]

end Shape

end ComplexGap

end Directions.Critical
