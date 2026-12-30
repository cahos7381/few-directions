module

public import Addenda.Limits.TraceOrderSweep

/-!
# Integer tests for infinitude and for the complete minimal period of vacancy data
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Frequency

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay AngleSieve Turn.Copy Turn.Ranging
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
  {n m i j k l h N J M : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
  {R : Finset ℂ → Prop} {ι : Type} {a : ι} {f : ι → ℝ}
variable {B : Set ℕ} {d e b r : ℕ}
open Cardinal

def checkInfinite (n m k : ℕ) : Bool :=
  (List.range (escapeBound n (tinyCost n)+1)).any (fun N =>
    decide (tinyCost n<N) && Residue.checkOrder n m k N)

def checkSteps (n m k : ℕ) :=
  (Icc 1 (tinyCost n)).filter fun d => Residue.checkOrder n m k (d*probe n)=true

def checkBasic (n m k : ℕ) :=
  (checkSteps n m k).filter fun d => ∀ e∈checkSteps n m k,e∣d → e=d

def checkCycle (n m k : ℕ) := (checkBasic n m k).lcm id

theorem data_pattern (hn : 5≤n) : patterned n {N | Realized n m k N} := by
  rw [←data_orders]
  exact class_pattern (gap_stable ..) hn

theorem check_infinite (hn : 5≤n) :
    checkInfinite n m k=true ↔ {N | Realized n m k N}.Infinite := by
  rw [←data_orders,infinite_orders (gap_stable ..) hn,wide_iff (gap_stable ..) hn,data_orders]
  simp only [checkInfinite,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,Bool.and_eq_true,
    decide_eq_true_eq,Residue.test_order hn,seen,Set.mem_ofPred_eq]
  exact exists_congr fun _ => by tauto

theorem check_steps (hn : 5≤n) :
    checkSteps n m k=tests n {N | Realized n m k N} := by
  ext d
  simp only [checkSteps,tests,mem_filter,Residue.test_order hn,Set.mem_ofPred_eq]

theorem check_basic (hn : 5≤n) :
    checkBasic n m k=basic n {N | Realized n m k N} := by
  ext d
  simp only [checkBasic,basic,mem_filter,check_steps hn]

theorem check_cycle (hn : 5≤n) :
    recurs {N | Realized n m k N} h ↔ checkCycle n m k∣h := by
  rw [least_cycle (data_pattern hn) (by omega)]
  simp only [checkCycle,cycleSize,check_basic hn]

theorem check_period_pos (hn : 5≤n) : 0<checkCycle n m k := by
  simp only [checkCycle,check_basic hn]
  exact cycle_pos _ _

theorem check_profile (hn : 5≤n) (hl : primitiveBound n≤N) :
    Realized n m k N ↔ ∃ d∈checkBasic n m k,d∣N := by
  rw [check_basic hn]
  exact basic_union (data_pattern hn) (by omega) hl

end Turn.Frequency

end Directions
