module

public import Addenda.Configurations.SmallOrderCover

/-!
# Collecting period generators using only small integer grids
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.SmallOrders

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay AngleSieve Turn.Copy Turn.Ranging Turn.Frequency
variable {n m i j k l h N J M d b r : ℕ} {A B C : Finset ℕ} {P Q : Finset ℂ}
  {F : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
  {ι κ : Type} {a : ι} {c : κ} {f g : ι → ℝ} {y : κ → ℝ}
  {z w : ι → ℤ} {v : κ → ℤ} {e : ι ≃ κ}
variable {p q : Fin n} {x : Fin n → ℝ} {u : Fin n → ℤ}

def liveSets (n m k N : ℕ) :=
  (indices n N).filter (fun A => eligible m k N A ∧ change n N A)

def divisors (n m k : ℕ) :=
  (range (ceilingSize n+1)).biUnion fun N => (liveSets n m k N).image (divisor n N)

def basicSteps (n m k : ℕ) :=
  (divisors n m k).filter fun d => ∀ e∈divisors n m k,e∣d → e=d

def smallCycle (n m k : ℕ) := (basicSteps n m k).lcm id

def unbounded (n m k : ℕ) := decide ((divisors n m k).Nonempty)

theorem mem_divisors :
    d∈divisors n m k ↔ ∃ N≤ceilingSize n,∃ A∈indices n N,
        eligible m k N A ∧ change n N A ∧ divisor n N A=d := by
  simp only [divisors,liveSets,mem_biUnion,mem_image,mem_filter,mem_range,Nat.lt_succ_iff,and_assoc]

theorem divisor_test (hn : 5≤n) (hd : d∈divisors n m k) :
    d∈tests n {J | Realized n m k J} := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨N,hN,A,ha,he,hv,rfl⟩ := mem_divisors.mp hd
  rw [divisor_eq ha,mem_tests (data_pattern hn) (by omega)]
  have hf := frac_normal ha
  have hl := period_le hf
  rw [Fintype.card_fin] at hl
  refine ⟨period_pos _ _,hl,fun M hm hu => ?_⟩
  exact eligible_spectrum hn ha he
    ((large hf ((change_iff ha hN).mp hv) (by rwa [Fintype.card_fin])).mpr hu)

theorem divisor_hit (hn : 5≤n) (hr : Realized n m k J) (hl : tinyCost n<J) :
    ∃ d∈divisors n m k,d∣J := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨N,hN,A,ha,he,hj⟩ := cover hn hr
  have hv := mobile_of_large (frac_normal ha) hj (by rwa [Fintype.card_fin])
  exact ⟨_,mem_divisors.mpr ⟨N,hN,A,ha,he,(change_iff ha hN).mpr hv,rfl⟩,
    by rw [divisor_eq ha];exact spectrum_dvd hj⟩

end Turn.SmallOrders

end Directions
