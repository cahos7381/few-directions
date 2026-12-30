module

public import Addenda.Configurations.SmallOrderEncode

/-!
# The gcd and mobility flag of a single finite signature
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

abbrev present (n N M : ℕ) (A : Finset ℕ) :=
  ∃ B∈indices n M,matchesAt n N M A B

def denomList (n N : ℕ) (A : Finset ℕ) :=
  (range (secondCost n+1)).filter fun M => present n N M A

def divisor (n N : ℕ) (A : Finset ℕ) := (denomList n N A).gcd id

abbrev change (n N : ℕ) (A : Finset ℕ) :=
  ∃ M∈range (secondCost n+1),∃ B∈indices n M,
    matchesAt n N M A B ∧ distinctAt n N M A B

variable [NeZero n]

theorem grid_of_match (ha : A∈indices n N) (hb : B∈indices n M) (h : matchesAt n N M A B) :
    ∃ u,onGrid 0 (frac n N A) M u ∧ frac n M B=fractions M u := by
  obtain ⟨u,hu,he⟩ := fraction_grid hb
  exact ⟨u,⟨hu.1,hu.2.1,compose_eq ((signature ha hb).mp h) hu.2.2⟩,he⟩

theorem present_iff (ha : A∈indices n N) : present n N M A ↔ M∈AngleSieve.support 0 (frac n N A) := by
  constructor
  · rintro ⟨B,hb,h⟩
    obtain ⟨u,hu,_⟩ := grid_of_match ha hb h
    exact ⟨u,hu⟩
  rintro ⟨u,hu⟩
  obtain ⟨B,hb,he⟩ := canonical ha hu
  exact ⟨B,hb,(signature ha hb).mpr (by rw [he];exact hu.2.2)⟩

theorem denom_eq (ha : A∈indices n N) :
    denomList n N A=boundedGrids 0 (frac n N A) := by
  ext M
  simp only [denomList,mem_filter,mem_range,Nat.lt_succ_iff,present_iff ha,mem_bounded,Fintype.card_fin]

theorem divisor_eq (ha : A∈indices n N) : divisor n N A=period 0 (frac n N A) := by
  rw [divisor,period,denom_eq ha]

theorem change_iff (ha : A∈indices n N) (hn : N≤ceilingSize n) :
    change n N A ↔ mobile 0 (frac n N A) := by
  constructor
  · rintro ⟨M,_,B,hb,hh,hd⟩
    exact ⟨_,frac_normal hb,(signature ha hb).mp hh,((separate ha hb).mp hd).symm⟩
  intro h
  obtain ⟨u,hu,he⟩ := fraction_grid ha
  obtain ⟨M,hm,v,hv,ht⟩ := h.second (frac_normal ha) hu
  obtain ⟨B,hb,hw⟩ := canonical ha hv
  rw [Fintype.card_fin] at hm
  refine ⟨N+M,mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.add_le_add hn hm)),B,hb,
    (signature ha hb).mpr ?_,(separate ha hb).mpr ?_⟩
  · rw [hw];exact hv.2.2
  rw [he,hw];exact ht.symm

end Turn.SmallOrders

end Directions
