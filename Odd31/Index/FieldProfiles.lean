/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.FieldRadicals

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace FieldCosts

/-! All sixteen field profiles and their exact costs. -/

open IntermediateField Module ShortAsym
variable {K : RealField}

/-- The first three entries record √5, √2 and √3, in order of decreasing
multiplicity. The last records the real root of X³-X²-1. -/
structure Profile where
  five : Bool
  two : Bool
  three : Bool
  cubic : Bool
  deriving DecidableEq, Repr

def profile (K : RealField) : Profile :=
  ⟨decide (rad 5 ∈ K),decide (rad 2 ∈ K),decide (rad 3 ∈ K),decide (h ∈ K)⟩

def base : Bool → Bool → Bool → RealField
  | false, false, false => ⊥
  | true, false, false => one 5
  | false, true, false => one 2
  | false, false, true => one 3
  | true, true, false => two 5 2
  | true, false, true => two 5 3
  | false, true, true => two 2 3
  | true, true, true => three

def expense (a b c : Bool) : ℕ := (if a then 2 else 1)*(if b then 2 else 1)*(if c then 2 else 1)

def Profile.field (p : Profile) : RealField :=
  let L := base p.five p.two p.three
  if p.cubic then step L h else L

def Profile.degree (p : Profile) : ℕ :=
  expense p.five p.two p.three * (if p.cubic then 3 else 1)

def Profile.score (p : Profile) : ℕ :=
  75 + (if p.two then 18 else 0) + (if p.three then 2 else 0) +
    (if p.five then 21 else 0) + (if p.cubic then 1 else 0)

def Profile.covered (p q : Profile) : Prop :=
  (p.five → q.five) ∧ (p.two → q.two) ∧ (p.three → q.three) ∧ (p.cubic → q.cubic)

theorem base_degree (a b c : Bool) : finrank ℚ (base a b c) = expense a b c := by
  cases a <;> cases b <;> cases c <;> simp only [base,expense]
  · exact IntermediateField.finrank_bot
  · exact one_degree (by decide +kernel)
  · exact one_degree (by decide +kernel)
  · exact two_degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_degree (by decide +kernel)
  · exact two_degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact three_degree

theorem base_le (a b c : Bool) : base a b c ≤ K ↔
    (a → rad 5 ∈ K) ∧ (b → rad 2 ∈ K) ∧ (c → rad 3 ∈ K) := by
  cases a <;> cases b <;> cases c <;> simp [base,one_le,two_le,three_le]

theorem Profile.field_le (p : Profile) : p.field ≤ K ↔ p.covered (profile K) := by
  obtain ⟨a,b,c,d⟩ := p
  cases d <;> simp [field,step_le,base_le,covered,profile,and_assoc]

theorem Profile.field_degree (p : Profile) : finrank ℚ p.field = p.degree := by
  obtain ⟨a,b,c,d⟩ := p
  have hn : h ∉ base a b c := by
    intro hh
    have ht := cubic_dvd hh
    rw [base_degree] at ht
    have : ∀ x y z : Bool, ¬3 ∣ expense x y z := by decide +kernel
    exact this a b c ht
  cases d
  · exact (base_degree a b c).trans (mul_one _).symm
  exact (cubic_step hn).trans (congrArg (· * 3) (base_degree a b c))

theorem Profile.degree_pos (p : Profile) : 0 < p.degree := by
  unfold degree expense
  split_ifs <;> decide

theorem Profile.finite (p : Profile) : FiniteDimensional ℚ p.field :=
  Module.finite_of_finrank_pos (p.field_degree ▸ p.degree_pos)

theorem profile_le (K : RealField) : (profile K).field ≤ K :=
  (profile K).field_le.mpr ⟨id,id,id,id⟩

theorem degree_dvd (K : RealField) : (profile K).degree ∣ finrank ℚ K := by
  rw [←Profile.field_degree]
  exact finrank_dvd_of_le_right (profile_le K)

private theorem no_gain (p q : Profile) (hc : p.covered q) (hd : q.degree ∣ p.degree) :
    q=p := by
  have ht : ∀ a b c d u v w x : Bool,
      ((a → u) ∧ (b → v) ∧ (c → w) ∧ (d → x)) →
      (expense u v w * (if x then 3 else 1)) ∣ (expense a b c * (if d then 3 else 1)) →
      u=a ∧ v=b ∧ w=c ∧ x=d := by decide +kernel
  obtain ⟨a,b,c,d⟩ := p
  obtain ⟨u,v,w,x⟩ := q
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ht a b c d u v w x hc hd
  rfl

/-- Adjoining a chosen subset of the four parameters never supplies another one. -/
theorem Profile.realized (p : Profile) : profile p.field = p :=
  no_gain p _ (p.field_le.mp le_rfl) (p.field_degree ▸ degree_dvd p.field)

theorem score_eq (K : RealField) :
    (sporadicClasses (HasCoordinates K)).ncard = (profile K).score := by
  rw [sporadic_coordinate_count]
  simp [Profile.score,profile,rad]

theorem Profile.count (p : Profile) :
    (sporadicClasses (HasCoordinates p.field)).ncard = p.score := by
  rw [score_eq,p.realized]

end FieldCosts

end Directions.Critical
