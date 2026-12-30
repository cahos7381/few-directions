/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapMarksTotals

/-!
# Marked pairs for general-position traces in an arbitrary point set
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.CapMarks


open Complex Grid Corners Views Views.Spread Observers Wiring Wiring.Sectors
variable {P X : Finset ℂ} {B k t r A C : ℕ} {p q : ℂ}

/-- Only the trace itself needs to be in general position. -/
def gpBright (P : Finset ℂ) (k t : ℕ) := (bright P k t).filter General

theorem mem_gpBright :
    X ∈ gpBright P k t ↔ Full P X ∧ General X ∧ t ≤ (picked P X k).card := by
  rw [gpBright,mem_filter,in_bright]
  tauto

def gpTagged (P : Finset ℂ) (k t : ℕ) :=
  (gpBright P k t).biUnion fun X => marks P X k ×ˢ marks P X k

theorem mem_gpTagged :
    (p,q) ∈ gpTagged P k t ↔ ∃ X, Full P X ∧ General X ∧ t ≤ (picked P X k).card ∧
      p ∈ marks P X k ∧ q ∈ marks P X k := by
  simp only [gpTagged,mem_biUnion,mem_gpBright,mem_product,and_assoc]

def gpScore (P : Finset ℂ) (k t : ℕ) := ∑ X ∈ gpBright P k t, (marks P X k).card^2

theorem gpTagged_le (P : Finset ℂ) (k t : ℕ) :
    (gpTagged P k t).card ≤ gpScore P k t := by
  simpa only [gpTagged,gpScore,card_product,sq] using
    card_biUnion_le (s:=gpBright P k t) (t:=fun X => marks P X k ×ˢ marks P X k)

theorem gp_split (P : Finset ℂ) (hk : 0 < k) (t : ℕ) :
    gpScore P k t ≤ 16*k^2*t^2*(gpBright P k t).card + gpScore P k (2*t) := by
  have hh (X) (_ : X ∈ gpBright P k t) :
      (marks P X k).card ^ 2 ≤ 16*k^2*t^2 +
      if 2*t ≤ (picked P X k).card then (marks P X k).card^2 else 0 := by
    split
    · exact Nat.le_add_left ..
    next he =>
      have hh := (marks_le P X hk).trans (Nat.mul_le_mul_left _ (le_of_not_ge he))
      exact (Nat.pow_le_pow_left hh 2).trans_eq (by ring)
  apply (sum_le_sum hh).trans_eq
  have he : (gpBright P k t).filter (fun X => 2*t ≤ (picked P X k).card) =
      gpBright P k (2*t) := by
    ext X
    simp only [mem_filter,mem_gpBright]
    exact ⟨fun ⟨⟨h,hg,_⟩,h'⟩ => ⟨h,hg,h'⟩,fun ⟨h,hg,h'⟩ => ⟨⟨h,hg,by omega⟩,h'⟩⟩
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm,←sum_filter,he,gpScore]

theorem gp_incidence (ht : 36*P.card ≤ t^2) (k : ℕ) :
    8*totalHits (gpBright P k t) ≤ 9*P.card := by
  let F := gpBright P k t
  have hh (X) (hx : X∈F) := mem_gpBright.mp hx
  have he := intersections (F:=F) (fun X hx => (hh X hx).2.1) (fun X hx => (hh X hx).1)
  have ht' : t*F.card≤totalHits F := by
    rw [mul_comm,←smul_eq_mul,←sum_const]
    exact sum_le_sum fun X hx => (hh _ hx).2.2.trans (picked_le P X k)
  have hp := Nat.pow_le_pow_left ht' 2
  rw [mul_pow] at hp
  have hf := (Nat.mul_le_mul_right (F.card^2) ht).trans hp
  change 8*totalHits F ≤ 9*P.card
  by_cases hz : totalHits F=0
  · simp [hz]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hz)
  linarith only [hf,he]

end Directions.BandGap.Lift.CapMarks
