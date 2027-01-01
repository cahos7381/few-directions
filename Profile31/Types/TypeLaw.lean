/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Types.TypeBase
public import Profile31.Specialization.LCExistence

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace GrowthTypes

/-! Two families of scales, one with an iterated logarithm.
Constants are independent of the baseline size. -/

open Real
variable {d k n : ℕ} {q : Fin d → ℂ} {u : ℂ} {T : Finset Point} {p z : Point}

def W (k : ℕ) := 1+log (1+k:ℝ)
def factor (b : Bool) (k : ℕ) := if b then 1+log (W k) else 1

structure Law (T : Finset Point) (r : ℕ) (b : Bool) : Prop where
  positive : 1≤r
  lower : ∃ c : ℝ, 0<c ∧ ∀ A : Finset ℂ, 2≤A.card →
    c*(A.card:ℝ)^r*factor b A.card ≤ (excess A T:ℝ)^r*W A.card
  upper : ∃ C : ℝ, 0<C ∧ ∀ k : ℕ, 2≤k →
    ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
      (excess A T:ℝ)^r*W k ≤ C*(k:ℝ)^r*factor b k

def MixedLower (T : Finset Point) (d : ℕ) :=
    ∃ c : ℝ, 0<c ∧ ∀ A : Finset ℂ, 2≤A.card →
      c*(A.card:ℝ)^(d+1) ≤ (excess A T:ℝ)^(d+1)*W A.card

theorem Data.pure_law (h : Data T p q) (ht : Admissible T) (hs : Pure T p q) :
    Law T d true := by
  have hd := h.pos ht hs
  obtain ⟨g,hg,hu⟩ := h.laurent ht hs
  obtain ⟨c,hc,hl⟩ := independent_lower d hd
  exact ⟨hd,⟨c,hc,hl q ht.external ht.triangle h.independent
    (fun i => ⟨p,h.anchor,h.realized i⟩)⟩,laurent_upper ht.external h.anchor hd g hg hu⟩

theorem Data.mixed_law (h : Data T p q) (ht : Admissible T) (hl : MixedLower T d) :
    Law T (d+1) false := by
  obtain ⟨c,hc,hl⟩ := hl
  obtain ⟨C,hC,hu⟩ := field_upper ht.external h.anchor q h.spanning
  refine ⟨by omega,⟨c,hc,fun A ha => ?_⟩,C,hC,fun k hk => ?_⟩
  · simpa [factor] using hl A ha
  simpa [factor,W] using hu k hk

theorem Data.number (h : Data T p q) (ht : Admissible T) (hu : u∈heightGroup T)
    (hs : ¬ Tied q u) (a : ℤ) (ha : a≠0) (b : Fin d → ℤ)
    (hl : IsAlgebraic ℚ (u^a*∏ i, q i^b i)) : MixedLower T d := by
  apply mixed_rank_lower ht.external ht.triangle q h.independent h.member _
    (nontorsion (h.nonzero ht) hs a ha b) hl
  exact (heightGroup T).mul_mem (heightGroup_zpow hu a)
    ((heightGroup T).prod_mem fun i _ => heightGroup_zpow (h.member i) (b i))

theorem Data.branch (h : Data T p q) (ht : Admissible T) (hu : u∈heightGroup T)
    (a : ℤ) (ha : a≠0) (b : Fin d → ℤ) (η : ℂ) (hη : ‖η‖=1)
    (hb : PowerBranch q u a b η) : MixedLower T d :=
  power_branch_lower ht.external ht.triangle q h.member hu hb ha hη

end GrowthTypes

end ComplexGap

end Directions.Critical
