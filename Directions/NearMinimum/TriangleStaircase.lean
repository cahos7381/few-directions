module

public import Directions.NearMinimum.GapRowsLower

/-!
# The exact capacity for every record budget between successive multiples
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Views.Spread CompleteViews
open scoped Classical

variable {n D k K : ℕ}

/-- The exact maximum in the three budgets immediately below the next multiple. -/
theorem complete_triangle_final_three (hD : 2≤D) (hk : 1≤k) (hl : k≤3)
    (hn : gapThreshold D < n) :
    IsGreatest (feasibleRows n (D*n-k)) (topRows n D k) := by
  have h := (max_lt_iff.mp hn).2
  refine ⟨Library.three_lower (by omega) hD (by omega) hk hl,?_⟩
  rintro r ⟨P,I,T,hp,cfg,hi,hc⟩
  have hh := Nat.le_mul_of_pos_left n (by omega : 0<D)
  subst n r
  apply three_upper cfg hD hk hl hn
  change (data P I T).card ≤ _ at hc
  omega

/-- Value on the closed interval from (D-1)n to Dn. -/
def triangleStep (n D K : ℕ) :=
  if K=D*n then D*n
  else if K+4 ≤ D*n then (D-1)*n
  else topRows n D (D*n-K)

theorem complete_triangle_staircase (hD : 2≤D) (hn : gapThreshold D < n)
    (hl : (D-1)*n ≤ K) (hu : K ≤ D*n) :
    IsGreatest (feasibleRows n K) (triangleStep n D K) := by
  unfold triangleStep
  split
  next he =>
    subst K
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
    constructor
    · obtain ⟨I,T,cfg,hi,hc⟩ := OrbitTable.attain (by omega : 7≤n) (by omega : D+2≤n)
      exact ⟨_,I,T,card_roots (by omega),cfg,hi,hc.le⟩
    rintro r ⟨P,I,T,hp,cfg,hi,hc⟩
    subst n r
    exact cfg.capacity (by omega : 0<D) h₁ hc
  split
  next he => exact complete_triangle_plateau hD hn hl he
  have hs := complete_triangle_final_three hD (by omega : 1≤D*n-K) (by omega) hn
  rwa [Nat.sub_sub_self hu] at hs

def triangleMax (n K : ℕ) := triangleStep n (K/n+1) K

/-- Every linear budget at or above one record per point, with a uniform threshold. -/
theorem complete_triangle_linear (D : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ K, n ≤ K → K ≤ D*n →
      IsGreatest (feasibleRows n K) (triangleMax n K) := by
  refine ⟨(∑ d ∈ range (D+2),gapThreshold d)+1,?_⟩
  intro n hn K hl hu
  have hp : 0<n := by omega
  have hd : 1 ≤ K/n := by rw [Nat.le_div_iff_mul_le hp,one_mul];exact hl
  have hh := Nat.div_le_of_le_mul (hu.trans_eq (mul_comm _ _))
  have ht := single_le_sum (f:=gapThreshold) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (by omega : K/n+1<D+2))
  apply complete_triangle_staircase (by omega : 2 ≤ K/n+1) (by omega)
  · rw [Nat.add_sub_cancel];exact Nat.div_mul_le_self ..
  exact (Nat.lt_mul_div_succ K hp).le.trans_eq (mul_comm ..)

end Directions
