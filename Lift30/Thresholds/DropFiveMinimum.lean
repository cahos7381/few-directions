/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropFive
/-!
# The minimum degree through 2n−5
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Literal

def AllowedFive (n M t : ℕ) : Prop :=
  Allowed n M t ∨ (2*n ≤ M+6 ∧ Even n ∧ t=n-2)

def OptimalFive (n M d : ℕ) : Prop :=
  ∃ t, AllowedFive n M t ∧ 2*d=t.totient ∧
    ∀ u, AllowedFive n M u → t.totient ≤ u.totient

variable {n m M t d : ℕ} {K : IntermediateField ℚ ℝ}

theorem AllowedFive.minimum (hn : n ≤ M) :
    ∃ t, AllowedFive n M t ∧ ∀ u, AllowedFive n M u → t.totient ≤ u.totient := by
  let S := (range (M+1)).filter (AllowedFive n M)
  have hs : S.Nonempty := ⟨n,mem_filter.mpr
    ⟨mem_range.mpr (by omega),.inl ⟨1,by decide,by omega,by omega⟩⟩⟩
  obtain ⟨t,ht,hu⟩ := exists_min_image S Nat.totient hs
  refine ⟨t,(mem_filter.mp ht).2,fun u h => hu u (mem_filter.mpr ⟨mem_range.mpr ?_,h⟩)⟩
  rcases h with ha|⟨_,_,he⟩
  · have := ha.bounds;omega
  omega

theorem AllowedFive.attain (hw : AllowedFive n M t) (hn : 9 ≤ n) (hm : M+5 ≤ 2*n) :
    HasBudget FieldCount n M (t.totient/2) ∧ 2*(t.totient/2)=t.totient := by
  have ht : 4 ≤ t := by
    rcases hw with ha|⟨_,_,he⟩
    · have := ha.bounds;omega
    omega
  obtain ⟨K,hK,ha,hd⟩ := least_trace_field ht
  refine ⟨⟨K,hK,by omega,?_⟩,by omega⟩
  rcases hw with ⟨j,hj,hu,hb⟩|⟨hb,he,rfl⟩
  · refine ⟨_,hb,SpectrumTest.field (.inl ⟨j,t,hj,ha,hu,?_⟩) (by omega)⟩
    rw [Nat.sub_mul,one_mul,mul_assoc]
    have := Nat.le_mul_of_pos_left t hj
    omega
  exact ⟨2*n-6,by omega,twin_field hn (by omega) he ha⟩

theorem SpectrumFive.possible [FiniteDimensional ℚ K] (hs : SpectrumFive K n m)
    (hl : m ≤ M) : ∃ t, AllowedFive n M t ∧ t.totient ≤ 2*Module.finrank ℚ K := by
  rcases hs with h|⟨h₁,h₂,ht,w,hw,ha⟩
  · obtain ⟨t,ht,hd⟩ := Stair.possible h hl
    exact ⟨t,.inl ht,hd⟩
  exact ⟨n-2,.inr ⟨by omega,h₂,rfl⟩,
    Nat.le_of_dvd (by have := Module.finrank_pos (R:=ℚ) (M:=K);omega)
      (degree_dvd K (by omega) hw ha)⟩

theorem Five.minimum (h : Five) :
    ∃ N : ℕ, ∀ n M : ℕ, N ≤ n → n ≤ M → M + 5 ≤ 2*n →
      IsLeast {d | HasBudget FieldCount n M d} (degree n M) ∧
      IsLeast {d | HasBudget FrameCount n M d} (degree n M) ∧
      OptimalFive n M (degree n M) := by
  obtain ⟨N,hN⟩ := h.spectrum
  refine ⟨max N 9,?_⟩
  intro n M hn hM hm
  obtain ⟨t,ht,hmin⟩ := AllowedFive.minimum hM
  obtain ⟨hw,hφ⟩ := ht.attain (by omega) hm
  have hl : IsLeast {d | HasBudget FrameCount n M d} (t.totient/2) := by
    refine ⟨hw.frame,?_⟩
    rintro d ⟨K,hK,rfl,m,hm',hc⟩
    obtain ⟨u,hu,hd⟩ := ((hN n m (by omega) (by omega) K).1.mp hc).possible hm'
    have := (hmin u hu).trans hd
    omega
  have hf : IsLeast {d | HasBudget FieldCount n M d} (t.totient/2) :=
    ⟨hw,fun _ h => hl.2 (HasBudget.frame h)⟩
  rw [degree,hf.csInf_eq]
  exact ⟨hf,hl,t,ht,hφ,hmin⟩

end Directions.BandGap.Lift.Drop
