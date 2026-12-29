module

public import Directions.FieldArithmetic
public import Directions.Classification.Escape28
public import Directions.Staircase.Stair28Reduction

/-!
# Every layer count contributes one interval of candidate periods
-/

@[expose] public section
noncomputable section

open Finset Complex Filter
open scoped Topology Classical

namespace Directions
open Arithmetic Literal Wiring.Sectors
namespace Arithmetic.Stair

variable {P V : Finset ℂ} {K : IntermediateField ℚ ℝ} {n m M k t h q d : ℕ}

/-- The order h can be used for k parallel copies of a regular h-gon. -/
def Allowed (n M h : ℕ) : Prop := ∃ k : ℕ, 0 < k ∧ n ≤ k*h ∧ (2*k-1)*h ≤ M

theorem Allowed.bounds (ha : Allowed n M h) : 2*n ≤ M+h ∧ h ≤ M := by
  obtain ⟨k,hk,hh,hc⟩ := ha
  have hu := Nat.mul_le_mul_right h hk
  rw [Nat.sub_mul,one_mul,mul_assoc] at hc
  omega

theorem minimum (hn : n ≤ M) : ∃ h, Allowed n M h ∧
    ∀ t, Allowed n M t → h.totient ≤ t.totient := by
  let S := (range (M+1)).filter (Allowed n M)
  have hs : S.Nonempty := ⟨n,mem_filter.mpr
    ⟨mem_range.mpr (by omega),1,by decide,by omega,by omega⟩⟩
  obtain ⟨h,hh,ht⟩ := exists_min_image S Nat.totient hs
  exact ⟨h,(mem_filter.mp hh).2,fun t h => ht t
    (mem_filter.mpr ⟨mem_range.mpr (by have := h.bounds;omega),h⟩)⟩

theorem replace (hp : 0 < h) :
    ∃ t, 2*h+1 ≤ t ∧ t ≤ 3*h ∧ t.totient ≤ (4*h).totient := by
  rcases Nat.even_or_odd h with ha|ha
  · refine ⟨3*h,by omega,le_rfl,?_⟩
    have hd : 2 ∣ h := even_iff_two_dvd.mp ha
    rw [show 4*h=2*(2*h) by omega,Nat.totient_mul_of_dvd (Nat.dvd_mul_right 2 h),
      Nat.totient_mul_of_dvd hd]
    by_cases ht : 3 ∣ h
    · rw [Nat.totient_mul_of_dvd ht]
      omega
    rw [Nat.totient_mul (Nat.prime_three.coprime_iff_not_dvd.mpr ht),
      show Nat.totient 3=2 by decide]
    omega
  exact replace_centre ha

theorem possible [FiniteDimensional ℚ K] (hs : SpectrumTest K n m) (hl : m ≤ M) :
    ∃ h, Allowed n M h ∧ h.totient ≤ 2*Module.finrank ℚ K := by
  have hd : ∀ j, Admissible K j → j.totient ≤ 2*Module.finrank ℚ K := by
    rintro j ⟨hj,w,hw,ht⟩
    exact Nat.le_of_dvd (by have := Module.finrank_pos (R:=ℚ) (M:=K);omega)
      (degree_dvd K (by omega) hw ht)
  rcases hs with ⟨k,h,hk,ha,hu,he⟩|⟨q,h,hf,ha⟩
  · exact ⟨h,⟨k,hk,hu,by rw [Nat.sub_mul,one_mul,mul_assoc];omega⟩,hd h ha⟩
  obtain ⟨⟨j,hj⟩,hq,ho,hu,he⟩ := hf
  have hg := hd _ ha
  have hbal : m+h=2*(q*h) := by rw [he,dir_add hq]
  have ht : q*h=2*(j*h) := by rw [hj,add_mul];omega
  have hb := Nat.mul_le_mul_right h (show 1≤j by omega)
  rw [one_mul] at hb
  rw [ht,show 2*(2*(j*h))=4*(j*h) by omega] at hg
  obtain ⟨t,ht₁,ht₂,ht₃⟩ := replace (show 0<j*h by have := ho.pos;omega)
  exact ⟨t,⟨1,by decide,by omega,by omega⟩,ht₃.trans hg⟩

theorem Allowed.attain (hw : Allowed n M h) (hn : 0 < n) (hm : M+7 ≤ 2*n) :
    HasBudget EllipseCount n M (h.totient/2) ∧ 2*(h.totient/2)=h.totient := by
  have hh := hw.bounds
  obtain ⟨K,hk,ha,hd⟩ := least_trace_field (by omega : 4 ≤ h)
  obtain ⟨k,hk',hl,hb⟩ := hw
  have ht : Offset n h (2*n-(2*k-1)*h) :=
    (offset_iff hn (by omega)).mpr ⟨k,hk',hl,by omega⟩
  obtain ⟨P,hp,hc⟩ := ordinary_attain ha hn ht
  exact ⟨⟨K,hk,by omega,(lines P).card,by omega,P,hp,rfl⟩,by omega⟩

end Arithmetic.Stair
end Directions
