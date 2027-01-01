/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.ToricSigned

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label Shape Spike
open scoped Pointwise Topology

variable {d n m f N : ℕ} {B : Finset (Grid d)} {i : Fin d}
variable {q p : Fin d → ℂ} {x y τ : ℂ} {L U : Finset ℂ}

def Sizes (d f N n : ℕ) : Prop :=
  0<f ∧ 0<N ∧ d+1≤n ∧ n≤f*(d+N) ∧ (n=d+1 → f=1 ∧ N=1)

theorem sizes_iff : Sizes d f N n ↔ ∃ m,PhaseData d f N m n := by
  constructor
  · rintro ⟨hf,hN,hn,hu,he⟩
    refine ⟨min n (d+N),hf,?_,min_le_left ..,?_,fun h => (he h).1⟩
    · by_cases h : n=d+1
      · obtain ⟨_,h'⟩ := he h
        exact Or.inl ⟨h',by omega⟩
      by_cases hN' : N=1
      · exact Or.inl ⟨hN',by omega⟩
      exact Or.inr ⟨by omega,by omega⟩
    rcases le_total n (d+N) with hl | hl
    · rw [min_eq_left hl]
      simpa using Nat.mul_le_mul_right n hf
    rwa [min_eq_right hl]
  rintro ⟨m,hf,hm,hl,hu,he⟩
  have hx : m ≤ d+N := by omega
  exact ⟨hf,by omega,by omega,hu.trans (Nat.mul_le_mul_left f hx),fun h => ⟨he h,by omega⟩⟩

theorem multiplier_count_iff (hd : 0<d) (hi : AlgebraicIndependent ℚ q) :
    (∃ (B : Finset (Grid d)) (L : Finset ℂ), 1∈L ∧ Coordinates L q f B ∧ L.card=n ∧
      Tendsto (fun j : ℕ => ((j • B).card:ℝ)/(j:ℝ)^d) atTop (𝓝 ((N:ℝ)/d.factorial))) ↔
    Sizes d f N n := by
  rw [sizes_iff]
  constructor
  · rintro ⟨B,L,h₁,hc,rfl,ht⟩
    exact ⟨B.card,phase_necessary hc h₁ ht⟩
  rintro ⟨m,h⟩
  obtain ⟨B,L,_,h₁,_,hc,_,hl,ht⟩ := phase_attain hd hi h
  exact ⟨B,L,h₁,hc,hl,ht⟩

end Toric.Volume

end ComplexGap


end Directions.Critical
