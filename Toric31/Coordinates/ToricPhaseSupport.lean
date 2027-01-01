/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.TVDecorate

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

theorem phase_attain (hd : 0<d) (hi : AlgebraicIndependent ℚ q)
    (h : PhaseData d f N m n) :
    ∃ (B : Finset (Grid d)) (L : Finset ℂ), standard d ⊆ B ∧ 1∈L ∧
      (∀ i, q i∈L) ∧ Coordinates L q f B ∧ B.card=m ∧ L.card=n ∧
      Tendsto (fun j : ℕ => ((j • B).card:ℝ)/(j:ℝ)^d) atTop (𝓝 ((N:ℝ)/d.factorial)) := by
  obtain ⟨hf,hb,hl,hu,he⟩ := h
  obtain ⟨B,hs,rfl,ht⟩ := attain hd hb
  have hc : (standard d).card=d+1 := by
    simpa only [one_smul,show 1+d=d+1 by omega,Nat.choose_succ_self_right] using
      Spike.count 1 d
  have hfill : Filled q f B n := by
    by_cases hx : B ⊆ standard d
    · have ha := card_le_card hx
      have hb := card_le_card hs
      exact build_small hi hf hs hl hu (fun _ => he (by omega))
    obtain ⟨w,hw,hne⟩ := not_subset.mp hx
    exact build_large hi hf hs hl hu hw hne
  obtain ⟨L,h₁,hq,hL,hn⟩ := hfill
  exact ⟨B,L,hs,h₁,hq,hL,rfl,hn,ht⟩

/-- Joint range of the phase order, normalized volume, number of exponents,
and number of distinct original multipliers. The free basis may be prescribed. -/
theorem phase_iff_data (hd : 0<d) (hi : AlgebraicIndependent ℚ q) :
    (∃ (B : Finset (Grid d)) (L : Finset ℂ), 1∈L ∧ Coordinates L q f B ∧
      B.card=m ∧ L.card=n ∧
      Tendsto (fun j : ℕ => ((j • B).card:ℝ)/(j:ℝ)^d) atTop (𝓝 ((N:ℝ)/d.factorial))) ↔
    PhaseData d f N m n := by
  constructor
  · rintro ⟨B,L,h₁,hc,rfl,rfl,ht⟩
    exact phase_necessary hc h₁ ht
  intro h
  obtain ⟨B,L,_,h₁,_,hc,hb,hl,ht⟩ := phase_attain hd hi h
  exact ⟨B,L,h₁,hc,hb,hl,ht⟩

end Toric.Volume

end ComplexGap


end Directions.Critical
