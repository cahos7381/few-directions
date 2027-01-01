/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Incidence.MIDecorate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Mixed

open Label IntermediateField Shape Toric.Spike
open scoped Pointwise Topology

variable {d n m f N : ℕ} {B : Finset (Grid (d+1))} {u x y τ : ℂ}
variable {q : Fin d → ℂ} {L U : Finset ℂ}
variable {d' f' : ℕ} {q' : Fin d' → ℂ} {B' : Finset (Grid (d'+1))} {u' : ℂ}

open Toric.Volume

/-- The free multiplicative generators and the algebraic axis can all be retained. -/
theorem phase_attain (hu : u≠0) (hI : Infinite u) (ha : IsAlgebraic ℚ u)
    (hi : AlgebraicIndependent ℚ⟮u⟯ q) (h : PhaseData (d+1) f N m n) :
    ∃ (B : Finset (Grid (d+1))) (L : Finset ℂ), standard (d+1) ⊆ B ∧ 1∈L ∧
      u∈L ∧ (∀ i,q i∈L) ∧ Coordinates L u q f B ∧ B.card=m ∧ L.card=n ∧
      Tendsto (fun j : ℕ => ((j • B).card:ℝ)/(j:ℝ)^(d+1))
        atTop (𝓝 ((N:ℝ)/(d+1).factorial)) := by
  obtain ⟨hf,hb,hl,hn,he⟩ := h
  obtain ⟨B,hs,rfl,ht⟩ := attain (Nat.succ_pos d) hb
  have hc : (standard (d+1)).card=d+2 := by
    simpa only [one_smul,show 1+(d+1)=d+1+1 by omega,Nat.choose_succ_self_right] using
      Toric.Spike.count 1 (d+1)
  have hv : Incidence.Axes u q := ⟨hu,hI,ha,hi⟩
  have hfill : Incidence.Filled u q f B n True := by
    by_cases hx : B ⊆ standard (d+1)
    · have ha := card_le_card hx
      have hb := card_le_card hs
      exact Incidence.insert_phase hv hf hs hl hn (fun _ => he (by omega))
    obtain ⟨w,hw,hne⟩ := not_subset.mp hx
    exact Incidence.replace_phase hv hf hs hl hn hw
      (fun _ h => hne (h.symm ▸ Toric.Spike.zero)) (fun i h => hne (h.symm ▸ step i))
  obtain ⟨L,h₁,hU,hq,hL,hn⟩ := hfill
  exact ⟨B,L,hs,h₁ trivial,hU,hq,hL,rfl,hn,ht⟩

theorem phase_iff_data (hu : u≠0) (hI : Infinite u) (ha : IsAlgebraic ℚ u)
    (hi : AlgebraicIndependent ℚ⟮u⟯ q) :
    (∃ (B : Finset (Grid (d+1))) (L : Finset ℂ), 1∈L ∧ Coordinates L u q f B ∧
      B.card=m ∧ L.card=n ∧ Tendsto (fun j : ℕ => ((j • B).card:ℝ)/(j:ℝ)^(d+1))
        atTop (𝓝 ((N:ℝ)/(d+1).factorial))) ↔ PhaseData (d+1) f N m n := by
  constructor
  · rintro ⟨B,L,h₁,hc,rfl,rfl,ht⟩
    exact hc.phase_necessary h₁ ht
  intro h
  obtain ⟨B,L,_,h₁,_,_,hc,hb,hl,ht⟩ := phase_attain hu hI ha hi h
  exact ⟨B,L,h₁,hc,hb,hl,ht⟩

theorem multiplier_count_iff (hu : u≠0) (hI : Infinite u) (ha : IsAlgebraic ℚ u)
    (hi : AlgebraicIndependent ℚ⟮u⟯ q) :
    (∃ (B : Finset (Grid (d+1))) (L : Finset ℂ), 1∈L ∧ Coordinates L u q f B ∧
      L.card=n ∧ Tendsto (fun j : ℕ => ((j • B).card:ℝ)/(j:ℝ)^(d+1))
        atTop (𝓝 ((N:ℝ)/(d+1).factorial))) ↔ Sizes (d+1) f N n := by
  rw [sizes_iff]
  constructor
  · rintro ⟨B,L,h₁,hc,rfl,ht⟩
    exact ⟨_,hc.phase_necessary h₁ ht⟩
  rintro ⟨m,h⟩
  obtain ⟨B,L,_,h₁,_,_,hc,_,hl,ht⟩ := phase_attain hu hI ha hi h
  exact ⟨B,L,h₁,hc,hl,ht⟩

end Mixed

end ComplexGap


end Directions.Critical
