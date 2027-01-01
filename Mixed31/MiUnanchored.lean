/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.MixIncidence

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

/-- Omitting the membership condition on 1 removes exactly the minimal-size restriction. -/
def Unanchored (d f N m n : ℕ) : Prop :=
  0<f ∧ ((N=1 ∧ m=d+2) ∨ (d+3≤m ∧ m≤d+1+N)) ∧ m≤n ∧ n≤f*m

theorem unanchored_attain (hu : u≠0) (hI : Infinite u) (ha : IsAlgebraic ℚ u)
    (hi : AlgebraicIndependent ℚ⟮u⟯ q) (h : Unanchored d f N m n) :
    ∃ (B : Finset (Grid (d+1))) (L : Finset ℂ), standard (d+1) ⊆ B ∧
      u∈L ∧ (∀ i,q i∈L) ∧ Coordinates L u q f B ∧ B.card=m ∧ L.card=n ∧
      Tendsto (fun j : ℕ => ((j • B).card:ℝ)/(j:ℝ)^(d+1))
        atTop (𝓝 ((N:ℝ)/(d+1).factorial)) := by
  obtain ⟨hf,hb,hl,hn⟩ := h
  obtain ⟨B,hs,rfl,ht⟩ := attain (Nat.succ_pos d) hb
  have hv : Incidence.Axes u q := ⟨hu,hI,ha,hi⟩
  have he (i : Fin (d+1)) : (0 : Grid (d+1))≠unit i := by
    intro hx
    have hy := congrFun hx i
    simp [unit] at hy
  obtain ⟨L,_,hU,hq,hL,hn⟩ := Incidence.replace_phase (keep:=False) hv hf hs hl hn
    (hs Toric.Spike.zero) (fun h => h.elim) he
  exact ⟨B,L,hs,hU,hq,hL,rfl,hn,ht⟩

theorem unanchored_iff (hu : u≠0) (hI : Infinite u) (ha : IsAlgebraic ℚ u)
    (hi : AlgebraicIndependent ℚ⟮u⟯ q) :
    (∃ (B : Finset (Grid (d+1))) (L : Finset ℂ), Coordinates L u q f B ∧
      B.card=m ∧ L.card=n ∧ Tendsto (fun j : ℕ => ((j • B).card:ℝ)/(j:ℝ)^(d+1))
        atTop (𝓝 ((N:ℝ)/(d+1).factorial))) ↔ Unanchored d f N m n := by
  constructor
  · rintro ⟨B,L,hc,rfl,rfl,ht⟩
    exact ⟨hc.pos,possible hc.origin hc.generate ht,hc.support_bounds⟩
  intro h
  obtain ⟨B,L,_,_,_,hc,hb,hl,ht⟩ := unanchored_attain hu hI ha hi h
  exact ⟨B,L,hc,hb,hl,ht⟩

end Mixed

end ComplexGap


end Directions.Critical
