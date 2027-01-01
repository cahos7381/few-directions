/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Boundary.MNFrames
public import Mixed31.Local.MixLocal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! Combining the algebraic cover with the combinatorial estimates. -/

open Real
open Label (Grid mono unit corner)
variable {d r C L e m c D H : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {B : Finset (Grid (d+1))} {A T : Finset ℂ}
  {K : IntermediateField ℚ ℂ} {u : ℂ} {ρ σ R : ℝ}

theorem algebraic_lattice_certificates (d r C L : ℕ) (hu : u≠0) (hi : IsAlgebraic ℚ u)
    (hk : u∈K) (hs : 0<σ) (hlt : σ<log (weightedMass u)) :
    ∃ E : ℝ, 0<E ∧ ∀ {B : Finset (Grid (d+1))} {q : Fin d → ℂ} {v : Fin r → ℂ}
      {A : Finset ℂ} {e : ℕ}, LatticeFrame B K u q v A C L e → ∀ m : ℕ, 0<m →
        Nonempty (Label.Blocks.Certificate B A e m E (r*σ)) := by
  obtain ⟨H,hH⟩ := covers hu hi hk
  obtain ⟨D,c,_,hc⟩ := hH H le_rfl
  exact lattice_certificates d r C L hu hk hc hs hlt

theorem algebraic_certificates (d r C : ℕ) (hu : u≠0) (hi : IsAlgebraic ℚ u)
    (hk : u∈K) (hs : 0<σ) (hlt : σ<log (weightedMass u)) :
    ∃ E : ℝ, 0<E ∧ ∀ {q : Fin d → ℂ} {v : Fin r → ℂ} {A : Finset ℂ} {e : ℕ},
      Frame K u q v A C e → ∀ m : ℕ, 0<m →
        Nonempty (Label.Blocks.Certificate (Toric.Spike.standard (d+1)) A e m E (r*σ)) := by
  obtain ⟨E,hE,ht⟩ := algebraic_lattice_certificates d r C 1 hu hi hk hs hlt
  refine ⟨E,hE,?_⟩
  intro q v A e h m hm
  exact ht (h.lattice hu) m hm

end Directions.Critical.ComplexGap.Mixed.Neigh
