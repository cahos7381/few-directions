/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Phases.MPLoss
public import Mixed31.Boundary.MNAlgebraic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! A common certificate for any nonempty finite family of bases.
The constants and the information rate do not depend on the number
of bases in the family or the order of any twist. -/

open Real
open Label (Grid mono unit corner)
variable {d r C L e m c D H : ℕ} {q : Fin d → ℂ} {ι : Type*} {v : ι → Fin r → ℂ} {τ γ : ℂ}
  {B : Finset (Grid (d+1))} {A T : Finset ℂ}
  {K : IntermediateField ℚ ℂ} {u : ℂ} {ρ σ R : ℝ}

def PhaseFrame.certificate [Fintype ι] [Nonempty ι] (h : PhaseFrame B K u q v A C L e)
    (hT : Cover K u ρ D c m (digits H u m)) (hu : u≠0) (hk : u∈K)
    (hs : 0<σ) (hR : 0≤R)
    (hr : (m:ℝ)*σ+log (2*((m:ℝ)+1)^c) ≤ m*ρ+R) (hm : 0<m) :
    Label.Blocks.Certificate B A e m (charge d H C L r D R σ) (r*σ) where
  target := h.target
  bound := h.bound
  move := h.move
  injective := h.move_inj hu
  into := h.into
  input := averageScore hT.S u m q v A
  output := averageScore hT.S u m q v h.target
  nonneg := fun n _ hx => average_nonneg hT q v n hx
  capacity := average_budget hT hu hk h.independent h.vectors A
  change := fun i n => (h.change hT hu i n).trans (charge_change d H C L r D e hR hs)
  deficit := h.local_deficit hT hu hs hR hr hm

theorem phase_certificates (d r C L : ℕ) (hu : u≠0) (hk : u∈K)
    (hc : ∀ m : ℕ, 0<m → Nonempty (Cover K u ρ D c m (digits H u m)))
    (hs : 0<σ) (hlt : σ<ρ) :
    ∃ E : ℝ, 0<E ∧ ∀ {ι : Type*} [Fintype ι] [Nonempty ι] {B : Finset (Grid (d+1))}
      {q : Fin d → ℂ} {v : ι → Fin r → ℂ} {A : Finset ℂ} {e : ℕ},
        PhaseFrame B K u q v A C L e → ∀ m : ℕ, 0<m →
          Nonempty (Label.Blocks.Certificate B A e m E (r*σ)) := by
  obtain ⟨R,hR,hr⟩ := log_slack hlt c
  refine ⟨_,charge_pos d H C L r D hR hs,?_⟩
  intro ι _ _ B q v A e h m hm
  obtain ⟨hT⟩ := hc m hm
  exact ⟨h.certificate hT hu hk hs hR (hr m) hm⟩

theorem algebraic_phase_uniform (d r C L : ℕ) (hu : u≠0) (hi : IsAlgebraic ℚ u)
    (hk : u∈K) (hs : 0<σ) (hlt : σ<log (weightedMass u)) :
    ∃ E : ℝ, 0<E ∧ ∀ {ι : Type*} [Fintype ι] [Nonempty ι] {B : Finset (Grid (d+1))}
      {q : Fin d → ℂ} {v : ι → Fin r → ℂ} {A : Finset ℂ} {e : ℕ},
        PhaseFrame B K u q v A C L e → ∀ m : ℕ, 0<m →
          Nonempty (Label.Blocks.Certificate B A e m E (r*σ)) := by
  obtain ⟨H,hH⟩ := covers hu hi hk
  obtain ⟨D,c,_,hc⟩ := hH H le_rfl
  exact phase_certificates d r C L hu hk hc hs hlt

theorem algebraic_phase_certificates [Fintype ι] [Nonempty ι] (d r C L : ℕ)
    (hu : u≠0) (hi : IsAlgebraic ℚ u) (hk : u∈K) (hs : 0<σ)
    (hlt : σ<log (weightedMass u)) :
    ∃ E : ℝ, 0<E ∧ ∀ {B : Finset (Grid (d+1))} {q : Fin d → ℂ}
      {v : ι → Fin r → ℂ} {A : Finset ℂ} {e : ℕ},
        PhaseFrame B K u q v A C L e → ∀ m : ℕ, 0<m →
          Nonempty (Label.Blocks.Certificate B A e m E (r*σ)) := by
  obtain ⟨E,hE,hc⟩ := algebraic_phase_uniform d r C L hu hi hk hs hlt
  exact ⟨E,hE,fun h => hc h⟩

end Directions.Critical.ComplexGap.Mixed.Neigh
