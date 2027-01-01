/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Boundary.MNCharges
public import Mixed31.Boundary.MNBudget
public import Mixed31.Geometry.BlocksData

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! Common-label certificates for a distinguished multiplier with
a local geometric cover and arbitrary independent extra factors. -/

open Real
open Label (Grid mono unit corner)
variable {d r C L e m c D H : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {B : Finset (Grid (d+1))} {A T : Finset ℂ}
  {K : IntermediateField ℚ ℂ} {u : ℂ} {ρ σ R : ℝ}

def LatticeFrame.certificate (h : LatticeFrame B K u q v A C L e)
    (hT : Cover K u ρ D c m (digits H u m)) (hu : u≠0) (hk : u∈K)
    (hs : 0<σ) (hR : 0≤R)
    (hr : (m:ℝ)*σ+log (2*((m:ℝ)+1)^c) ≤ m*ρ+R) (hm : 0<m) :
    Label.Blocks.Certificate B A e m (charge d H C L r D R σ) (r*σ) where
  target := h.target
  bound := h.bound
  move := h.move
  injective := h.move_inj hu
  into := h.into
  input := score hT.S u m q v A
  output := score hT.S u m q v h.target
  nonneg := fun n _ hx => score_nonneg hT q v n hx
  capacity := budget hT hu hk h.independent h.vectors A
  change := fun i n => (h.change hT hu i n).trans (charge_change d H C L r D e hR hs)
  deficit := h.local_deficit hT hu hs hR hr hm

theorem lattice_certificates (d r C L : ℕ) (hu : u≠0) (hk : u∈K)
    (hc : ∀ m : ℕ, 0<m → Nonempty (Cover K u ρ D c m (digits H u m)))
    (hs : 0<σ) (hlt : σ<ρ) :
    ∃ E : ℝ, 0<E ∧ ∀ {B : Finset (Grid (d+1))} {q : Fin d → ℂ} {v : Fin r → ℂ}
      {A : Finset ℂ} {e : ℕ}, LatticeFrame B K u q v A C L e → ∀ m : ℕ, 0<m →
        Nonempty (Label.Blocks.Certificate B A e m E (r*σ)) := by
  obtain ⟨R,hR,hr⟩ := log_slack hlt c
  refine ⟨_,charge_pos d H C L r D hR hs,?_⟩
  intro B q v A e h m hm
  obtain ⟨hT⟩ := hc m hm
  exact ⟨h.certificate hT hu hk hs hR (hr m) hm⟩

theorem certificates (d r C : ℕ) (hu : u≠0) (hk : u∈K)
    (hc : ∀ m : ℕ, 0<m → Nonempty (Cover K u ρ D c m (digits H u m)))
    (hs : 0<σ) (hlt : σ<ρ) :
    ∃ E : ℝ, 0<E ∧ ∀ {q : Fin d → ℂ} {v : Fin r → ℂ} {A : Finset ℂ} {e : ℕ},
      Frame K u q v A C e → ∀ m : ℕ, 0<m →
        Nonempty (Label.Blocks.Certificate (Toric.Spike.standard (d+1)) A e m E (r*σ)) := by
  obtain ⟨E,hE,ht⟩ := lattice_certificates d r C 1 hu hk hc hs hlt
  refine ⟨E,hE,?_⟩
  intro q v A e h m hm
  exact ht (h.lattice hu) m hm

end Directions.Critical.ComplexGap.Mixed.Neigh
