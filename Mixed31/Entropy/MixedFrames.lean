/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Entropy.MixedCharge
public import Mixed31.Geometry.BlocksData

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed

/-! Common-label certificates for affine maps with one integer base
and an arbitrary number of independent transcendental multipliers. -/

open Real
open Label (Grid mono unit corner)
variable {d r b C L e m : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {B : Finset (Grid (d+1))} {A : Finset ℂ}

def LatticeFrame.certificate (h : LatticeFrame B b q v A C L e) (hb : 2≤b) (hm : 0<m) :
    Label.Blocks.Certificate B A e m (charge d r b C L) (r*log b) where
  target := h.target
  bound := h.bound
  move := h.move
  injective := h.move_inj hb
  into := h.into
  input := info b m q v A
  output := info b m q v h.target
  nonneg := fun n _ hx => info_nonneg b m q v n hx
  capacity := fun U z => budget hb h.independent h.vectors A U z m
  change := fun i n => (h.change hb m i n).trans (charge_change d r b C L e)
  deficit := h.local_deficit hb hm

theorem lattice_certificates (d r C L : ℕ) (hb : 2≤b) :
    ∃ D : ℝ, 0<D ∧ ∀ {B : Finset (Grid (d+1))} {q : Fin d → ℂ} {v : Fin r → ℂ}
      {A : Finset ℂ} {e : ℕ}, LatticeFrame B b q v A C L e → ∀ m : ℕ, 0<m →
        Nonempty (Label.Blocks.Certificate B A e m D (r*log b)) := by
  refine ⟨_,charge_pos d r b C L,?_⟩
  intro B q v A e h m hm
  exact ⟨h.certificate hb hm⟩

theorem certificates (d r C : ℕ) (hb : 2≤b) :
    ∃ D : ℝ, 0<D ∧ ∀ {q : Fin d → ℂ} {v : Fin r → ℂ} {A : Finset ℂ} {e : ℕ},
      Frame b q v A C e → ∀ m : ℕ, 0<m →
        Nonempty (Label.Blocks.Certificate (Toric.Spike.standard (d+1)) A e m D (r*log b)) := by
  obtain ⟨D,hD,hc⟩ := lattice_certificates d r C 1 hb
  refine ⟨D,hD,?_⟩
  intro q v A e h m hm
  exact hc (h.lattice hb) m hm

end Directions.Critical.ComplexGap.Mixed
