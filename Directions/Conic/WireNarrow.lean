module

public import Directions.Conic.WireCheap

/-!
# Scanning a moving interval of ranks along each retained edge
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep Sweep.Equation
variable {U : Finset (Finset ℂ)} {f : Branch} {b₁ : Bool}
  {e₁ e₂ e₃ : ℂ × ℂ} {R T L : ℕ}
variable {v₀ v₁ : Bar} {D : Finset Bar}

namespace Survey
variable (σ : Survey P U)

def rankAt (i : ℕ) := σ.table.below i (σ.table.y i)

def near (K i : ℕ) :=
  (range P.card).filter fun j => Sweep.gap (σ.rankAt i) (σ.rankAt j) ≤ K

def stretch (K i j : ℕ) := (σ.near K i).filter fun k => i<k ∧ k≤j

def traffic (K : ℕ) (v : Bar) := σ.stretch K (σ.src v) (σ.dst v)

theorem distance (hv : v₀∈σ.keep K) : σ.dst v₀∈σ.near K (σ.src v₀) := by
  obtain ⟨hs,hc⟩ := σ.good hv
  have hi := σ.columns hs
  have ha := σ.motion_at (σ.table.low v₀.1) v₀ hi.1.le le_rfl
  have hm : σ.motion (σ.table.low v₀.1) v₀.2 ≤ K := by unfold change at hc;omega
  replace ha := ha.trans hm
  rw [Frame.low,Frame.low,(σ.both hs).1,(σ.both hs).2] at ha
  exact mem_filter.mpr ⟨mem_range.mpr hi.2,ha⟩

theorem narrow (hv : v₀∈σ.keep K) (ht : i∈σ.traffic K v₀) :
    σ.rankAt i ≤ σ.table.low v₀.1 i + 2*K ∧
    σ.table.high v₀.1 i ≤ σ.rankAt i + 2*K := by
  obtain ⟨hs,hc⟩ := σ.good hv
  obtain ⟨hn,h,h'⟩ := mem_filter.mp ht
  have he := (mem_filter.mp hn).2
  have hl := σ.motion_at (σ.table.low v₀.1) v₀ h.le h'
  have hu := σ.motion_at (σ.table.high v₀.1) v₀ h.le h'
  have hh := σ.table.balance (σ.src v₀)
  have hy := (σ.both hs).1
  have h₁ : σ.table.low v₀.1 (σ.src v₀) = σ.rankAt (σ.src v₀) := by
    rw [Frame.low,hy];rfl
  have h₂ : σ.table.high v₀.1 (σ.src v₀) = σ.rankAt (σ.src v₀)+σ.ties v₀ := by
    rw [Frame.high,hy,Frame.atMost,←hh,Nat.add_sub_cancel];rfl
  rw [h₁] at hl
  rw [h₂] at hu
  unfold change at hc
  unfold Sweep.gap at he hl hu
  omega

end Survey

end Wiring

end Directions
