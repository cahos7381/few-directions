module

public import Addenda.Asymptotics.SlopeCopyFlip

/-!
# All sweep permutations and simultaneous swaps are unchanged
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Copy

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid
open Real (pi)
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ} {a b d r : ℝ}
    {n m i j k l N : ℕ} {F L : PlaneMap} {ι : Type}
    {f h : ι → ℝ} {p q e : ι → ℂ}


structure Trace (P : Finset ℂ) (G : ℂ → ℂ) (D : ℝ → ℝ) : Prop extends Drawing P G D where
  left : ∀ x∈P,∀ y∈P,agrees G x y

theorem trace_exists (he : OnEllipse P) (hx : Set.InjOn Complex.re ↑P) (hn : 3≤P.card) :
    ∃ N : ℕ,0<N ∧ N≤ceilingSize P.card ∧ ∃ G D,Trace P G D ∧ FitsOrder (P.image G) N := by
  obtain ⟨N,hN,hb,G,D,o,hc⟩ := drawing_exists he hx hn
  obtain ⟨J,hj,hf,ha⟩ := o.align hc hN (by omega)
  exact ⟨N,hN,hb,J,D,⟨hj,ha⟩,hf⟩

theorem exact_trace (he : OnEllipse P) (hx : Set.InjOn Complex.re ↑P) (hn : 5≤P.card) :
    ∃ N : ℕ,0<N ∧ N≤ceilingSize P.card ∧ ∃ G D,Trace P G D ∧ ExactOrder (P.image G) N := by
  obtain ⟨N,hN,hb,G,D,o,hc⟩ := trace_exists he hx (by omega)
  have hh : 5≤(P.image G).card := by rwa [card_image_of_injOn o.inj]
  obtain ⟨k,hk⟩ := hc.least hN hh
  exact ⟨k,hk.1,(hk.min hN hc).trans hb,G,D,o,hk⟩

variable {G : ℂ → ℂ} {D : ℝ → ℝ} (o : Trace P G D)
include o

theorem Trace.before (i : ℕ) (hx : x∈P) (hy : y∈P) :
    precedes (P.image G) i (G x) (G y) ↔ precedes P i x y := by
  by_cases he : x=y
  · simp [he,precedes]
  have h₁ : x.re<y.re ↔ (G x).re<(G y).re := o.left _ hx _ hy
  have h₂ : y.re<x.re ↔ (G y).re<(G x).re := o.left _ hy _ hx
  rw [precedes,precedes,h₁,h₂,o.tick_eq hx hy he]

theorem Trace.positions (i : ℕ) (hx : x∈P) :
    place (P.image G) i (G x)=place P i x := by
  have he : Wiring.lower (P.image G) i (G x)=(Wiring.lower P i x).image G := by
    rw [Wiring.lower,Wiring.lower,filter_image]
    congr 1
    exact filter_congr (fun _ hy => o.before i hy hx)
  rw [place,place,he,card_image_of_injOn (o.inj.mono (by intro y hy;exact (mem_filter.mp hy).1))]

theorem Trace.steps (i : ℕ) (hx : x∈P) : step (P.image G) i (G x)=step P i x := by
  rw [step,step,o.positions _ hx,o.positions _ hx]

end Turn.Copy

end Directions
