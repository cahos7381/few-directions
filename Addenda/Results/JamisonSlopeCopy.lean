module

public import Addenda.Asymptotics.SlopeCopySubsets

/-!
# A uniform finite host for every labelled slope sweep and all vertex deletions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open AngleGrid Turn.Copy

theorem jamison_bounded_products (hu : UnitSet S) (hs : S.Nonempty) :
    ∃ N : ℕ,0<N ∧ N≤S.card*2^(S.card-1) ∧
      ∃ U V : ℂ → ℂ,S.image U⊆roots N ∧ Copy.Match S U V := to_roots hu hs

theorem jamison_bounded_sweep (he : OnEllipse P) (hx : Set.InjOn Complex.re ↑P)
    (hn : 3≤P.card) :
    ∃ N : ℕ,0<N ∧ N≤P.card*2^(P.card-1) ∧
      ∃ G D,Copy.Trace P G D ∧ FitsOrder (P.image G) N ∧
        ∀ S⊆P,Copy.Trace S G D := by
  obtain ⟨N,hN,hb,G,D,o,hc⟩ := trace_exists he hx hn
  exact ⟨N,hN,hb,G,D,o,hc,fun _ hs => o.restrict hs⟩

theorem jamison_exact_sweep (he : OnEllipse P) (hx : Set.InjOn Complex.re ↑P)
    (hn : 5≤P.card) :
    ∃ N : ℕ,0<N ∧ N≤P.card*2^(P.card-1) ∧ ∃ G D,Copy.Trace P G D ∧
      ExactOrder (P.image G) N ∧
      (∀ x∈P,∀ y∈P,∀ z∈P,0<turn (G x) (G y) (G z) ↔ 0<turn x y z) ∧
      ∀ S⊆P,(lines (S.image G)).card=(lines S).card ∧
        (∀ i,Wiring.holes (S.image G) i=(Wiring.holes S i).image G) ∧
        (∀ i,vacancies (S.image G) i=vacancies S i) ∧
        (∀ i,∀ x∈S,place (S.image G) i (G x)=place S i x) ∧
        (∀ i,∀ x∈S,∀ y∈S,Edge (S.image G) i (G x) (G y) ↔ Edge S i x y) := by
  obtain ⟨N,hN,hb,G,D,o,hc⟩ := exact_trace he hx hn
  exact ⟨N,hN,hb,G,D,o,hc,fun _ hx _ hy _ hz => o.area hx hy hz,fun _ hs => o.every hs⟩

theorem jamison_finite_vacancy (hn : 3≤n) :
    asks n m k ↔ ∃ N,0<N ∧ N≤n*2^(n-1) ∧ found n m k N := by
  refine ⟨fun h => h.bound hn,?_⟩
  rintro ⟨N,hN,_,h⟩
  obtain ⟨P,rfl,he,hx,rfl,hv,_⟩ := h.direct hN
  have hm := n_lower (P:=P) ⟨he.general,hx⟩ hn
  exact ⟨P,0,rfl,he,hx,rfl,by omega,hv⟩

theorem jamison_bounded_vacancy (hn : 5≤n) :
    asks n m k ↔ ∃ N,N≤n*2^(n-1) ∧ Realized n m k N := by
  constructor
  · intro h
    obtain ⟨N,hN,hb,hf⟩ := h.bound (by omega : 3≤n)
    obtain ⟨J,hJ,hr⟩ := hf.realized hN hn
    exact ⟨J,hJ.trans hb,hr⟩
  rintro ⟨J,_,h⟩
  exact realized_asks h (by omega)

end Directions
