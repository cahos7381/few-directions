module

public import Directions.NearMinimum.WireEdge

/-!
# Ranks change by one at a crossing and the two ranks are exchanged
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
    {n m k r i j l u v w h g b₀ s e N M K : ℕ}

def step (P : Finset ℂ) (i : ℕ) (p : ℂ) := place P (i+1) p-place P i p

theorem lower_iff : x∈lower P i p ↔ x∈P ∧ precedes P i x p := mem_filter

namespace Regular
variable (hP : Regular P)
include hP

theorem other (h : Edge P i p q) (hx : x≠q) :
    x∈lower P (i+1) p ↔ x∈lower P i p := by
  by_cases he : x∈P
  · rw [lower_iff,lower_iff]
    by_cases hxp : x=p
    · simp [hxp,precedes_irrefl]
    have hn : tick P x p≠i := fun ht => hx (hP.unique h
      (Edge.flip ⟨he,h.fst,hxp,ht⟩)).symm
    unfold precedes
    rw [show (i+1≤tick P x p) = (i≤tick P x p) by apply propext;omega,
      show (tick P x p < i+1)=(tick P x p < i) by apply propext;omega]
  simp [lower_iff,he]

theorem right_exchange (h : Edge P i p q) (hs : p.re<q.re) :
    lower P (i+1) p= insert q (lower P i p) ∧ lower P i q=insert p (lower P (i+1) q) ∧
    q∉lower P i p ∧ p∉lower P (i+1) q := by
  have hp₁ : q∈lower P (i+1) p :=
    lower_iff.mpr ⟨h.snd,.inr ⟨hs,by rw [h.flip.at_tick];omega⟩⟩
  have hq₁ : p∈lower P i q := lower_iff.mpr ⟨h.fst,.inl ⟨hs,h.at_tick.ge⟩⟩
  refine ⟨?_,?_,?_,?_⟩
  · ext x
    rcases eq_or_ne x q with rfl|hne
    · simp [hp₁]
    simp [hne,hP.other h hne]
  · ext x
    rcases eq_or_ne x p with rfl|hne
    · simp [hq₁]
    simp [hne,hP.other h.flip hne]
  · simp [lower_iff,precedes,h.flip.at_tick,hs.not_gt]
  simp [lower_iff,precedes,h.at_tick,hs.not_gt]

theorem right_step (h : Edge P i p q) (hs : p.re<q.re) :
    step P i p=1 ∧ step P i q= -1 ∧ place P i q=place P i p+1 := by
  obtain ⟨a,b,c,d⟩ := hP.right_exchange h hs
  have hu : place P i p<place P i q :=
    hP.earlier h.fst h.snd (.inl ⟨hs,h.at_tick.ge⟩)
  have hv : place P (i+1) q<place P (i+1) p :=
    hP.earlier h.snd h.fst (.inr ⟨hs,by rw [h.flip.at_tick];omega⟩)
  have h₁ : step P i p=1 := by simp [step,place,a,card_insert_of_notMem c]
  have h₂ : step P i q= -1 := by rw [step,place,place,b,card_insert_of_notMem d];omega
  exact ⟨h₁,h₂,by unfold step at *;omega⟩

theorem swap (h : Edge P i p q) :
    (step P i p=1 ∨ step P i p= -1) ∧ step P i q= -step P i p ∧
    place P i q=place P i p+step P i p ∧ place P (i+1) p=place P i q := by
  rcases lt_or_gt_of_ne (hP.re_ne h.fst h.snd h.ne) with hs|hs
  · have := hP.right_step h hs
    unfold step at *
    omega
  have := hP.right_step h.flip hs
  unfold step at *
  omega

end Regular

end Wiring

end Directions
