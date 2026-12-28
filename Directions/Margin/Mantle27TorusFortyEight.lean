module

public import Directions.Margin.Mantle27TorusAnchor32

/-!
# Forty-eight pairs at arbitrary order with an unrotated first coordinate
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

variable {S : Finset (ℂ × ℂ)} {h : ℕ} {d e f D u : ℂ}

/-- No restriction on the lower-degree coefficient of the second quadratic. -/
theorem torsion_twin_anchored_48 (hh : 0 < h) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    {v : ℂ} (hv : v ≠ 0) (hy : ∀ p ∈ S, ‖p.2‖ = 1) (ha : Scaled S Prod.fst Prod.snd h 1 v)
    (hPQ : ∀ p ∈ S, ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 48 := by
  have hm : (-1:ℂ) ≠ 0 := by norm_num
  have hne : (2:ℂ) ≠ 0 ∨ e ≠ 0 := .inl (by norm_num)
  obtain ⟨A,hr,hp,h₀,hg,hprice,heq⟩ := rectangle_data hm hm hd hf hD hne
  have he : ∀ p ∈ S, A.F.Holds p.1 p.2 := fun p hp => (heq _ _).mpr (hPQ p hp)
  have hArc : Arcs S Prod.fst Prod.snd h := by
    have hx (p) (hp : p ∈ S) : ‖p.1‖ = 1 := by
      simpa only [one_mul] using roots_unit hh (ha p hp).1
    refine ⟨hx,?_,1,v,one_ne_zero,hv,ha⟩
    intro p hp
    exact hy p hp
  have hn := Frame.twin_nonsplit hr hp
  obtain ⟨h₁,h₂⟩ := rectangle_signs hm hm hd hf hD hne heq
    (fun p hp => unit_ne (hArc.left p hp)) (fun p hp => unit_ne (hArc.right p hp)) he
  have h₃ := Frame.sign_set_card h₀ hg hn he hArc
    (s:=-1) (t:=-1) (.inr rfl) (.inr rfl) (by norm_num)
  apply le_trans _ (show 32+4+4+A.price ≤ 48 by omega)
  apply sum_signs h₁ h₂ h₃
  intro U hu hs
  have hc : Anchor.Steps U A.F := Frame.anchored hr hp hn
    (fun p h => he p (hu h)) (fun p h => unit_ne (hArc.left p (hu h)))
    (fun p h => unit_ne (hArc.right p (hu h))) hs
  exact Anchor.bound32 hc hs hd hf hD (fun p h => hPQ p (hu h)) hh hv (fun p h => ha p (hu h))

theorem torsion_twin_48 (hh : 0 < h) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h) (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (hPQ : ∀ p ∈ S, ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 48 :=
  torsion_twin_anchored_48 hh hd hf hD one_ne_zero (fun p hp => roots_unit hh (hy p hp))
    (fun p hp => by simpa only [one_mul] using And.intro (hx p hp) (hy p hp)) hPQ


end Directions.Biquad
