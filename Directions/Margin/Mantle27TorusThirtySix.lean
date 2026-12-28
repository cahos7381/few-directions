module

public import Directions.Margin.Mantle27TorusCut

/-!
# Thirty-six torsion pairs without rotation of the first coordinate
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

variable {S : Finset (ℂ × ℂ)} {h : ℕ} {d e f D : ℂ}

theorem Dyadic.Quad.bound (Q : Dyadic.Quad) (hh : 0 < h)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h)
    (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (he : ∀ p ∈ S, Q.Holds p.1 p.2) : S.card ≤ 36 := by
  by_contra! hc
  obtain ⟨T,hT,h₁,h₂,h₃,h₄⟩ := Q.cut hh hx hy he
  have hsc : Scaled T Prod.fst Prod.snd h 1 1 :=
    fun p hp => by simpa only [one_mul] using And.intro (hx p (hT hp)) (hy p (hT hp))
  obtain ⟨m,hm,v,hv,hu,hs⟩ := Q.terminal hh one_ne_zero Dyadic.O.one_mem hsc
    (fun p hp => he p (hT hp)) h₁ (by omega)
    (fun p hp => (Dyadic.Quad.P_root hh (hy p (hT hp))).2.1)
  have ht : Dyadic.Quad.ordinary T ⊆ T := filter_subset ..
  obtain ⟨hi,h₅,h₆⟩ := Q.terminal_bound hm hv hu hs
    (fun p hp => (Dyadic.Quad.P_root hh (hy p (hT (ht hp)))).1)
    (fun p hp => he p (hT (ht hp))) (by omega)
  have heq : Dyadic.Quad.ordinary T = T := by
    apply filter_true_of_mem
    intro p hp
    obtain ⟨h₇,h₈,h₉⟩ := Dyadic.Quad.P_root hh (hy p (hT hp))
    exact Q.not_quarter hi h₉ h₇ h₈ (he p (hT hp))
  rw [heq] at h₅ h₆
  have ht' := h₄ hi
  split at ht'
  · rename_i h
    have := h₆ h
    omega
  omega

theorem torsion_twin_36 (hh : 0 < h) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h) (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (hPQ : ∀ p ∈ S, ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 36 := by
  let Q : Dyadic.Quad := ⟨-d/D,-e/D,-f/D,div_ne_zero (neg_ne_zero.mpr hd) hD,
    div_ne_zero (neg_ne_zero.mpr hf) hD⟩
  apply Q.bound hh hx hy
  intro p hp
  apply (Q.rect (unit_ne (roots_unit hh (hx p hp)))).mpr
  simp only [Q]
  field_simp
  linear_combination -hPQ p hp

end Directions.Biquad
