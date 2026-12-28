module

public import Directions.Margin.Mantle27TorusTight

/-!
# At most eighty ordered torsion pairs
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

variable {a b c d e f D : ℂ} {h : ℕ} {S : Finset (ℂ × ℂ)}

/-- The same bound holds for independently rotated regular polygons. -/
theorem torsion_arcs_80 (hh : 0 < h)
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hArc : Arcs S Prod.fst Prod.snd h)
    (hPQ : ∀ p ∈ S, (a*p.1^2+b*p.1+c)*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 80 := by
  by_cases hs : b ≠ 0 ∨ e ≠ 0
  · exact rectangle_80 hh ha hc hd hf hD hs hArc hPQ
  push Not at hs
  obtain ⟨rfl,rfl⟩ := hs
  have ht : (S.image foldPair).card ≤ 40 := by
    apply diamond_40 (a:=a*d) hh (mul_ne_zero hc hf) (mul_ne_zero ha hf)
      (mul_ne_zero hc hd) hD (fold_arcs hh hArc)
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have hy := unit_ne (hArc.right q hq)
    have h := hPQ q hq
    simp only [foldPair]
    field_simp
    linear_combination q.1*h
  exact (fold_card hArc).trans (by omega)

/-- The bound counts ordered pairs, without requiring either projection to be injective. -/
theorem torsion_pairs_80 (hh : 0 < h)
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h) (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (hPQ : ∀ p ∈ S, (a*p.1^2+b*p.1+c)*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 80 :=
  torsion_arcs_80 hh ha hc hd hf hD (Arcs.of_roots hh hx hy) hPQ


end Directions.Biquad
