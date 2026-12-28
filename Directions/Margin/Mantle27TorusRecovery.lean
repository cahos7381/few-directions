module

public import Directions.Margin.Mantle27TorusSeparated

/-!
# Simultaneous sign types turn the scaled abscissae into roots of unity
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

open IntermediateField

variable {A : Frame} {S : Finset (ℂ × ℂ)} {h : ℕ} {d e f D u v : ℂ}

theorem twin_recovery (hh : 0 < h) (ha : A.r = 0) (hp : A.R = twin)
    (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (heq : twinEquation A.F d e f D) (hArc : Arcs S Prod.fst Prod.snd h)
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2)
    (hc : 8 < S.card) (h₁ : (signSet A.F S 1 (-1)).Nonempty)
    (h₂ : (signSet A.F S (-1) (-1)).Nonempty) :
    ∃ n : ℕ, 0 < n ∧ ∀ p ∈ S, p.1 ∈ Directions.roots (n*h) := by
  obtain ⟨p,hq⟩ := h₂
  obtain ⟨q,hp'⟩ := h₁
  obtain ⟨hq,hg⟩ := mem_filter.mp hq
  obtain ⟨hp',hj⟩ := mem_filter.mp hp'
  rw [neg_one_mul,neg_one_mul] at hg
  rw [one_mul,neg_one_mul] at hj
  have hx := unit_ne (hArc.left p hq)
  have hz := unit_ne (hArc.left q hp')
  let Q : Dyadic.Quad := ⟨-d/D,-e/D,-f/D,div_ne_zero (neg_ne_zero.mpr hd) hD,
    div_ne_zero (neg_ne_zero.mpr hf) hD⟩
  have hQ {x y : ℂ} (hn : x ≠ 0) (h : A.F.Holds x y) : Q.Holds x y := by
    apply (Q.rect hn).mpr
    simp only [Q]
    field_simp
    linear_combination -(heq _ _).mp h
  have hrel := Q.simultaneous hx hz (unit_ne (hArc.right p hq))
    (unit_ne (hArc.right q hp')) (hQ hx (he p hq)) (hQ (neg_ne_zero.mpr hx) hg)
    (hQ hz (he q hp')) (hQ hz hj)
  obtain ⟨u,v,hu,hv,hsc⟩ := hArc.scales
  have hr (r) (hs : r ∈ S) : (r.1/p.1)^h=1 := by
    rw [show r.1/p.1 = (u*r.1)/(u*p.1) by field_simp,
      div_pow,(Directions.mem_roots hh).mp (hsc r hs).1,
      (Directions.mem_roots hh).mp (hsc p hq).1,div_one]
  have hi := Dyadic.integral_phase hh (hr q hp') hrel
  have HK := Dyadic.many_phase ha hp hh hu hv hsc he hc
  let K := ℚ⟮Directions.Apex.edge h⟯
  have Hx : p.1 ∈ K := by
    let : NeZero h := ⟨hh.ne'⟩
    obtain ⟨k,_,hk⟩ := (Directions.Apex.edge_root hh).eq_pow_of_pow_eq_one
      ((Directions.mem_roots hh).mp (hsc p hq).1)
    have ht : u*p.1 ∈ K := by
      rw [← hk]
      exact K.pow_mem (IntermediateField.mem_adjoin_simple_self ..) k
    simpa only [inv_mul_cancel_left₀ hu] using K.mul_mem HK ht
  obtain ⟨n,hn,hn'⟩ := Dyadic.unit_cyclotomic hh (Directions.Apex.edge_root hh).pow_eq_one
    Hx hi (hArc.left p hq)
  refine ⟨n,hn,?_⟩
  intro r hs
  rw [Directions.mem_roots (by positivity),← div_mul_cancel₀ r.1 hx,mul_pow,
    pow_mul p.1,hn',one_pow,mul_one,mul_comm n h,pow_mul,hr r hs,one_pow]

end Directions.Biquad
