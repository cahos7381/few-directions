module

public import Directions.Margin.Mantle27TorusLoose38

/-!
# Uniform forty-eight and separated thirty-eight for the product with a double root
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

variable {S : Finset (ℂ × ℂ)} {h : ℕ} {d e f D u : ℂ}

/-- No restriction on the lower-degree coefficient of the second quadratic. -/
theorem torsion_twin_arcs_48 (hh : 0 < h) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hArc : Arcs S Prod.fst Prod.snd h)
    (hPQ : ∀ p ∈ S, ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 48 := by
  have hm : (-1:ℂ) ≠ 0 := by norm_num
  have hne : (2:ℂ) ≠ 0 ∨ e ≠ 0 := .inl (by norm_num)
  obtain ⟨A,hr,hp,h₀,hg,hprice,heq⟩ := rectangle_data hm hm hd hf hD hne
  have he : ∀ p ∈ S, A.F.Holds p.1 p.2 := fun p hp => (heq _ _).mpr (hPQ p hp)
  have hn := Frame.twin_nonsplit hr hp
  obtain ⟨h₁,h₂⟩ := rectangle_signs hm hm hd hf hD hne heq
    (fun p hp => unit_ne (hArc.left p hp)) (fun p hp => unit_ne (hArc.right p hp)) he
  have h₃ := Frame.sign_set_card h₀ hg hn he hArc
    (s:=-1) (t:=-1) (.inr rfl) (.inr rfl) (by norm_num)
  apply le_trans _ (show 32+4+4+A.price ≤ 48 by omega)
  apply sum_signs h₁ h₂ h₃
  intro U hu hs
  obtain ⟨u,v,hu',hv',hsc⟩ := hArc.scales
  exact Frame.free32 hh hr hp hd hf hD heq (fun p h => he p (hu h)) hs
    hu' hv' (fun p h => hsc p (hu h))

/-- Coordinates used for independent source layers of a non-circular ellipse. -/
theorem torsion_scaled_48 (hh : 0 < h) (hu : ‖u‖ = 1)
    (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h) (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (hPQ : ∀ p ∈ S, ((-u)*p.1^2+2*p.1+(-u⁻¹))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 48 := by
  let g (p : ℂ × ℂ) := (u*p.1,p.2)
  have h₀ := unit_ne hu
  have hi : Function.Injective g := by
    intro p q h
    obtain ⟨hf',hs⟩ := Prod.mk.inj h
    exact Prod.ext (mul_left_cancel₀ h₀ hf') hs
  have ha : Arcs (S.image g) Prod.fst Prod.snd h := by
    refine ⟨?_,?_,u⁻¹,1,inv_ne_zero h₀,one_ne_zero,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      simp [g,hu,roots_unit hh (hx q hq)]
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact roots_unit hh (hy q hq)
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    simpa only [g,inv_mul_cancel_left₀ h₀,one_mul] using And.intro (hx q hq) (hy q hq)
  rw [← card_image_of_injective S hi]
  apply torsion_twin_arcs_48 (e:=e) hh hd hf hD ha
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  simp only [g]
  linear_combination u*hPQ q hq+(d*q.2^2+e*q.2+f)*(mul_inv_cancel₀ h₀)

/-- A mixed pair of layers at even order. -/
theorem torsion_scaled_even_38 (hh : 0 < h) (heven : Even h)
    (hu : ‖u‖ = 1) (hu' : (u^h)^2 ≠ 1)
    (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h) (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (hPQ : ∀ p ∈ S, ((-u)*p.1^2+2*p.1+(-u⁻¹))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 38 := by
  let g (p : ℂ × ℂ) := (u*p.1,p.2)
  have h₀ := unit_ne hu
  have hi : Function.Injective g := by
    intro p q h
    obtain ⟨hf',hs⟩ := Prod.mk.inj h
    exact Prod.ext (mul_left_cancel₀ h₀ hf') hs
  have ha : Arcs (S.image g) Prod.fst Prod.snd h := by
    refine ⟨?_,?_,u⁻¹,1,inv_ne_zero h₀,one_ne_zero,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      simp [g,hu,roots_unit hh (hx q hq)]
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact roots_unit hh (hy q hq)
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    simpa only [g,inv_mul_cancel_left₀ h₀,one_mul] using And.intro (hx q hq) (hy q hq)
  rw [← card_image_of_injective S hi]
  have hphase (p) (hp : p ∈ S.image g) : p.1^h = u^h := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    simp only [g,mul_pow,(Directions.mem_roots hh).mp (hx q hq),mul_one]
  have hm : (-1:ℂ) ≠ 0 := by norm_num
  have hne : (2:ℂ) ≠ 0 ∨ e ≠ 0 := .inl (by norm_num)
  obtain ⟨A,hr,hp,h₀',hg,hprice,heq⟩ := rectangle_data hm hm hd hf hD hne
  apply twin_loose38 hh hr hp hd hf hD h₀' hg hprice heq ha _ (Frame.twin_nonsplit hr hp)
  · intro p hp q hq he
    apply hu'
    rw [sq,← hphase p hp]
    rw [he,inv_pow,hphase q hq]
    have hx' := hphase p hp
    rw [he,inv_pow,hphase q hq] at hx'
    nth_rw 2 [hx']
    exact inv_mul_cancel₀ (pow_ne_zero _ h₀)
  · intro p hp he
    apply hu'
    rw [← hphase p hp,pow_right_comm,he,heven.neg_one_pow]
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  apply (heq _ _).mpr
  simp only [g]
  linear_combination u*hPQ q hq+(d*q.2^2+e*q.2+f)*(mul_inv_cancel₀ h₀)

end Directions.Biquad
