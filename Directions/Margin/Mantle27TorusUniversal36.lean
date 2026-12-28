module

public import Directions.Margin.Mantle27TorusRecovery

/-!
# At most thirty-six ordered pairs for arbitrary rotations
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

variable {S : Finset (ℂ × ℂ)} {h : ℕ} {d e f D u : ℂ}

/-- No restriction on the lower-degree coefficient of the second quadratic. -/
theorem torsion_twin_arcs_36 (hh : 0 < h) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hArc : Arcs S Prod.fst Prod.snd h)
    (hPQ : ∀ p ∈ S, ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 36 := by
  have hm : (-1:ℂ) ≠ 0 := by norm_num
  have hne : (2:ℂ) ≠ 0 ∨ e ≠ 0 := .inl (by norm_num)
  obtain ⟨A,hr,hp,h₀,hg,hprice,heq⟩ := rectangle_data hm hm hd hf hD hne
  have he : ∀ p ∈ S, A.F.Holds p.1 p.2 := fun p hp => (heq _ _).mpr (hPQ p hp)
  have hn := Frame.twin_nonsplit hr hp
  by_cases ht : ∃ n : ℕ, 0 < n ∧ ∀ p ∈ S, p.1 ∈ Directions.roots (n*h)
  swap
  · have hnot : ¬∀ p ∈ S, p.1 ∈ Directions.roots (4*h) := fun h => ht ⟨4,by decide,h⟩
    by_cases hc : 8 < S.card
    swap
    · omega
    apply twin_separated36 hh hr hp hd hf hD h₀ hg hprice heq hArc he hn
      (no_mirror hh hArc hnot) (no_quarter hh hArc hnot)
    exact fun h => ht (twin_recovery hh hr hp hd hf hD heq hArc he hc h.1 h.2)
  obtain ⟨n,hn,ht⟩ := ht
  obtain ⟨u,v,_,hv,hsc⟩ := hArc.scales
  let g (p : ℂ × ℂ) := (p.1,v*p.2)
  have hi : Function.Injective g := by
    intro p q h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (mul_left_cancel₀ hv h₂)
  rw [← card_image_of_injective S hi]
  apply torsion_twin_36 (e:=e) (h:=n*h) (by positivity) (div_ne_zero hd hv) (mul_ne_zero hf hv) hD
  · intro p h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact ht q hq
  · intro p hs
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hs
    change v*q.2 ∈ Directions.roots (n*h)
    rw [Directions.mem_roots (by positivity),mul_comm n h,pow_mul,
      (Directions.mem_roots hh).mp (hsc q hq).2,one_pow]
  intro p hs
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hs
  simp only [g]
  field_simp
  linear_combination hPQ q hq

/-- Coordinates used for independent source layers of a non-circular ellipse. -/
theorem torsion_scaled_36 (hh : 0 < h) (hu : ‖u‖ = 1)
    (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h) (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (hPQ : ∀ p ∈ S, ((-u)*p.1^2+2*p.1+(-u⁻¹))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 36 := by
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
  apply torsion_twin_arcs_36 (e:=e) hh hd hf hD ha
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  simp only [g]
  linear_combination u*hPQ q hq+(d*q.2^2+e*q.2+f)*(mul_inv_cancel₀ h₀)



end Directions.Biquad
