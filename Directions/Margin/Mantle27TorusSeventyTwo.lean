module

public import Directions.Margin.Mantle27TorusLoose

/-!
# A double root improves the count to seventy-two
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

variable {S : Finset (ℂ × ℂ)} {h : ℕ} {d e f D u : ℂ}

/-- No restriction on the lower-degree coefficient of the second quadratic. -/
theorem torsion_twin_arcs_72 (hh : 0 < h) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hArc : Arcs S Prod.fst Prod.snd h)
    (hPQ : ∀ p ∈ S, ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 72 := by
  have hm : (-1:ℂ) ≠ 0 := by norm_num
  have hne : (2:ℂ) ≠ 0 ∨ e ≠ 0 := .inl (by norm_num)
  obtain ⟨A,hr,hp,h₀,hg,hprice,heq⟩ := rectangle_data hm hm hd hf hD hne
  have he : ∀ p ∈ S, A.F.Holds p.1 p.2 := fun p hp => (heq _ _).mpr (hPQ p hp)
  by_cases hn : A.F.Splits
  · exact (Fibre.split_bound hh hArc he hn).trans (by decide)
  by_cases ht : ∀ p ∈ S, p.1 ∈ Directions.roots (4*h)
  swap
  · exact (twin_loose hh hd hf hD h₀ hg hprice heq hArc he hn ht).trans (by decide)
  obtain ⟨h₁,h₂⟩ := rectangle_signs hm hm hd hf hD hne heq
    (fun p hp => unit_ne (hArc.left p hp)) (fun p hp => unit_ne (hArc.right p hp)) he
  have h₃ := Frame.sign_set_card h₀ hg hn he hArc
    (s:=-1) (t:=-1) (.inr rfl) (.inr rfl) (by norm_num)
  apply le_trans _ (show 56+4+4+A.price ≤ 72 by omega)
  apply sum_signs h₁ h₂ h₃
  intro U hu hs
  have hc : Anchor.Steps U A.F := Frame.anchored hr hp hn
    (fun p h => he p (hu h)) (fun p h => unit_ne (hArc.left p (hu h)))
    (fun p h => unit_ne (hArc.right p (hu h))) hs
  obtain ⟨u,v,_,hv,hsc⟩ := hArc.scales
  apply Anchor.bound hc hs (show 0 < 4*h by omega) hv
  intro p hps
  rw [one_mul]
  refine ⟨ht p (hu hps),?_⟩
  rw [Directions.mem_roots (by omega),mul_comm 4 h,pow_mul,
    (Directions.mem_roots hh).mp (hsc p (hu hps)).2,one_pow]

theorem torsion_twin_72 (hh : 0 < h) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h) (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (hPQ : ∀ p ∈ S, ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 72 :=
  torsion_twin_arcs_72 hh hd hf hD (Arcs.of_roots hh hx hy) hPQ

/-- Coordinates used for independent source layers of a non-circular ellipse. -/
theorem torsion_scaled_72 (hh : 0 < h) (hu : ‖u‖ = 1)
    (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h) (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (hPQ : ∀ p ∈ S, ((-u)*p.1^2+2*p.1+(-u⁻¹))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 72 := by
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
  apply torsion_twin_arcs_72 (e:=e) hh hd hf hD ha
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  simp only [g]
  linear_combination u*hPQ q hq+(d*q.2^2+e*q.2+f)*(mul_inv_cancel₀ h₀)

end Directions.Biquad
