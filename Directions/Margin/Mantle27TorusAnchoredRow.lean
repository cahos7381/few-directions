module

public import Directions.Margin.Mantle27TorusMainPart

/-!
# Two consequences for rows with unrotated first coordinates
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Quad

variable {Q : Quad} {S : Finset (ℂ × ℂ)} {h : ℕ} {x y z t u v g : ℂ}

namespace Row

variable (r : Q.Row S h 1 v)
include r

theorem rx (p) (hp : p ∈ S) : p.1 ∈ Directions.roots h := by
  rw [Directions.mem_roots r.pos,r.xp p hp,one_pow]

theorem clean_large (hc : 24 < (Q.cleanSet S).card) :
    (Q.shift v⁻¹ (inv_ne_zero (unit_ne r.ynorm))).Integral ∧ (Q.cleanSet S).card ≤ 32 ∧
      (Q.e/2 ∈ O → (Q.cleanSet S).card ≤ 28) := by
  let f (p : ℂ × ℂ) := (p.1,v⁻¹*p.2)
  have hn := inv_ne_zero (unit_ne r.ynorm)
  have hf : Function.Injective f := by
    intro p q he
    obtain ⟨hx,hy⟩ := Prod.mk.inj he
    exact Prod.ext hx (mul_left_cancel₀ hn hy)
  have hsub : Q.cleanSet S ⊆ S := sdiff_subset
  let T := (Q.cleanSet S).image f
  have hcard : T.card = (Q.cleanSet S).card := card_image_of_injective _ hf
  rw [← hcard] at hc ⊢
  refine strong_large r.pos ?_ ?_ ?_ ?_ hc
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact r.rx q (hsub hq)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (r.scales q (hsub hq)).2
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (Q.shift_iff hn).mpr (r.law q (hsub hq))
  intro p hp s hs h'
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  apply Q.clean_strong S q hq s hs
  apply (Q.shift_iff hn).mp
  rw [mul_neg]
  exact h'

theorem unaligned (hn : ¬Q.Aligned h v) : S.card ≤ 32 := by
  by_contra! hc
  have hp := Q.clean_price S
  rw [r.empty_axis hn,card_empty] at hp
  have hb := r.both_card hn
  obtain ⟨hi,h₁,h₂⟩ := r.clean_large (by omega)
  by_cases hj : Q.Joint S
  swap
  · rw [empty_both hj,card_empty] at hp
    omega
  obtain ⟨p,h,hg⟩ := hj
  have hv := inv_ne_zero (unit_ne r.ynorm)
  obtain ⟨h₃,h₄,h₅⟩ := P_root r.pos (r.scales p h).2
  have he := h₂ ((Q.shift v⁻¹ hv).both_even hi h₅ h₃ h₄
    ((Q.shift_iff hv).mpr (r.law p h)) (by rw [← mul_neg];exact (Q.shift_iff hv).mpr hg))
  omega

theorem no_joint (hj : ¬Q.Joint S) (hc : 28 < S.card) :
    (Q.shift v⁻¹ (inv_ne_zero (unit_ne r.ynorm))).Integral ∧ Q.e/2 ∉ O := by
  have hp := Q.clean_price S
  rw [empty_both hj,card_empty] at hp
  have ha := r.axis_card
  obtain ⟨hi,h₁,h₂⟩ := r.clean_large (by omega)
  refine ⟨hi,?_⟩
  intro he
  have h₃ := h₂ he
  have h₄ : Q.axisSet S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hh
    obtain ⟨hh,hg⟩ := mem_filter.mp hh
    exact Q.no_y_axis r.pos (r.rx p hh) he (r.yn p hh) (r.law p hh) hg
  rw [h₄,card_empty] at hp
  omega

end Row

end Dyadic.Quad

end Directions.Biquad
