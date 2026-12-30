/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.TipBound
/-!
# The first obstruction at the quarter threshold
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Tips

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}


theorem centre_edge (hp : InPattern P x q h) (ha : Admissible K (2*(q*h)))
    (he : (2*q-1)*h+s=2*P.card) (hb : OrderBound K t) (ht : t+8=4*s) :
    q=2 ∧ h+2=s ∧ t=4*h ∧ P.card=2*h+1 := by
  obtain ⟨_,hq,ho,hu⟩ := hp.parameters
  have := hb _ ha
  have := Nat.mul_le_mul_right h hq
  have hz := dir_add hq h
  have hp' := ho.pos
  have hf : q=2 := Nat.eq_of_mul_eq_mul_right hp' (by omega)
  rw [hf] at *
  omega

/-- At equality, the only extra family is the full two-phase centred model.
Its size, saving and ambient order are all forced. -/
theorem boundary (h : Five) :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) t (P : Finset ℂ) s,
      OrderBound K t → N≤P.card → 5≤s → t+8=4*s →
      (General P ∧ Over K P ∧ (lines P).card+s=2*P.card ↔
        (∃ F a g r d k, d≤3 ∧ Description P K s F a g r d k {1}) ∨
        (∃ x h, InPattern P x 2 h ∧ Admissible K t ∧ t=4*h ∧ s=h+2 ∧ P.card=2*h+1)) := by
  obtain ⟨N,hN⟩ := all_fields h
  refine ⟨max N (10^6),fun K t P s hb hn hs ht => ?_⟩
  rw [hN K P s (by omega) hs]
  constructor
  · rintro (⟨F,a,g,r,d,k,A,o⟩|⟨x,q,h,hp,ha,he⟩|⟨h₆,F,x,h,he,hv,ha⟩)
    · have hd := o.quotient hb (show t<4*s by omega)
      obtain ⟨x,hx⟩ := o.singleton hs (by omega)
      exact .inl ⟨F,x,g,r,d,k,by omega,hx⟩
    · obtain ⟨rfl,hh,he',hc⟩ := centre_edge hp ha he hb ht
      exact .inr ⟨x,h,hp,by rwa [show t=2*(2*h) by omega],he',hh.symm,hc⟩
    have hx := hv.card
    rw [←he,card_image_of_injective _ F.injective] at hx
    have := hb _ ha
    omega
  rintro (⟨F,a,g,r,d,k,_,o⟩|⟨x,h,hp,ha,he,hf,hc⟩)
  · exact .inl ⟨F,a,g,r,d,k,{1},o⟩
  exact .inr (.inl ⟨x,2,h,hp,by rwa [show 2*(2*h)=t by omega],by omega⟩)

/-- All odd base orders provide sharp examples over their exact trace field. -/
theorem sharp (hh : 3≤h) (ho : Odd h) (hw : IsPrimitiveRoot w (4*h)) :
    Largest (realCyclo w) (4*h) ∧ ∃ P : Finset ℂ, P.card=2*h+1 ∧ General P ∧
      Over (realCyclo w) P ∧ (lines P).card=3*h ∧ ¬OnEllipse P := by
  have ht : Largest (realCyclo w) (4*h) := largest_trace (by omega)
    (even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (by decide) _)) hw
  have hf : Feasible (2*h+1) (3*h) 2 h := ⟨by decide,by decide,ho,le_rfl,by norm_num⟩
  obtain ⟨P,hn,hp⟩ := hf.realize (by omega)
  exact ⟨ht,P,hn,hp.valid.1,centre_field hp
    (by rw [show 2*(2*h)=4*h by omega];exact ht.admissible),
    by simpa using hp.valid.2.2,hp.valid.2.1.not_ellipse⟩

end Directions.BandGap.Lift.Drop.Tips

