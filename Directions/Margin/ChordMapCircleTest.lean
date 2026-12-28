module

public import Directions.Margin.ChordMapAlternatives

/-!
# Distinguishing the two circular possibilities from the distance count
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

open Turn Turn.Petals Jet RimSpectrum
variable {η : ℝ} {N k : ℕ}

theorem circle_centred_eq (ha : ‖x‖ = r) (hb : ‖x-u‖ = ‖u‖) :
    conj u*x^2 + (-(↑(r^2) : ℂ))*x + (↑(r^2) : ℂ)*u = 0 := by
  have hh : (x-u)*(conj x-conj u)=u*conj u := by
    rw [← map_sub,mul_conj,mul_conj,normSq_eq_norm_sq,hb,normSq_eq_norm_sq]
  rw [← ha,← normSq_eq_norm_sq,← mul_conj]
  linear_combination -x * hh

theorem round_not_centred (hn : 4 ≤ P.card) (ho : OnRound P) : ¬ WithCentre P := by
  obtain ⟨d,s,hp,hd⟩ := ho
  rintro ⟨c,hc,r,_,he⟩
  have hdc : ‖d-c‖ = s := (norm_sub_rev ..).trans (hd c hc)
  have hu : conj (d-c) ≠ 0 := by
    rw [← norm_pos_iff,norm_conj,hdc]
    exact hp
  have hi : ((P.erase c).image (fun x => x-c)).card ≤ 2 := by
    apply quadratic_fibre (B:= -(↑(r^2) : ℂ)) (C:=(↑(r^2) : ℂ)*(d-c)) hu
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    apply circle_centred_eq (he z hz hne)
    rw [sub_sub_sub_cancel_right,hd z hz,hdc]
  rw [card_image_of_injective _ (show Function.Injective (fun x : ℂ => x-c) from fun _ _ hh => sub_left_inj.mp hh)] at hi
  have := card_erase_add_one hc
  omega

theorem precise (h : Alternatives P m k) (hn : 2000 ≤ P.card)
    (hm : 5*m ≤ 8*P.card) (hk : k < P.card) :
    ((lengths P).card = m/2 ↔ OnRound P) ∧
    ((lengths P).card = m/2+1 ↔ WithCentre P) ∧
    ((lengths P).card < P.card ↔ OnRound P ∨ WithCentre P) ∧
    (¬OnRound P → ¬WithCentre P → ThinCircles P ∧ BoundedPairs P k ∧
      P.card * (P.card - 1) ≤ k * (lengths P).card) := by
  rcases h with ⟨ho,hc⟩|⟨ho,hc⟩|⟨ht,hb,hl⟩
  · have hw := round_not_centred (by omega) ho
    simp [ho,hw,hc]
    omega
  · have hw : ¬ OnRound P := fun hh => round_not_centred (by omega) hh ho
    simp [ho,hw,hc]
    omega
  have hs := count_large hk (by omega) hl
  obtain ⟨ho,hw⟩ := thin_excludes (by omega) ht
  simp [ho,hw,ht,hb,hl]
  omega

end Chord

end Directions
