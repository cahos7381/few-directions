/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedLast
/-!
# The geometry of every extra count above the largest admissible order
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q : Finset ℂ} {p : ℂ}

def Polar (P : Finset ℂ) (t : ℕ) : Prop :=
  ∃ (F : PlaneMap) (p : ℂ), Twin.Valid t p ∧ P.image F ⊆ Twin.config t p

theorem boundary_sub (hb : OddBoundary Q p t) (ht : 40<t)
    (hg : General Q) (he : Even t) (hc : Q.card=t+1) :
    Twin.Valid t p ∧ Q⊆Twin.config t p := by
  rcases hb with ⟨A,hm,ha⟩|⟨hv,x,_,hm⟩
  · have hlo := card_insert_le p A
    have hA : A=roots t :=
      eq_of_subset_of_card_le ha.sub (by rw [card_roots ha.pos,←hm] at *;omega)
    subst A
    have hv : Solo.Valid t p := ⟨by omega,ha.off,by rw [hm] at hg;exact hg,ha.contacts⟩
    exact ⟨hv.both he,by rw [hm];exact subset_insert ..⟩
  exact ⟨hv,by rw [hm];exact erase_subset ..⟩

theorem four_possible (h : FourEllipse K n) : Possible K n 4 := by
  obtain ⟨t,ha,h⟩ := h
  refine .inr (.inr ⟨t,ha,?_⟩)
  exact h.imp (fun ho => ⟨le_rfl,ho⟩) (fun ho => ⟨rfl,ho⟩)

theorem polar_four (hg : General P) (hp : Over K P) (hn : 10^6≤P.card)
    (hu : ∀ r, Admissible K r → r<P.card) (hm : (lines P).card+4=2*P.card)
    (ha : ∃ F : PlaneMap, Alternatives (P.image F)) (hb : ¬Possible K P.card 4) :
    Odd P.card ∧ Polar P (P.card-1) := by
  have ho : Odd P.card := by
    rcases Nat.even_or_odd P.card with he|h
    · exact (hb (.inr (.inl ⟨rfl,even_iff_two_dvd.mp he⟩))).elim
    exact h
  refine ⟨ho,?_⟩
  obtain ⟨F,hF⟩ := ha
  have hc := card_image_of_injective P F.injective
  have hl := card_lines_affine F P
  have hg' := hg.image_affine F
  rcases hF with hd|hr|hh|⟨p,t,hp'⟩
  · have he : EllipseOrCentre P := ⟨F,fun _ hx => hd _ (mem_image_of_mem F hx)⟩
    rcases he.cases with he|⟨p,hp',he⟩
    · exact (hb (four_possible (four_ellipse hp he (by omega) ho hm))).elim
    have := hu _ (pentagon_admissible hg hp hp' he (by omega) hm ho).2
    omega
  · have ht := para_lower hr
    rw [←card_lines] at ht
    omega
  · have ht := hyperbola_even hg' (by omega) (by omega) hh
    rw [hc] at ht
    exact (Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr ht)).elim
  have ho' : Odd (P.image F).card := by rwa [hc]
  obtain ⟨ht,hq⟩ := hp'.odd_boundary hg' (by omega) (.inl ho') (by omega)
  have he := boundary_order hq ht hg' ho'
  rw [hc] at he
  rcases he with e|e
  · have ht' : Even t := by rw [even_iff_two_dvd];rw [Nat.odd_iff] at ho;omega
    refine ⟨F,p,?_⟩
    rw [←e]
    exact boundary_sub hq ht hg' ht' (by omega)
  exact (hb (four_possible ⟨6,six_admissible K,.inl ⟨by decide,by omega⟩⟩)).elim

theorem polar_five (hg : General P) (hp : Over K P) (hn : 10^6≤P.card)
    (hu : ∀ r, Admissible K r → r<P.card) (hm : (lines P).card+s=2*P.card)
    (ha : ∃ F : PlaneMap, Alternatives (P.image F)) (hb : ¬Possible K P.card s)
    (hs : 5≤s) :
    s=6 ∧ Even P.card ∧ Polar P (P.card-2) := by
  obtain ⟨F,hF⟩ := ha
  have hc := card_image_of_injective P F.injective
  have hl := card_lines_affine F P
  have hg' := hg.image_affine F
  rcases hF.five hg' (by omega) (by omega) with hd|⟨p,t,ho,_⟩
  · have he : EllipseOrCentre P := ⟨F,fun _ hx => hd _ (mem_image_of_mem F hx)⟩
    rcases spectrum_disc hp hg he (by omega) (by omega) with
      ⟨k,t,hk,ha,hn',hm'⟩|⟨q,r,⟨_,_,_,hn',_⟩,ha⟩
    · exfalso
      apply hb
      have ht := ha.1
      refine .inr (.inr ⟨t,ha,.inl ⟨by omega,
        (offset_iff (by omega) (by omega)).mpr ⟨k,hk,hn',?_⟩⟩⟩)
      rw [Nat.sub_mul,one_mul,mul_assoc]
      have := Nat.le_mul_of_pos_left t hk
      omega
    have := hu _ ha
    omega
  obtain ⟨he,hv⟩ := ho.twin hg' (by omega) (by omega)
  have h₁ := hv.direction_count
  have h₂ := hv.card
  rw [←he,hl,hc] at h₁
  rw [←he,hc] at h₂
  refine ⟨by omega,by rw [h₂];exact hv.even.add (by decide),F,p,?_⟩
  rw [h₂,Nat.add_sub_cancel]
  exact ⟨hv,he.subset⟩

theorem Five.polar (h : Five) :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N≤P.card →
      ∀ K : IntermediateField ℚ ℝ, Over K P → (∀ t, Admissible K t → t<P.card) →
      ∀ s, 3≤s → (lines P).card+s=2*P.card → ¬Possible K P.card s →
        (s=4 ∧ Odd P.card ∧ Polar P (P.card-1)) ∨
        (s=6 ∧ Even P.card ∧ Polar P (P.card-2)) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨max N (10^6),?_⟩
  intro P hg hn K hp hu s hs hm hb
  have h₃ : s≠3 := fun e => hb (.inl e)
  have ha := hN P hg (by omega) (by omega)
  by_cases h₄ : s=4
  · subst s
    exact .inl ⟨rfl,polar_four hg hp (by omega) hu hm ha hb⟩
  exact .inr (polar_five hg hp (by omega) hu hm ha hb (by omega))

theorem Five.last_polar (h : Five) :
    ∃ N : ℕ, ∀ t : ℕ, N≤t → 6∣t → ∀ w : ℂ, IsPrimitiveRoot w t →
      ∀ r, 1≤r → r≤2 → ∀ P : Finset ℂ, P.card=t+r → General P →
        Over (realCyclo w) P → ((lines P).card=2*t-2 ↔ Polar P t) := by
  obtain ⟨N,hN⟩ := h.polar
  obtain ⟨M,hM⟩ := h.last_minimum
  refine ⟨max N (max M 6),?_⟩
  intro t hn hd w hw r hr hr' P hc hg hp
  have hL := largest_trace (by omega) (even_iff_two_dvd.mpr (by omega)) hw
  constructor
  · intro hm
    have hu : ∀ s, Admissible (realCyclo w) s → s<P.card :=
      fun s ha => lt_of_le_of_lt (hL.upper _ ha) (by omega)
    have hb : ¬ Possible (realCyclo w) P.card (2*r+2) := by
      rw [hc,trace_possible (by omega) hd hw hr hr']
      omega
    rcases hN P hg (by omega) _ hp hu (2*r+2) (by omega) (by omega) hb with
      ⟨he,_,h⟩|⟨he,_,h⟩
    · rwa [show P.card-1=t by omega] at h
    rwa [show P.card-2=t by omega] at h
  rintro ⟨F,p,hv,hs⟩
  have hu := card_le_card (codes_mono hs)
  rw [←card_lines,←card_lines,card_lines_affine] at hu
  have h₁ := hv.direction_count
  rw [hv.card] at h₁
  obtain ⟨_,_,_,_,hmin⟩ := hM t (by omega) hd w hw
  have := (hmin r hr hr').1.2 (show FrameCount (realCyclo w) (t+r) (lines P).card from
    ⟨P,hc,no_three_iff.mpr hg,hp,card_slopes P⟩)
  omega

end Directions.BandGap.Lift.Drop

