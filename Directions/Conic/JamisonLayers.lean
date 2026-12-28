module

public import Directions.Conic.PetalArithmetic

/-!
# The exact spectrum of enclosing orders on an ellipse and local stability
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


/-- No condition on an adjacent pair is needed for the order spectrum. -/
theorem jamison_ellipse_orders (hn : 5≤n) (hm : m+5≤2*n) :
    (∃ P : Finset ℂ, P.card=n ∧ (lines P).card=m ∧ ExactOrder P N) ↔
      (N=m ∧ n≤m) ∨ (m<N ∧ ∃ h k, 2≤k ∧ m=(2*k-1)*h ∧ 2*n≤m+h ∧ h∣N) := by
  constructor
  · rintro ⟨P,rfl,rfl,he⟩
    have hf := he.fits
    have hl := hf.count he.1
    have hh := hf.ellipse he.1
    have hb : P.card≤(lines P).card := by
      obtain ⟨L,-,-,-,hi⟩ := Wiring.Local.shear_zero P
      have hv := n_lower (P:=P.image L) ⟨hh.general.image_affine L,hi⟩
        (by rw [card_image_of_injective _ L.injective];omega)
      rwa [card_image_of_injective _ L.injective,card_lines,card_codes_affine,←card_lines] at hv
    rcases hl.eq_or_lt with h|h
    · exact .inl ⟨h.symm,hb⟩
    have ho : ¬FitsOrder P (lines P).card := fun hx => h.not_ge (he.min (by omega) hx)
    obtain ⟨F,A,H,X,f⟩ := Petals.frame hh hm ho
    obtain ⟨-,hk,-,hs,hs'⟩ := f.counts
    exact .inr ⟨h,_,_,hk,hs,by omega,f.factor hn he.1 hf⟩
  rintro (⟨rfl,hs⟩|⟨ha,h,k,hk,he,hb,hd⟩)
  · obtain ⟨P,hp,-,-,hc,-,hf⟩ := realized_polygon hn hs (by omega) (k:=0) (by omega)
    exact ⟨P,hp,hc,hf⟩
  obtain ⟨P,hp,-,hc,hf⟩ := (counts_of_factor he hk hm hb).realize hn hm ha hd
  exact ⟨P,hp,hc,hf⟩

/-- Exactly which direction counts allow failure of the regular m-gon conclusion? -/
theorem jamison_ellipse_obstruction (hn : 5≤n) (hm : m+5≤2*n) :
    (∃ P : Finset ℂ, P.card=n ∧ OnEllipse P ∧ (lines P).card=m ∧
      ¬∃ F : PlaneMap, P.image F⊆roots m) ↔
    ∃ p, Nat.Prime p ∧ Odd p ∧ p∣m ∧ 2*n≤m+m/p := by
  constructor
  · rintro ⟨P,rfl,he,rfl,hf⟩
    obtain ⟨_,_,_,_,f⟩ := Petals.frame he hm hf
    exact f.counts.prime
  rintro ⟨p,hp,ho,hd,hb⟩
  obtain ⟨_,_,hc⟩ := of_prime hm hp ho hd hb
  exact hc.obstruct hn hm

/-- One choice of parameters works for *all* consecutive pairs. -/
theorem jamison_layer_stability (hn : 5≤P.card) (he : OnEllipse P)
    (hs : Set.InjOn Complex.re ↑P) (hm : (lines P).card+5≤2*P.card)
    (hf : ¬FitsOrder P (lines P).card) :
    ∃ h k r, Counts P.card (lines P).card h k r ∧
      (∀ N, 0<N → FitsOrder P N → h∣N ∧ (lines P).card+h≤N) ∧
      ∀ i, i+1<(lines P).card → P.card≤k*vacancies P i ∧
        2*P.card+r≤(lines P).card+vacancies P i ∧
        (vacancies P i+r<2*h → Form P h k) := by
  obtain ⟨_,_,_,_,f⟩ := Petals.frame he hm hf
  exact ⟨_,_,_,f.counts,fun _ => f.order hn,f.uniform ⟨he.general,hs⟩⟩

/-- A form permits arbitrary deletions within its prescribed budget. -/
theorem jamison_layer_deletions (hn : 5≤P.card)
    (hc : Counts P.card m h k r) (hm : m+5≤2*P.card)
    (hg : ‖g‖=1) (hd : Distinct (g^h) (2*k)) (hs : P.image F⊆layers g h k) :
    (lines P).card=m ∧ ¬FitsOrder P m ∧
      ∀ N, 0<N → (FitsOrder P N ↔ h∣N ∧ g^N=1) := by
  have f : Sample (P.image F) g h k r :=
    ⟨hg,hd,hc.2.1,hc.thick hm,hs,by rw [card_image_of_injective _ F.injective,hc.2.2.1]⟩
  refine ⟨by rw [card_lines,←card_codes_affine F,f.count,hc.2.2.2.1],?_,fun _ => f.order_iff rfl hn⟩
  intro hf
  have := hc.n_le
  have hw := (f.high rfl hn (by omega) hf).2
  rw [hc.cost] at hw
  have := hc.1
  omega

end Directions
