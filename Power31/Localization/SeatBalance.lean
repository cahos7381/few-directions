/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatOrient

/-!
# A single true label with many observations on both sides
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver.Selection

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F G Z U₀ V₀ : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A d J B W I b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Angles Shelves
variable {α β : Type*} {z : ℂ} {r₀ : ℝ}

def whole (P : Finset ℂ) := (slopeSet P).card+1

theorem label_zero (he : e ∈ P.offDiag) : time P e/whole P=0 :=
  Nat.div_eq_of_lt (Nat.lt_succ_of_lt (Angles.label_bound he))

def Raised (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (m : ℕ) (up : Bool) (e : ℂ × ℂ) :=
  m < (portion P E (whole P) e up).card

theorem blocked_end (hc : Rank.Projection.Clean P) (he : ∀ e ∈ E, Angles.Short P K e)
    (m : ℕ) (up : Bool) :
    (E.filter fun e => ¬Raised P E m up e).card ≤ (m+K)*P.card := by
  apply card_le_mul_card_image_of_maps_to (f:=Prod.snd)
  · exact fun _ h => (mem_offDiag.mp (he _ (mem_filter.mp h).1).1).2.1
  intro y _
  apply portion_fiber (up:=up) (S:=whole P) hc he
  · exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  · exact fun _ h => le_of_not_gt (mem_filter.mp (mem_filter.mp h).1).2
  intro f hf g hg
  obtain ⟨hf,hy⟩ := mem_filter.mp hf
  obtain ⟨hg,hy'⟩ := mem_filter.mp hg
  exact Prod.ext (hy.trans hy'.symm) ((label_zero (he f (mem_filter.mp hf).1).1).trans
    (label_zero (he g (mem_filter.mp hg).1).1).symm)

theorem balanced (hc : Rank.Projection.Clean P) (he : ∀ e ∈ E, Angles.Short P K e)
    (hd : Dense P d E) (hn : 16*d*K ≤ P.card) (hd' : 0 < d) (hk : 0 < K) :
    ∃ s, 0 < s ∧ P.card ≤ 2*(16*d)*s ∧
      ∃ G ⊆ E, Dense P (2*d) G ∧ ∀ e ∈ G, Plentiful P E (whole P) (2*s) e := by
  let s := P.card/(16*d)
  have hh : 0 < 16*d := by positivity
  have hs : K ≤ s := (Nat.le_div_iff_mul_le hh).mpr (by rwa [mul_comm])
  have hs' : 16*d*s ≤ P.card := Nat.mul_div_le _ _
  have hm : P.card ≤ 2*(16*d)*s := by
    have h₁ := Nat.mod_lt P.card hh
    have h₂ : P.card%(16*d)+16*d*s=P.card := Nat.mod_add_div ..
    have h₃ := Nat.le_mul_of_pos_right (16*d) (hk.trans_le hs)
    rw [mul_assoc]
    omega
  have h₁ : 4*d*(2*s+K) ≤ P.card := by
    apply le_trans _ hs'
    calc
      _ ≤ 4*d*(2*s+s) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hs _)
      _ ≤ _ := by nlinarith
  have h (up : Bool) : Saves P (4*d) E (Raised P E (2*s) up) := by
    apply (Nat.mul_le_mul_left _ (blocked_end hc he (2*s) up)).trans
    rw [←mul_assoc,sq]
    exact Nat.mul_le_mul_right _ h₁
  obtain ⟨G,hg,hg',hp⟩ := hd.select (h false) (h true)
  refine ⟨s,hk.trans_le hs,hm,G,hg,hg',fun e he up => ?_⟩
  cases up
  · exact (hp e he).1
  exact (hp e he).2

theorem label_fibers (hc : Rank.Projection.Clean P) (he : ∀ e ∈ G, Angles.Short P K e)
    (ht : ∀ e ∈ G, time P e=t) : G.card ≤ K*(rhs G).card := by
  apply card_le_mul_card_image_of_maps_to (f:=Prod.snd)
  · exact fun _ h => mem_image_of_mem _ h
  intro y _
  let U := G.filter fun e => e.2=y
  have h₁ (e) (h : e ∈ U) : Angles.Short P K e := he _ (mem_filter.mp h).1
  have h₂ (e) (h : e ∈ U) : e.2=y ∧ Close 0 t (tick P e.1 e.2) := by
    obtain ⟨h,hy⟩ := mem_filter.mp h
    exact ⟨hy,by rw [←ht e h];exact ⟨le_rfl,le_rfl⟩⟩
  change U.card ≤ K
  simpa using short_batch hc h₁ h₂

def shearPay (D K d : ℕ) := 2*d*D*K

theorem hub (hc : Rank.Projection.Clean P) (he : ∀ e ∈ E, Angles.Short P K e)
    (hd : Dense P d E) (hn : 16*d*K ≤ P.card) (hd' : 0 < d) (hk : 0 < K)
    (hD : (lines P).card ≤ D*P.card) :
    ∃ s, 0 < s ∧ P.card ≤ 2*(16*d)*s ∧ ∃ (t : ℕ) (Y : Finset ℂ), P.card ≤ shearPay D K d*Y.card ∧
      ∀ y ∈ Y, ∃ e ∈ E, e.2 = y ∧ time P e=t ∧ Plentiful P E (whole P) (2*s) e := by
  have hp := (show 0 < 16*d*K by positivity).trans_le hn
  obtain ⟨s,hs,hs',G,hg,hg',hpl⟩ := balanced hc he hd hn hd' hk
  obtain ⟨e,h₀⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((pow_pos hp 2).trans_le hg'))
  let A := Finset.range (slopeSet P).card
  have hA : A.Nonempty := ⟨time P e,mem_range.mpr (Angles.label_bound (he _ (hg h₀)).1)⟩
  have hB : A.card ≤ D*P.card := by
    unfold A
    rw [card_range]
    rw [card_lines] at hD
    exact card_image_le.trans hD
  obtain ⟨t,_,ht⟩ := peak (A:=G) hA (time P)
    (fun _ h => mem_range.mpr (Angles.label_bound (he _ (hg h)).1))
  let U := G.filter fun e => time P e=t
  have hu : U.card ≤ K*(rhs U).card := label_fibers (t:=t) hc
    (fun _ h => he _ (hg (mem_filter.mp h).1)) (fun _ h => (mem_filter.mp h).2)
  refine ⟨s,hs,hs',t,rhs U,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hp
    rw [←sq]
    calc
      _ ≤ 2*d*G.card := hg'
      _ ≤ 2*d*(D*P.card*(K*(rhs U).card)) :=
        Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul hB hu))
      _ = _ := by unfold shearPay;ring
  intro y hy
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
  obtain ⟨hf,hf'⟩ := mem_filter.mp hf
  exact ⟨f,hg hf,rfl,hf',hpl _ hf⟩

end Directions.BandGap.Lift.TwoObserver.Selection
