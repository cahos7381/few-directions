module

public import Addenda.Asymptotics.Focus29Macro
public import Mathlib.Combinatorics.Additive.RuzsaCovering
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# A bounded collection of corrections from a small mixed sumset

For a cover by translates of S-S, the elements of any single translate
differ by a member of 2S-2S. Choose the representative of each class
closest to zero so that correcting a small element never uses a large
representative.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.SlopeSum

open scoped Classical Pointwise NNRat

open BandGap.Escape28.Clock BandGap.Escape28.Clock.Focus

variable {S T A B U V X Y F : Finset ℝ} {x y a b t u v g : ℝ}
    {L K M N n r q C H R i j : ℕ}


structure Approx (S Y F : Finset ℝ) (C n : ℕ) : Prop where
  size : n ≤ C*Y.card
  fixed : F.card ≤ C
  budget : (S+Y).card ≤ C*n
  zero : 0 ∈ Y
  flip : ∀ y ∈ Y, -y ∈ Y
  diff : ∀ x ∈ S, ∀ y ∈ S, x-y ∈ Y
  correct : ∀ w ∈ Y-Y, ∃ f ∈ F, |f| ≤ |w| ∧ w-f ∈ Y
  localize : ∃ c : ℝ → ℝ, (Y.image c).card ≤ C ∧
    ∀ x ∈ Y, ∀ y ∈ Y, c x = c y → x-y ∈ Y

theorem preparation (h : U ⊆ V+X) (hX : X-X ⊆ Y) :
    ∃ c : ℝ → ℝ, (U.image c).card ≤ V.card ∧
      ∀ x ∈ U, ∀ y ∈ U, c x = c y → x-y ∈ Y := by
  have hh (w) (hw : w ∈ U) : ∃ v ∈ V, w-v ∈ X := by
    obtain ⟨v,hv,x,hx,rfl⟩ := mem_add.mp (h hw)
    exact ⟨v,hv,by rwa [add_sub_cancel_left]⟩
  choose! c hc hd using hh
  refine ⟨c,card_le_card (image_subset_iff.mpr hc),?_⟩
  intro x hx y hy he
  have hg := hd x hx
  rw [he] at hg
  simpa only [sub_sub_sub_cancel_right] using hX (sub_mem_sub hg (hd y hy))

theorem corrections {c : ℝ → ℝ}
    (hh : ∀ x ∈ U, ∀ y ∈ U, c x = c y → x-y ∈ Y) :
    ∃ F : Finset ℝ, F.card ≤ (U.image c).card ∧
      ∀ w ∈ U, ∃ f ∈ F, |f| ≤ |w| ∧ w-f ∈ Y := by
  have hv (a) (ha : a ∈ U.image c) : (U.filter fun x => c x = a).Nonempty := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  choose! f hf hm using fun a ha => (U.filter fun x => c x = a).exists_min_image
    (fun x => |x|) (hv a ha)
  refine ⟨(U.image c).image f,card_image_le,fun w hw => ?_⟩
  have ha := mem_image_of_mem c hw
  obtain ⟨hx,he⟩ := mem_filter.mp (hf _ ha)
  exact ⟨_,mem_image_of_mem f ha,hm _ ha w (mem_filter.mpr ⟨hw,rfl⟩),hh _ hw _ hx he.symm⟩

def strength (K : ℕ) := (K*K)^9*K*K+K+1

theorem prepared (hn : 0 < n) (hs : n ≤ K*S.card) (ht : n ≤ K*T.card)
    (h : (S+T).card ≤ K*n) :
    ∃ Y F : Finset ℝ, Approx S Y F (strength K) n := by
  have hs' : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le hs))
  have ht' : T.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le ht))
  let X := S-S
  let Y := X-X
  have hz : 0 ∈ X := by
    obtain ⟨s,hx⟩ := hs'
    simpa [X] using sub_mem_sub hx hx
  have hz' : 0 ∈ Y := by simpa [Y] using sub_mem_sub hz hz
  have hh : X ⊆ Y := fun x hx => by simpa [Y] using sub_mem_sub hx hz
  have ha : Y ⊆ Y-Y := fun y hy => by simpa using sub_mem_sub hy hz'
  have hY : Y-Y+S = 5 • S - 4 • S := by
    unfold Y X
    rw [show 5 = 4+1 from rfl,show 4 = 2+2 from rfl]
    simp only [sub_eq_add_neg,add_nsmul,two_nsmul,one_nsmul,neg_add,neg_neg]
    ac_rfl
  let D := (K*K)^9*K
  have hm : (Y-Y+S).card ≤ D*n := by
    rw [hY]
    have hp := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add ht' S 5 4
    have ht₀ : 0 < (T.card:ℚ≥0) := Nat.cast_pos.mpr (card_pos.mpr ht')
    rw [add_comm T S] at hp
    have h₁ : ((S+T).card:ℚ≥0) / T.card ≤ (↑(K*K):ℚ≥0) := by
      rw [div_le_iff₀ ht₀]
      exact_mod_cast h.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ht)
    have h₂ : T.card ≤ K*n := (card_le_card_add_right (s:=T) hs').trans (by rwa [add_comm T])
    have hg := hp.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _)
      (Nat.cast_le (α:=ℚ≥0) |>.mpr h₂) (by positivity) (by positivity))
    unfold D
    rw [mul_assoc ((K*K)^9)]
    exact_mod_cast hg
  have hd : D ≤ strength K := by
    have hk : 0 < K := Nat.pos_of_mul_pos_right (hn.trans_le ht)
    exact (Nat.le_mul_of_pos_right D hk).trans (by unfold D strength; omega)
  have hb : (↑(Y-Y+S).card:ℝ) ≤ (↑(strength K):ℝ)*S.card := by
    have hw : D*n ≤ strength K*S.card := by
      apply (Nat.mul_le_mul_left D hs).trans
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by unfold D strength; omega)
    exact_mod_cast hm.trans hw
  obtain ⟨V,_,hv,hu⟩ := ruzsa_covering_add hs' hb
  obtain ⟨c,hc,hf⟩ := preparation hu (show X-X ⊆ Y from Subset.rfl)
  obtain ⟨F,hF,hr⟩ := corrections hf
  have hc' : ((Y-Y).image c).card ≤ strength K := hc.trans (Nat.cast_le.mp hv)
  refine ⟨Y,F,⟨?_,hF.trans hc',?_,hz',?_,fun _ hx _ hy => hh (sub_mem_sub hx hy),
    hr,c,((card_le_card (image_mono c ha)).trans hc'),fun _ hx _ hy => hf _ (ha hx) _ (ha hy)⟩⟩
  · exact hs.trans (Nat.mul_le_mul (by unfold strength; omega)
      ((card_le_card_sub_right hs').trans (card_le_card hh)))
  · rw [add_comm]
    exact (card_le_card (add_subset_add ha (Subset.refl S))).trans
      (hm.trans (Nat.mul_le_mul_right _ hd))
  intro y hy
  obtain ⟨x,hx,z,hz,rfl⟩ := mem_sub.mp hy
  rw [neg_sub]
  exact sub_mem_sub hz hx

end Directions.SlopeSum
