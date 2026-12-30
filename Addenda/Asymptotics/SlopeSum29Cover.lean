module

public import Addenda.Asymptotics.SlopeSum29Magnify

/-!
# Reading all short rank windows in the same alphabet

The choice of alphabet and magnification does not depend on the center.
Most long edges have a slow center by the rank budget.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.SlopeSum

open scoped Classical Pointwise

open BandGap.Escape28.Clock BandGap.Escape28.Clock.Focus

variable {S T A B U V X Y F : Finset ℝ} {x y a b t u v g : ℝ}
    {L K M N n r q C H R i j : ℕ}


open Steps Burst

theorem Slow.covers (h : Approx S Y F C n) (hs : Scale Y F H R g)
    {p : ℕ} (hp : 2 ≤ p) (hk : Ready Y g p K)
    {f : Fin r → ℝ} (hf : ∀ a ∈ palette Y F g, ∃ i, f i = (p:ℝ)/g*a)
    (hx : x ∈ S) (hl : Slow S (S+Y) L x) (hr : 4*(L*M+1) ≤ R) :
    Covers S f K M ((p:ℝ)/g) x := by
  intro i hi hu hv
  obtain ⟨ha,ha'⟩ := dir_spec (Nat.lt_of_succ_lt hi)
  obtain ⟨hb,hb'⟩ := dir_spec hi
  have hr' : 2*(L*M+1) ≤ R := by omega
  have h₁ := hl.distance h hs hx ha (by omega) (by omega) hr'
  have h₂ := hl.distance h hs hx hb (by omega) (by omega) hr'
  refine expansion h hs hp hk hf (h.diff _ hb _ ha) (delta_pos hi).le ?_
  have he : (4:ℝ)*(L*M+1:ℝ) ≤ R := by exact_mod_cast hr
  linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2,mul_le_mul_of_nonneg_right he hs.pos.le]

variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)}

def rate (q C : ℕ) := 4*q*C

theorem slower (hp : Wiring.Regular P) (he : E ⊆ Sectors.pairs P)
    (hC : 0 < C) (q : ℕ) (hu : U.card ≤ C*P.card) :
    ∃ G ⊆ E, 2*q*E.card ≤ 2*q*G.card+P.card^2 ∧
      ∀ e ∈ G, Slow (slopeSet P) U (rate q C) (angle e) := by
  let I := strained (slopeSet P) U (rate q C)
  let A := E.filter fun e => tick P e.1 e.2 ∈ I
  have hs : A ⊆ E := filter_subset ..
  have hh := bounded_ticks (I:=I) hp (hs.trans he) (fun _ hx => (mem_filter.mp hx).2)
  have ht : 2*q*I.card ≤ P.card := by
    have hw : 4*q*C*I.card ≤ 2*(C*P.card) :=
      (few_strained U (slopeSet P) (rate q C)).trans (Nat.mul_le_mul_left _ hu)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*C by positivity)
    linarith only [hw]
  refine ⟨E \ A,sdiff_subset,?_,?_⟩
  · linarith only [Nat.mul_le_mul_left (2*q) hh,Nat.mul_le_mul_left P.card ht,
      congrArg (2*q * ·) (card_sdiff_add_card_eq_card hs)]
  intro e hx
  obtain ⟨hx,hy⟩ := mem_sdiff.mp hx
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (he hx)
  obtain ⟨h₃,h₄⟩ := mem_product.mp h₁
  exact slow (slope_mem h₃ h₄ h₂) (fun h => hy (mem_filter.mpr ⟨hx,h⟩))

theorem letters (h : Approx S Y F C n) (hs : Scale Y F H R g) (p : ℕ) :
    ∃ f : Fin (slots C H) → ℝ, ∀ a ∈ palette Y F g, ∃ i, f i = (p:ℝ)/g*a := by
  obtain ⟨v,hv⟩ := enumerate (palette_size h hs)
  refine ⟨fun i => (p:ℝ)/g*v i,fun a ha => ?_⟩
  obtain ⟨i,hi⟩ := hv a ha
  exact ⟨i,congrArg ((p:ℝ)/g*·) hi⟩

end Directions.SlopeSum
