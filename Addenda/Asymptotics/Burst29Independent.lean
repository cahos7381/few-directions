module

public import Addenda.Asymptotics.Burst29Free

/-!
# Bounded integer relations fail in almost every light neighborhood

All parameters are uniform over the point set and scale. The number of
gaps and the bound on integer coefficients are fixed before the window
radius and separation margin are chosen.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Burst

open scoped Classical

variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {e f : ℂ × ℂ} {x y z : ℂ}
    {μ d : ℝ} {B D H A L R T k q n M K i j : ℕ}

theorem Light.scale {S : Finset ℝ} {c : ℝ} (h : Light S H μ d) (hc : 1 ≤ c) :
    Light S H (c*μ) d := by
  apply le_trans _ h
  apply card_le_card
  intro a ha
  obtain ⟨ha,hh⟩ := mem_filter.mp ha
  rw [mul_assoc,abs_mul,abs_of_nonneg (zero_le_one.trans hc)] at hh
  exact mem_filter.mpr ⟨ha,(le_mul_of_one_le_left (abs_nonneg _) hc).trans hh⟩

theorem Long.grow (h : Long P B e) (hb : 0 < B) (h' : B ≤ K) : Long P K e := by
  refine ⟨h.mem,le_trans ?_ h.span⟩
  unfold τ
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr h') (by norm_num))

theorem independent (H r : ℕ) (hl : 0 < L) (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) :
    ∃ M K N : ℕ, 0 < M ∧ 0 < K ∧ 0 < N ∧
    ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B →
      N ≤ P.card → (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ μ : ℝ, 0 < μ → μ ≤ B*(P.card:ℝ) →
      ∀ E : Finset (ℂ × ℂ), (∀ e ∈ E, Long P B e ∧ |angle e| ≤ B ∧
        Light (slopeSet P) H μ (angle e) ∧ ¬Found (slopeSet P) μ (angle e) r L M K) →
        q*E.card < P.card^2 := by
  induction r generalizing q with
  | zero =>
    refine ⟨1,1,1,by decide,by decide,by decide,fun P _ _ hn _ _ μ _ _ E he => ?_⟩
    have h : E = ∅ := eq_empty_iff_forall_notMem.mpr fun e hx =>
      (he e hx).2.2.2 (Found.zero ..)
    rw [h,card_empty,mul_zero]
    exact pow_pos hn _
  | succ r ih =>
    have hq' : 0 < 2*q := by positivity
    obtain ⟨M,K,N,hr,hk,hN,h⟩ := ih hq'
    let C := K*L
    have hC : 0 < C := Nat.mul_pos hk hl
    have hCB : B ≤ C*B := Nat.le_mul_of_pos_left _ hC
    obtain ⟨M',J,N',hr',hj,h'⟩ :=
      few_light (Code r L) H hd (show 0 < C*B by positivity) hq'
    have hj' : 0 < J := by omega
    refine ⟨M+M',J*(K*L),N+N',by omega,by positivity,by omega,
      fun P hp hP hn hm hc μ hμ hμ' E he => ?_⟩
    let F := E.filter fun e => Found (slopeSet P) μ (angle e) r L M K
    have hf : F ⊆ E := filter_subset ..
    have hu : 2*q*(E \ F).card < P.card^2 := by
      apply h P hp hP (by omega) hm hc μ hμ hμ'
      intro e hx
      obtain ⟨hx,hh⟩ := mem_sdiff.mp hx
      obtain ⟨h₁,h₂,h₃,_⟩ := he e hx
      exact ⟨h₁,h₂,h₃,fun hh' => hh (mem_filter.mpr ⟨hx,hh'⟩)⟩
    have hcb : (B:ℝ) ≤ ↑(C*B) := by exact_mod_cast hCB
    have hP' : Bounded P (C*B) :=
      fun x hx => ⟨(hP x hx).1.trans hcb,(hP x hx).2.trans hcb⟩
    have hs : (C:ℝ)*μ ≤ ↑(C*B)*(P.card:ℝ) := by
      rw [Nat.cast_mul C B,mul_assoc]
      exact mul_le_mul_of_nonneg_left hμ' (Nat.cast_nonneg _)
    have hv : 2*q*F.card < P.card^2 := by
      apply h' P hp hP' (by omega) hm hc _ (by positivity) hs
      intro e hx
      obtain ⟨hx,hw⟩ := mem_filter.mp hx
      obtain ⟨h₁,h₂,h₃,h₄⟩ := he e hx
      exact ⟨Long.grow h₁ hb hCB,h₂.trans hcb,h₃.scale (Nat.one_le_cast.mpr hC),
        hw.cover hl hk hj' hμ h₄⟩
    linarith only [hu,hv,congrArg (q * ·) (card_sdiff_add_card_eq_card hf)]

end Directions.BandGap.Escape28.Clock.Burst
