/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.CoarseFlight

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Three non-collapse scales suffice for central flatness
-/

namespace Coarse

variable {G : ℝ → ℝ} {A B X Y H p q r t u v x y s d e h η ε δ ζ τ σ ρ S : ℝ}
  {T : Table} {f : ℕ → ℝ} {i j k a b n m w l z Q N U : ℕ}


theorem center_flat (h : Center a n b m τ) (hs : T.Sample a n H)
    (hf : T.Fine a n δ) (hδ : δ ≤ τ^2/4)
    (h₁ : Spread T.f a n (τ^2/4) σ) (hσ : 0 < σ)
    (h₂ : Spread T.f a n (anchorWidth τ U) ρ) (hρ : 0 < ρ)
    (h₃ : Spread T.f a n (allowance τ Q) η)
    (hN : 1 ≤ τ^2/4*n) (hN' : 1 ≤ allowance τ Q*n)
    (hU : 0 < U) (hu : 1 ≤ U*σ) (hm : 6*U ≤ m)
    (hQ : 0 < Q) (hq : 1 ≤ Q*ρ)
    (he : 200*T.E a n ≤ anchorWidth τ U*discount l)
    (he' : moveCost l H*T.E a n ≤ allowance τ Q)
    (hl : 16*discount l ≤ min σ η) : flat T.f b m ≤ 51*τ := by
  have hsec := central_second h hs hf hδ h₁ hσ h₂ hρ h₃ hN hN' hU hu hm hQ hq he he' hl
  have hxy := h.central_pos h₁ (h.frame T.mono h₁ hσ) hσ
  have hbound := flat_of_cdf hf h.inside h.pos_n h.pos hxy hsec
  rw [h.ratio] at hbound
  apply le_of_mul_le_mul_left _ h.pos_ratio
  linarith only [hbound,hδ]

theorem nat_cover (hx : 0 < x) : ∃ r : ℕ, 0 < r ∧ 1 ≤ (r:ℝ)*x := by
  obtain ⟨r,hr⟩ := exists_nat_gt (1/x)
  exact ⟨r,Nat.cast_pos.mp ((one_div_pos.mpr hx).trans hr),
    ((div_lt_iff₀ hx).mp hr).le⟩

theorem nat_bound (hx : 0 < x) : ∃ N : ℕ, ∀ n ≥ N, 1 ≤ x*(n:ℝ) := by
  obtain ⟨r,_,hr⟩ := nat_cover hx
  refine ⟨r,fun n hn => ?_⟩
  rw [mul_comm]
  exact hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hx.le)

theorem spread_choice (hc : NoCollapse) (hH : 1 ≤ H) (hη : 0 < η) :
    ∃ σ δ : ℝ, ∃ N : ℕ, 0 < σ ∧ 0 < δ ∧
      ∀ {T : Table} {a n : ℕ} {r : ℝ}, N ≤ n → T.Sample a n H → T.Fine a n r →
        T.E a n ≤ r → r ≤ δ → Spread T.f a n η σ := by
  obtain ⟨σ,δ,N,hσ,hδ,hw⟩ := hc H η hH hη
  refine ⟨σ,δ,N,hσ,hδ,?_⟩
  intro T a n r hn hs hf he hr
  exact hw hn hs (fun x => (hf x).trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)))
    (he.trans hr)

theorem ratio_choice (he : 0 < ε) :
    ∃ z : ℕ, 100 ≤ z ∧ 51*(1/(2*(z:ℝ)+1)) ≤ ε := by
  obtain ⟨z,hz⟩ := exists_nat_gt (max (100:ℝ) (51/ε))
  obtain ⟨hz,hz'⟩ := max_lt_iff.mp hz
  refine ⟨z,?_,?_⟩
  · exact_mod_cast hz.le
  · rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity : (0:ℝ)<2*(z:ℝ)+1)]
    linarith only [(div_lt_iff₀ he).mp hz',he]


end Coarse

end Directions.BandGap.Lift.Polar
