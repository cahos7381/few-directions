/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCMany

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! Sharp lower coefficient for a fixed number of independent translations. -/

open Real
open IntermediateField
variable {d H n D P : ℕ} {q : ℂ} {v : Fin d → ℂ}

variable {ε a : ℝ}

theorem rank_trade (hq : q≠0) (hi : IsAlgebraic ℚ q) (he : 0<ε) (d L : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ {A : Finset ℂ} {e : ℕ} {v : Fin d → ℂ},
      A.Nonempty → Action A e q → LinearIndependent ℚ⟮q⟯ v → (∀ i, Step A (L*e) (v i)) →
      (A.card:ℝ)*(d*log (weightedMass q)-ε) ≤ (e:ℝ)*(log A.card+C) := by
  obtain ⟨H₀,h₀⟩ := digits_lower_algebraic q hi
  let H := max 2 H₀
  have hH : 2≤H := le_max_left _ _
  obtain ⟨D,c,hD,hf⟩ := algebraic_frames hq hi H hH
  obtain ⟨n,hn,hl⟩ := ((eventually_ge_atTop 1).and ((log_block (D^d) (c*d)).eventually
    (gt_mem_nhds he))).exists
  have hp : 0<(n:ℝ) := by positivity
  have hv : log ((D^d:ℕ):ℝ)+((c*d:ℕ):ℝ)*log (n+1:ℝ)+(D^d:ℕ) < ε*n := (div_lt_iff₀ hp).mp hl
  refine ⟨((D^d:ℕ):ℝ)+((digits H q n).card^d:ℕ)*d*((H:ℝ)*L+4),by positivity,?_⟩
  intro A e v ha hd ht hs
  have h := block_many (coordinates ht).some (hf n hn).some hD hH (h₀ H (le_max_right _ _) n)
    ha hd hs
  apply le_of_mul_le_mul_left _ hp
  rw [Nat.cast_mul L] at h
  linarith only [h,mul_le_mul_of_nonneg_left hv.le (Nat.cast_nonneg A.card)]

theorem rank_lower (hq : q≠0) (hi : IsAlgebraic ℚ q)
    (ha : a < d*log (weightedMass q)) (L : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ {A : Finset ℂ} {e : ℕ} {v : Fin d → ℂ}, A.card=k →
      Action A e q → LinearIndependent ℚ⟮q⟯ v → (∀ i, Step A (L*e) (v i)) →
      a < (e:ℝ)*log k/k := by
  let ε := (d*log (weightedMass q)-a)/2
  have hε : 0<ε := by unfold ε;linarith
  obtain ⟨C,hC,h⟩ := rank_trade hq hi hε d L
  have hl : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hl.eventually (eventually_gt_atTop (a*C/ε))]
    with k hk hu A e v hA hd ht hs
  have hp : 0<(k:ℝ) := by positivity
  have hn : 0<log k := log_pos (by exact_mod_cast (show 1<k by omega))
  have hv := h (card_pos.mp (by omega)) hd ht hs
  rw [hA,show (d:ℝ)*log (weightedMass q)-ε = a+ε by unfold ε;ring] at hv
  have hy : a*C < log k*ε := (div_lt_iff₀ hε).mp hu
  rw [lt_div_iff₀ hp]
  apply lt_of_mul_lt_mul_right _ (show 0≤log k+C by positivity)
  linarith only [mul_lt_mul_of_pos_right hy hp,mul_le_mul_of_nonneg_right hv hn.le]

end LocalSize

end ComplexGap

end Directions.Critical
