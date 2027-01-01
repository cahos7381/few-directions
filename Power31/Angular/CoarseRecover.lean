/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.CoarseCDF

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# From a nearly affine CDF to a flat quantile
-/

namespace Coarse

variable {G : ℝ → ℝ} {A B X Y H p q r t u v x y s d e h η ε δ ζ τ σ ρ S : ℝ}
  {T : Table} {f : ℕ → ℝ} {i j k a b n m w l z Q N U : ℕ}


theorem cdf_chord (hb : ∀ x, 0 ≤ G x ∧ G x ≤ 1) (hxy : X < Y)
    (he : ∀ s d, 0 ≤ d → X ≤ s-d → s+d ≤ Y →
      |G (s-d)-2*G s+G (s+d)| ≤ e) :
    ∀ x, X ≤ x → x ≤ Y → |G x-G X-((x-X)/(Y-X))*(G Y-G X)| ≤ e := by
  let R := fun x => G x-G X-((x-X)/(Y-X))*(G Y-G X)
  have hs : 0 < Y-X := sub_pos.mpr hxy
  have h₁ : R X=0 := by simp [R]
  have h₂ : R Y=0 := by simp [R,div_self hs.ne']
  refine second_sup (R:=R) (d:=4) hxy.le h₁ h₂ ?_ ?_
  · intro s hl hr
    have h₃ (t : ℝ) : |G t| ≤ 1 := by
      rw [abs_of_nonneg (hb t).1];exact (hb t).2
    have h₄ : (s-X)/(Y-X) ≤ 1 := (div_le_one hs).mpr (by linarith)
    exact affine_residual (h₃ s) (h₃ X) (h₃ Y)
      (div_nonneg (sub_nonneg.mpr hl) hs.le) h₄ rfl |>.trans (by norm_num)
  intro s d hd hl hr
  have hh : R (s-d)-2*R s+R (s+d) = G (s-d)-2*G s+G (s+d) := by
    unfold R
    ring
  rw [hh]
  exact he _ _ hd hl hr

theorem flat_of_cdf (hf : T.Fine a n δ) (hi : Inside a n b m)
    (hn : 0 < n) (hm : 0 < m) (hxy : T.f b < T.f (b+m))
    (he : ∀ s d, 0 ≤ d → T.f b ≤ s-d → s+d ≤ T.f (b+m) →
      |cdf T.f a n (s-d)-2*cdf T.f a n s+cdf T.f a n (s+d)| ≤ e) :
    ((m:ℝ)/n)*flat T.f b m ≤ e+4*δ := by
  let G := cdf T.f a n
  have h₁ := cdf_chord (G:=G) (fun _ => ⟨mass_nonneg ..,mass_le_one ..⟩) hxy he
  have h₂ (i : ℕ) (hl : b ≤ i) (hr : i ≤ b+m) :
      |G (T.f i)-((i:ℝ)-a)/n| ≤ δ := by
    obtain ⟨hle,hle'⟩ := cdf_rank hf (hi.left.trans hl) (hr.trans hi.right) hn
    rw [abs_le]
    unfold G
    constructor <;> linarith only [hle,hle']
  have hp : (0:ℝ)<m := Nat.cast_pos.mpr hm
  have hp' : (0:ℝ)<n := Nat.cast_pos.mpr hn
  rw [mul_comm,←le_div_iff₀ (by positivity : 0 < (m:ℝ)/n)]
  apply flat_le
  intro j hj
  have h₃ := Nat.le_add_right b j
  have h₄ := Nat.add_le_add_left hj b
  let θ := rel T.f b m (T.f (b+j))
  let D := G (T.f (b+j))-G (T.f b)-θ*(G (T.f (b+m))-G (T.f b))
  have hd : |D| ≤ e := h₁ _ (T.mono h₃) (T.mono h₄)
  have hrel := rel_bound T.mono h₃ h₄
  have hr : |D + ((m:ℝ)/n)*(θ-j/m)| ≤ 4*δ := by
    apply affine_residual (h₂ _ h₃ h₄) (h₂ b le_rfl (by omega)) (h₂ _ (by omega) le_rfl)
      hrel.1 hrel.2
    unfold D
    push_cast
    change _ = _ - _ - θ*_
    rw [mul_sub ((m:ℝ)/n),show ((m:ℝ)/n)*(j/m)=j/n by field_simp]
    ring
  rw [le_div_iff₀ (by positivity : 0 < (m:ℝ)/n),mul_comm,
    ←abs_of_pos (show 0 < (m:ℝ)/n by positivity),←abs_mul,abs_le]
  rw [abs_le] at hd hr
  change -_ ≤ ((m:ℝ)/n)*(θ-j/m) ∧ ((m:ℝ)/n)*(θ-j/m) ≤ _
  constructor <;> linarith only [hd.1,hd.2,hr.1,hr.2]

end Coarse

end Directions.BandGap.Lift.Polar
