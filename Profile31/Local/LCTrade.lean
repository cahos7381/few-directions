/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCScale
public import Profile31.Fibres.FibreNormal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! Fixed-parameter lower bound. The leading logarithmic term
is charged only to the linear part of the affine generator. -/

open Real

variable {A : Finset ℂ} {q t : ℂ} {e r : ℕ} {ε : ℝ}

theorem unit_trade (hq : q≠0) (hi : IsAlgebraic ℚ q) (he : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {A : Finset ℂ} {e r : ℕ},
      A.Nonempty → Action A e q → Step A r 1 →
      (A.card:ℝ)*(log (weightedMass q)-ε) ≤ (e:ℝ)*log A.card+C*(r+(e:ℝ)) := by
  obtain ⟨H₀,h₀⟩ := digits_lower_algebraic q hi
  let H := max 2 H₀
  have hH : 2≤H := le_max_left _ _
  obtain ⟨D,c,hD,hf⟩ := algebraic_frames hq hi H hH
  obtain ⟨n,hn,hl⟩ := ((eventually_ge_atTop 1).and ((log_block D c).eventually
    (gt_mem_nhds he))).exists
  have hp : 0<(n:ℝ) := by positivity
  have hv : log D+c*log (n+1:ℝ)+D < ε*n := (div_lt_iff₀ hp).mp hl
  let B := (digits H q n).card
  refine ⟨(D:ℝ)+B*(H+4:ℝ),by positivity,?_⟩
  intro A e r ha hd hs
  have h := at_scale (hf n hn).some hD hH (h₀ H (le_max_right _ _) n) ha hd hs
  apply le_of_mul_le_mul_left _ hp
  unfold B
  have hh := mul_le_mul_of_nonneg_left hv.le (Nat.cast_nonneg A.card)
  have ht : 0 ≤ (n:ℝ)*(D*r+(digits H q n).card*(H*(e:ℝ)+4*r)) := by positivity
  linarith only [hh,h,ht]

theorem affine_trade (hq : q≠0) (hi : IsAlgebraic ℚ q) (he : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {A : Finset ℂ} {e r : ℕ} {t : ℂ},
      A.Nonempty → Action A e q → t≠0 → Step A r t →
      (A.card:ℝ)*(log (weightedMass q)-ε) ≤ (e:ℝ)*log A.card+C*(r+(e:ℝ)) := by
  obtain ⟨C,hC,h⟩ := unit_trade hq hi he
  refine ⟨C,hC,?_⟩
  intro A e r t ha hd ht hs
  let u := fun x => x/t
  have hu : Function.Injective u := fun _ _ hh => (div_left_inj₀ ht).mp hh
  obtain ⟨b,_,hd⟩ := hd
  have h₁ : Step (A.image u) r 1 :=
    Fibres.transport hu (by intro x; unfold u;rw [add_div,div_self ht]) hs
      (fun _ _ hh => add_right_cancel hh)
  have h₂ : Action (A.image u) e q :=
    ⟨b/t,hq,Fibres.transport hu (by intro x;unfold u;ring) hd
      (fun _ _ hh => mul_left_cancel₀ hq (add_right_cancel hh))⟩
  simpa only [card_image_of_injective _ hu] using h (ha.image u) h₂ h₁

end LocalSize

end ComplexGap

end Directions.Critical
