module

public import Addenda.Asymptotics.Power28Tight
public import Addenda.Asymptotics.Power28Labels

/-!
# Angular power bounds independent of the choice of limiting measure
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open MeasureTheory Filter
open scoped Topology

variable {P G : Finset ℂ} {B c ρ α η : ℝ} {K b H : ℕ}

theorem Scaled.fine (h : Scaled P G K (α+α)) (hK : K ≤ b)
    (hf : MeshFit B ρ α H) {j : ℕ} (hj : 8*b ≤ 2^j) : CleanAt P G α (8*mesh ρ j*B) := by
  let r := 8*mesh ρ j*B
  have hB : 0 < B := by linarith [hf.low]
  have hp := hf.pos
  have hr : 0 < r := by unfold r mesh; positivity
  have hlev : K ≤ (divisor (j+1))^8 :=
    (show K ≤ 2^j by omega).trans (((divisor_big j).trans (divisor_mono (Nat.le_succ j))).trans
      (Nat.le_self_pow (by decide) _))
  have he : (K:ℝ)*r^α ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (show (K:ℝ) ≤ (divisor (j+1):ℝ)^8 by exact_mod_cast hlev)
      (Real.rpow_nonneg hr.le α)).trans (hf.mass_at j)
  intro x hx
  apply (h x hx r hr.le).trans
  rw [Real.rpow_add hr]
  change _ ≤ 4*P.card*r^α
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (P.card:ℝ)*r^α by positivity)]

theorem Ultimately.along {Q : Finset ℂ → Prop} {S : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {R : ℝ}
    (hu : Ultimately c Q) (h : Limit S μ Λ R c) (he : ∀ i, Sample (S i) c) :
    ∀ᶠ i in atTop, Q (S i) := by
  obtain ⟨N,hN⟩ := hu
  filter_upwards [h.size.eventually (eventually_ge_atTop N)] with i hi
  exact hN _ (he i) hi

theorem angular_at {S : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {R q : ℝ} {a k : ℕ}
    (hu : Uniform c B q a) (hsp : SpatialLimit c (α+α)) (ht : Tight c H)
    (hfit : MeshFit (B+1) ρ α H) (hη : 0 < η) (he : (ρ^2)^η = (2:ℝ)⁻¹)
    (h : Limit S μ Λ R c) (hs : ∀ i, Sample (S i) c) (hk : 0 < k) :
    ∃ m : ℕ, ∀ᶠ i in atTop, ∃ T, Angular (S i) T H m η ∧ k*loss (S i) T ≤ (S i).card^2 := by
  obtain ⟨K,_,W,hw,hex⟩ := hsp _ _ _ _ h hs
  let b := 4*k+K
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨L,hL⟩ := ht b hb
  obtain ⟨r,hr,hstrip⟩ := h.sparse (show 0 < 64*b^4 by positivity)
  obtain ⟨J,h₁,h₂,h₃⟩ := pick_layer hfit.pos hfit.small (B+1) b hr
  obtain ⟨m,hm⟩ := exists_nat_gt (envelope J L η)
  refine ⟨m,?_⟩
  filter_upwards [hu.along h hs,hL.along h hs,hstrip,hex (4*b) (by positivity)]
    with i hi hli hsi hai
  have hdata : ArcData (S i) (W i) (B+1) ρ α b H :=
    ⟨hi.1.general,hi.1.size,fun x hx y hy => (hi.1.diam x hx y hy).trans (by linarith),
      hfit,(fun _ hj => (hw i).2.fine (Nat.le_add_left _ _) hfit hj),(hw i).1,hai⟩
  obtain ⟨T,hT,hvis⟩ := picker hdata hη he hi.1.cap h₁ h₂ (hsi.mono h₃) hli
  refine ⟨T,hT.mono hm.le,?_⟩
  unfold loss
  unfold b at hvis
  linarith only [hvis,Nat.zero_le (K*(visits (S i) (codes (S i) \ T)).card)]

/-- A uniform resolution exponent and angular power exponent for the class.
Only the coefficient and sample threshold depend on the loss allowance. -/
theorem uniform_angular (hc : c < 2) :
    ∃ H : ℕ, 0 < H ∧ ∃ η : ℝ, 0 < η ∧ ∀ k : ℕ, 0 < k →
      ∃ M : ℕ, 0 < M ∧ Ultimately c (fun P =>
        ∃ S, Angular P S H M η ∧ k*loss P S ≤ P.card^2) := by
  obtain ⟨B,q,a,hu⟩ := uniform hc
  obtain ⟨β,hβ,hsp⟩ := spatial_limit hc
  obtain ⟨H,hH,ht⟩ := uniform_tight hc
  let α := β/2
  have ha : 0 < α := by unfold α; positivity
  have hsp' : SpatialLimit c (α+α) := by rwa [show α+α = β by unfold α; ring]
  obtain ⟨ρ,hfit⟩ := mesh_choice (show 1 ≤ 8*(B+1) by linarith [hu.positive]) ha H
  have hp := hfit.pos
  obtain ⟨η,hη,he⟩ := half_exp (pow_pos hp 2) (pow_lt_one₀ hp.le hfit.small (by decide))
  refine ⟨H,hH,η,hη,?_⟩
  intro k hk
  let Q := fun (m : ℕ) (P : Finset ℂ) => ∃ S, Angular P S H m η ∧ k*loss P S ≤ P.card^2
  have hm : ∀ m n P, m ≤ n → Q m P → Q n P := by
    rintro m n P hmn ⟨S,hS,hl⟩
    exact ⟨S,hS.mono (Nat.cast_le.mpr hmn),hl⟩
  obtain ⟨m,N,hN⟩ := tight_of_limits hc hm
    (fun _ _ _ _ h hs => angular_at hu hsp' ht hfit hη he h hs hk)
  exact ⟨m+1,Nat.zero_lt_succ _,N,fun P h hn => hm _ _ _ (Nat.le_succ _) (hN P h hn)⟩

end Directions.BandGap.Escape28.Power28

