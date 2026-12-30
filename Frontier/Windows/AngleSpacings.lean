/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleUnits

/-!
# An upper bound for the index distance times the horizontal ratio
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {E : Finset (ℂ × ℂ)} {A₀ r : ℝ} {W : ℕ → ℝ}

def limitRatio (A : ℝ) (q : ℕ) := A * spread A * (q:ℝ)^2

theorem spread_large (hA : 1 ≤ A₀) : 1 ≤ spread A₀ :=
  one_le_pow₀ (one_le_pow₀ (by linarith))

theorem spacing_algebra (hA : 1 ≤ A₀) (hq : 0 < q) {R₀ r₀ H₀ Δ σ : ℝ}
    (hR : 0 < R₀) (hr : r₀ ≤ R₀) (_hΔ : 0 < Δ) (hσ : 0 ≤ σ)
    (hH : 0 ≤ H₀) (h₁ : σ*r₀ ≤ A₀*Δ*R₀) (h₂ : limitRatio A₀ q*R₀ ≤ H₀*r₀) :
    (q:ℝ)^2 ≤ H₀ ∧ σ * spread A₀ ≤ Δ * H₀ / (q:ℝ)^2 := by
  have h₃ : limitRatio A₀ q ≤ H₀ :=
    le_of_mul_le_mul_right (h₂.trans (mul_le_mul_of_nonneg_left hr hH)) hR
  constructor
  · apply le_trans _ h₃
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hA (spread_large hA))
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (mul_pos (show 0 < A₀ by linarith) hR)
  calc
    _ = σ*(limitRatio A₀ q*R₀) := by unfold limitRatio;ring
    _ ≤ σ*(H₀*r₀) := mul_le_mul_of_nonneg_left h₂ hσ
    _ = H₀*(σ*r₀) := by ring
    _ ≤ H₀*(A₀*Δ*R₀) := mul_le_mul_of_nonneg_left h₁ hH
    _ = _ := by ring

theorem packed_density (hc : Rank.Projection.Clean P) (hA : 1 ≤ A₀)
    (he : E ⊆ P.offDiag) (hr : 0 < r) (hp : Packed E (spread A₀) r)
    (hq : 0 < q) (hx : (x,y) ∈ E) (ht : label P (x,y) = t)
    (hw : 0 < W t) (hd : Drift P A₀ (limitRatio A₀ q) W (x,y))
    (hn : (x,y) ∉ blind P q E) :
    ∃ b : ℝ, W t*r ≤ b ∧
      (q:ℝ)*b ≤ (aisle P (row P t) (row P t x) b).card*(W t*r) := by
  obtain ⟨u,hu,hxu,hle,h₁,h₂⟩ := hd
  obtain ⟨hx',hy,hxy⟩ := mem_offDiag.mp (he hx)
  let H := length P (x,u) y
  let σ := |tilt P t-tilt P (tick P x u)|
  rw [ht] at h₁
  obtain ⟨h₃,h₄⟩ := spacing_algebra hA hq (hr.trans_le (hp _ hx).1) hle hw
    (show 0 ≤ σ from abs_nonneg _) (Nat.cast_nonneg H) h₁ h₂
  let b := W t*r*H/(q:ℝ)^2
  have h₅ : W t*r ≤ b := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact mul_le_mul_of_nonneg_left h₃ (by positivity)
  have h₆ : σ * (spread A₀*r) ≤ b := by
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right h₄ hr.le).trans_eq (by unfold b;ring)
  have h₇ : H ≤ q*(aisle P (row P t) (row P t x) b).card := by
    apply (train_count hx hn hx' hu hxu).trans
    apply Nat.mul_le_mul_left
    apply le_trans (row_train hc he hx' hy hu hxy hxu (fun a ha => (hp a ha).2) ht)
    apply card_le_card
    intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans h₆⟩
  have h₈ : (H:ℝ) ≤ q*((aisle P (row P t) (row P t x) b).card:ℝ) := by exact_mod_cast h₇
  refine ⟨b,h₅,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ) by positivity)
  calc
    _ = W t*r*H := by unfold b;field_simp
    _ ≤ W t*r*(q*((aisle P (row P t) (row P t x) b).card:ℝ)) :=
      mul_le_mul_of_nonneg_left h₈ (by positivity)
    _ = _ := by ring

theorem packed_column (hc : Rank.Projection.Clean P) (hA : 1 ≤ A₀)
    (he : E ⊆ P.offDiag) (hr : 0 < r) (hp : Packed E (spread A₀) r)
    (hq : 0 < q) (hg : ∀ e ∈ E, Gap P W M e)
    (hd : ∀ e ∈ E, Drift P A₀ (limitRatio A₀ q) W e) (t : ℕ) :
    q*(select P (E \ blind P q E) t).card ≤ 5*(M*M)*P.card := by
  let U := select P (E \ blind P q E) t
  rcases U.eq_empty_or_nonempty with h|⟨e,he'⟩
  · change q*U.card ≤ _
    rw [h,card_empty,mul_zero]
    exact Nat.zero_le _
  have hu : U ⊆ E := (filter_subset ..).trans sdiff_subset
  have ht : ∀ e ∈ U, label P e = t := fun _ h => (mem_filter.mp h).2
  have hw : 0 < W t := (ht e he') ▸ (hg _ (hu he')).1
  apply maximal (f:=fun e => row P t e.1) (g:=row P t) (mul_pos hw hr)
  · exact fun _ h => row_bound hc (hu.trans he) ht (fun _ h => hg _ (hu h)) hr
      (fun _ h => hp _ (hu h)) h
  rintro ⟨x,y⟩ h
  exact packed_density hc hA he hr hp hq (hu h) (ht _ h) hw (hd _ (hu h))
    (mem_sdiff.mp (mem_filter.mp h).1).2

end Directions.BandGap.Lift.Angles
