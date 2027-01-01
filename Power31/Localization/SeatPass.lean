/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatTariff

/-!
# Passing the supported line and ratio tests to the whole board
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
variable {α β : Type*} {z : ℂ} {r₀ w₀ : ℝ} {p₀ : ℂ → ℝ}

variable {β₀ : ℤ} {ε Λ : ℝ} {ω : ℕ → ℝ}

variable {α₀ : ℝ}

def scaled (D K q c : ℕ) (α : ℝ) := max 1 |α| * coefficient D K q c

theorem scaled_one (D K q c : ℕ) (α : ℝ) : 1 ≤ scaled D K q c α :=
  one_le_mul_of_one_le_of_one_le (le_max_left ..) (coefficient_one ..)

theorem line_test (hx : X ⊆ P) (hs : Support P X R A c k (k^2) e u)
    (hd : k ≤ (TwoObserver.row P X e.1 u).card)
    (ha : Affordable P (tariff D K q c k) e u) :
    LineAt P e.1 e.2 k R (coefficient D K q c) := by
  obtain ⟨hu,hn,_,h₁,h₂,_⟩ := hs
  refine ⟨u,hx hu,hn,by rw [length_eq];exact h₁,by rw [length_eq];exact h₂,
    TwoObserver.row P X e.1 u,(filter_subset _ _).trans hx,
    mem_filter.mpr ⟨hu,hn,rfl,le_rfl⟩,hd,?_⟩
  intro z hz
  obtain ⟨_,hn',ht,hh⟩ := mem_filter.mp hz
  refine ⟨hn',ht,?_⟩
  have hr : Angles.reach e.1 z ≤ Angles.reach e.1 u := hh
  apply (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans
  exact le_trans ha (mul_le_mul_of_nonneg_right (tariff_le ..) (abs_nonneg _))

theorem affine_eq (x u : ℂ) (α : ℝ) :
    Rich.combine (1-α) α (x,u) = x + α • (u-x) := by
  simp only [Rich.combine,sub_smul,one_smul,smul_sub]
  abel

theorem affine_tick (hα : α₀ ≠ 0) (P : Finset ℂ) (x u : ℂ) :
    tick P x (x + α₀ • (u-x)) = tick P x u := by
  rw [tick,tick,slope,slope,add_sub_cancel_left,code_smul _ hα]

theorem affine_reach (α : ℝ) (x u : ℂ) :
    Angles.reach x (x + α • (u-x)) = |α| * Angles.reach x u := by
  rw [Angles.reach,Angles.reach,add_sub_cancel_left,Complex.smul_re,smul_eq_mul,abs_mul]

theorem ratio_test (hx : X ⊆ P) (hα : α₀ ≠ 0) (hs : Support P X R A c 1 b e u)
    (hz : e.1 + α₀ • (u-e.1) ∈ X) (ha : Affordable P (tariff D K q c 1) e u) :
    RatioAt P e.1 e.2 b R (scaled D K q c α₀) α₀ := by
  obtain ⟨hu,hn,_,h₁,h₂,_⟩ := hs
  refine ⟨u,hx hu,hn,_,hx hz,affine_eq ..,fun _ => affine_tick hα _ _ _,
    by rw [length_eq];exact h₁,by rw [length_eq];exact h₂,?_⟩
  have hk := coefficient_one D K q c
  have hpos : 0 ≤ coefficient D K q c := zero_le_one.trans hk
  have hc : (length P (e.1,u) e.2:ℝ) * Angles.reach e.1 u ≤
      coefficient D K q c * Angles.reach e.1 e.2 :=
    le_trans ha (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))
  constructor
  · apply hc.trans
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact le_mul_of_one_le_left hpos (le_max_left ..)
  rw [affine_reach,mul_left_comm,scaled,mul_assoc]
  exact mul_le_mul (le_max_right ..) hc
    (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (zero_le_one.trans (le_max_left ..))

end Directions.BandGap.Lift.TwoObserver.Selection
