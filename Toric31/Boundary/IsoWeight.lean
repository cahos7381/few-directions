/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Boundary.IsoAsymptotic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Lattice
open Real
open scoped Pointwise Topology
variable {d m n k : ℕ} {a b c x y z t : ℝ}

variable {B U W S : Finset (Grid d)} {κ : ℝ}
variable {f g : Grid d → ℝ}

private theorem tangent (d : ℕ) (hx : 0 ≤ x) :
    (d+1:ℝ)*x ≤ (d:ℝ) + x*x^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h₁ := mul_le_mul_of_nonneg_left ih hx
    have h₂ := mul_nonneg (show (0:ℝ) ≤ d+1 by positivity) (sq_nonneg (x-1))
    push_cast
    rw [pow_succ]
    linarith only [h₁, h₂]

/-- A linear support for a root isoperimetric bound. The test mass `j` is
bounded by both the total mass `k` and the size `s` of the test set. -/
theorem linear_support {s j e k : ℝ} (hd : 0 < d) (hk : 0 < k)
    (hy : 0 < y) (hc : 0 ≤ c) (hj : 0 ≤ j) (hjk : j ≤ k) (hjs : j ≤ s)
    (h : c*k ≤ root d k*e) :
    c*(((d:ℝ)+1)*j - (s/y^d)*k) ≤ y*d*e := by
  let u := root d k/y
  have hr := root_pos d hk
  have hu : 0 < u := div_pos hr hy
  have h₀ : u^d = k/y^d := by unfold u; rw [div_pow, root_pow hd hk.le]
  have h₁ := mul_le_mul_of_nonneg_left (tangent d hu.le)
    (show 0 ≤ c*j by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hjs (show 0 ≤ c*u*u^d by positivity)
  have h₃ := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hjk hc).trans h) (show (0:ℝ) ≤ d by positivity)
  have he : root d k = u*y := (div_mul_cancel₀ _ hy.ne').symm
  rw [he] at h₃
  have hs : (s/y^d)*k = s*u^d := by rw [h₀]; ring
  rw [hs]
  apply le_of_mul_le_mul_left _ hu
  linarith only [h₁, h₂, h₃]

theorem UpperGrowth.test (hg : UpperGrowth B κ) (hd : 0 < d) (h₀ : 0 ∈ B)
    (hgen : AddSubgroup.closure (B : Set (Grid d)) = ⊤)
    (hκ : 0 < κ) (hc : 0 ≤ c) (hc' : c < d*root d κ) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ y : ℝ, Y ≤ y → ∀ X Z S : Finset (Grid d),
      X + B ⊆ Z → c*(((d:ℝ)+1)*((X∩S).card:ℝ) - (S.card/y^d)*X.card) ≤
        y*d*((Z.card:ℝ)-X.card) := by
  obtain ⟨N, hN, hlarge⟩ := hg.large hd h₀ hgen hκ hc hc'
  let Y := 1+c*((d:ℝ)+1)*N
  have hY : 0 < Y := by unfold Y; positivity
  refine ⟨Y, hY, fun y hy X Z S hs => ?_⟩
  have hy' := hY.trans_le hy
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  by_cases hX : X.Nonempty
  · have hj : ((X∩S).card:ℝ) ≤ X.card := Nat.cast_le.mpr (card_le_card inter_subset_left)
    have ht : ((X∩S).card:ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card inter_subset_right)
    have he : ((X+B).card:ℝ) ≤ Z.card := Nat.cast_le.mpr (card_le_card hs)
    rcases le_total N X.card with h | h
    · have hx' : 0 < (X.card:ℝ) := by exact_mod_cast card_pos.mpr hX
      apply linear_support hd hx' hy' hc (by positivity) hj ht
      exact (hlarge X h).le.trans (mul_le_mul_of_nonneg_left
        (sub_le_sub_right he _) (root_pos d hx').le)
    · have hh : (1:ℝ) ≤ (Z.card:ℝ)-X.card := by
        apply le_sub_iff_add_le.mpr
        exact_mod_cast (show 1+X.card ≤ Z.card from by
          have := (card_lt hd hX h₀ hgen).trans_le (card_le_card hs)
          omega)
      calc
        _ ≤ c*(((d:ℝ)+1)*((X∩S).card:ℝ)) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hc
        _ ≤ c*(((d:ℝ)+1)*N) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hj.trans (Nat.cast_le.mpr h)) (by positivity)) hc
        _ ≤ Y := by unfold Y; linarith
        _ ≤ y := hy
        _ ≤ y*d*((Z.card:ℝ)-X.card) := by
          calc
            _ = y*1*1 := by ring
            _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hd' hy'.le)
              hh zero_le_one (by positivity)
  · rw [not_nonempty_iff_eq_empty.mp hX]
    simp only [empty_inter, card_empty, Nat.cast_zero, mul_zero, sub_zero]
    positivity

theorem UpperGrowth.weighted (hB : UpperGrowth B κ) (hd : 0 < d) (h₀ : 0 ∈ B)
    (hgen : AddSubgroup.closure (B : Set (Grid d)) = ⊤)
    (hκ : 0 < κ) (hc : 0 ≤ c) (hc' : c < d*root d κ) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ y : ℝ, Y ≤ y → ∀ U W S : Finset (Grid d),
      ∀ f g : Grid d → ℝ, (∀ x ∈ U, 0 ≤ f x) → (∀ z ∈ W, 0 ≤ g z) →
      (∀ x ∈ U, ∀ b ∈ B, x+b ∈ W ∧ f x ≤ g (x+b)) →
      y*d*((∑ z ∈ W, g z) - ∑ x ∈ U, f x) ≥
        c*(((d:ℝ)+1)*(∑ x ∈ U∩S, f x) - (S.card/y^d)*∑ x ∈ U, f x) := by
  obtain ⟨Y, hY, ht⟩ := hB.test hd h₀ hgen hκ hc hc'
  refine ⟨Y, hY, fun y hy U W S f g hf hg hfg => ?_⟩
  rw [mul_sub c, ← mul_assoc c, ← mul_assoc c]
  apply Simplex.layer_linear (R := fun x z => ∃ b ∈ B, x+b = z) hf hg
  · rintro x hx z ⟨b, hb, rfl⟩
    exact hfg x hx b hb
  · intro X _ Z _ hxz
    have hs : X+B ⊆ Z := by
      intro z hz
      obtain ⟨x, hx, b, hb, rfl⟩ := mem_add.mp hz
      exact hxz x hx _ ⟨b, hb, rfl⟩
    have h := ht y hy X Z S hs
    rwa [mul_sub c, ← mul_assoc c, ← mul_assoc c] at h

/-- Uniform weighted lower bound from a polynomial growth asymptotic. Only
the scale threshold depends on the chosen lower constant and generating set. -/
theorem weighted (hd : 0 < d) (h₀ : 0 ∈ B)
    (hgen : AddSubgroup.closure (B : Set (Grid d)) = ⊤)
    (hκ : 0 < κ) (hB : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 κ))
    (hc : 0 ≤ c) (hc' : c < d*root d κ) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ y : ℝ, Y ≤ y → ∀ U W S : Finset (Grid d),
      ∀ f g : Grid d → ℝ, (∀ x ∈ U, 0 ≤ f x) → (∀ z ∈ W, 0 ≤ g z) →
      (∀ x ∈ U, ∀ b ∈ B, x+b ∈ W ∧ f x ≤ g (x+b)) →
      y*d*((∑ z ∈ W, g z) - ∑ x ∈ U, f x) ≥
        c*(((d:ℝ)+1)*(∑ x ∈ U∩S, f x) - (S.card/y^d)*∑ x ∈ U, f x) :=
  (upperGrowth_of_tendsto hB).weighted hd h₀ hgen hκ hc hc'

end Lattice

end ComplexGap


end Directions.Critical
