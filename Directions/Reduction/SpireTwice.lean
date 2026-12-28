module

public import Directions.Reduction.SpireCharges

/-!
# Testing the pole-counting measure by arbitrary functions of the slope
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Spire

open scoped Classical Matrix
open Wiring Jet Polynomial Plex
variable {P A : Finset ℂ} {x y t z : ℂ} {d : ℝ} {l k : ℕ} {σ ψ : ℂ → ℂ}

variable {B U : Finset ℂ}

theorem swap_sum (ha : Regular A) (σ : ℂ → ℂ) (f : ℝ → ℝ) :
    ∑ e ∈ forward A σ, f (slope e.1 e.2) =
      ∑ e ∈ (mono A σ).filter (fun e => ¬e.1.re < e.2.re), f (slope e.1 e.2) := by
  refine sum_bij' (fun e _ => e.swap) (fun e _ => e.swap) ?_ ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨hm,hl⟩ := mem_filter.mp he
    obtain ⟨hx,hy,hn,hs⟩ := mem_mono.mp hm
    exact mem_filter.mpr ⟨mem_mono.mpr ⟨hy,hx,hn.symm,(add_comm _ _).trans_ne hs⟩,hl.not_gt⟩
  · intro e he
    obtain ⟨hm,hl⟩ := mem_filter.mp he
    obtain ⟨hx,hy,hn,hs⟩ := mem_mono.mp hm
    have hr := (le_of_not_gt hl).lt_of_ne (ha.re_ne hx hy hn).symm
    exact mem_filter.mpr ⟨mem_mono.mpr ⟨hy,hx,hn.symm,(add_comm _ _).trans_ne hs⟩,hr⟩
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => congrArg f (slope_symm _ _)

theorem twice (ha : Regular A) (σ : ℂ → ℂ) (f : ℝ → ℝ) :
    2*(∑ d ∈ slopeSet A, ((links A σ d).card:ℝ)*f d) =
      ∑ e ∈ mono A σ, f (slope e.1 e.2) := by
  rw [oriented_sum,two_mul]
  nth_rw 2 [swap_sum ha σ f]
  exact sum_filter_add_sum_filter_not _ _ _

theorem slope_mass (ha : Regular (B ∪ U)) (hu : Disjoint B U) (f : ℝ → ℝ) :
    2*(∑ d ∈ slopeSet (B ∪ U), ((links (B ∪ U) (signs B) d).card:ℝ)*f d) =
      (∑ e ∈ B.offDiag, f (slope e.1 e.2)) +
      (∑ e ∈ U.offDiag, f (slope e.1 e.2)) := by
  have h : Disjoint B.offDiag U.offDiag :=
    disjoint_left.mpr (fun _ hb he =>
      disjoint_left.mp hu (mem_offDiag.mp hb).1 (mem_offDiag.mp he).1)
  rw [twice ha,signs_mono hu,sum_union h]

end Spire

end Directions
