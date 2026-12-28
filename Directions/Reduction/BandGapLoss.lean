module

public import Directions.Reduction.BandGapEnergy

/-!
# Every normalized direction system has nonnegative total deficit
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P V : Finset ℂ} {E : ℂ → Finset (ℂ × ℂ)} {M : ℂ → ℝ}
    {t q ε : ℝ} {U : ℂ → ℂ} {d : ℂ}

def Supports (V : Finset ℂ) (U : ℂ → ℂ) :=
  ∀ d ∈ V, ‖U d‖ = 1 ∧ code (U d) = d

theorem representatives (hv : V ⊆ codes P) : ∃ U, Supports V U := by
  have he (d : ℂ) : ∃ u : ℂ, d ∈ V → ‖u‖ = 1 ∧ code u = d := by
    by_cases hd : d ∈ V
    · obtain ⟨u,h₁,h₂⟩ := unit_of_code (hv hd)
      exact ⟨u,fun _ => ⟨h₁,h₂⟩⟩
    exact ⟨1,fun h => False.elim (hd h)⟩
  choose U hU using he
  exact ⟨U,hU⟩

def base (U : ℂ → ℂ) (d : ℂ) := along (U d)

def loss (P : Finset ℂ) (G : Finset (ℂ × ℂ)) (m ε : ℝ) (z : ℂ → ℝ) :=
  2 * m * mass P z - (1-ε) * form G z

def total (P V : Finset ℂ) (E : ℂ → Finset (ℂ × ℂ)) (M : ℂ → ℝ)
    (ε : ℝ) (Z : ℂ → ℂ → ℝ) :=
  ∑ d ∈ V, loss P (E d) (M d) ε (Z d)

def deficit (P V : Finset ℂ) (M : ℂ → ℝ) (t q ε : ℝ) :=
  2 * (∑ d ∈ V, M d) * P.card -
    (1-ε) * ((1-q^2) * ((4-t^2) * (P.card : ℝ)^2))

theorem total_nonneg (h : System P V E M t (2*q) ε) (Z : ℂ → ℂ → ℝ) :
    0 ≤ total P V E M ε Z :=
  sum_nonneg fun _ hd => sub_nonneg.mpr (h.bound _ hd _)

theorem proj_sum (h : System P V E M t (2*q) ε) (hu : Supports V U) :
    (1 - q^2) * lengthSum (long P t) ≤ ∑ d ∈ V, form (E d) (base U d) := by
  rw [lengthSum, ← h.cover, sum_biUnion h.disjoint, mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [mul_sum]
  refine sum_le_sum fun e he => ?_
  have hlong : e ∈ long P t := h.cover ▸ mem_biUnion.mpr ⟨d,hd,he⟩
  have hangle := h.angle d hd e he
  exact projected (hu d hd).1 (mem_long.mp hlong).1.2.2 (by rw [(hu d hd).2]; exact hangle)

theorem total_le (hn : Isotropic P) (h : System P V E M t (2*q) ε) (hu : Supports V U)
    (ht : 0 ≤ t) (hq : q^2 ≤ 1) (he : ε ≤ 1) :
    total P V E M ε (base U) ≤ deficit P V M t q ε := by
  have hlow := (mul_le_mul_of_nonneg_left (long_length hn ht) (sub_nonneg.mpr hq)).trans
    (proj_sum h hu)
  have hmass : ∑ d ∈ V, 2 * M d * mass P (base U d) =
      2 * (∑ d ∈ V, M d) * P.card := by
    rw [mul_sum,sum_mul]
    exact sum_congr rfl (fun d hd => by
      rw [base,along,(hn _ (along_norm (hu d hd).1)).2])
  unfold total loss deficit
  rw [sum_sub_distrib,hmass,← mul_sum]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr he)) _

theorem deficit_nonneg (hn : Isotropic P) (h : System P V E M t (2*q) ε)
    (ht : 0 ≤ t) (hq : q^2 ≤ 1) (he : ε ≤ 1) :
    0 ≤ deficit P V M t q ε := by
  obtain ⟨U,hu⟩ := representatives h.labels
  exact (total_nonneg h _).trans (total_le hn h hu ht hq he)

end BandGap

end Directions
