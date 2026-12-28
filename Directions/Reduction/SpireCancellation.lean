module

public import Directions.Reduction.SpirePairs

/-!
# The signed sum at a node is supported on the retained left endpoints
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

theorem reduction (ha : Regular A) (d : ℝ) (σ f : ℂ → ℂ)
    (hz : ∀ x ∈ A, mate A d x = x → f x = 0)
    (he : ∀ x ∈ A, f (mate A d x) = f x) :
    ∑ x ∈ A, σ x*f x =
      ∑ x ∈ retained A σ d, (σ x+σ (mate A d x))*f x := by
  rw [retained,sum_filter,← sub_eq_zero,← sum_sub_distrib]
  apply sum_involution (fun x _ => mate A d x)
  · intro x hx
    by_cases h : mate A d x = x
    · simp [h,hz x hx h]
    rw [mates ha,he x hx]
    have hv := ha.re_ne hx (mate_mem hx d) (Ne.symm h)
    rcases lt_or_gt_of_ne hv with hl|hg
    · by_cases hσ : σ x + σ (mate A d x) = 0
      · simp only [hl,hσ,ne_eq,not_true_eq_false,and_false,↓reduceIte,hl.not_gt,
          false_and,sub_zero]
        rw [← add_mul,hσ,zero_mul]
      simp only [hl,hσ,ne_eq,not_false_eq_true,and_self,↓reduceIte,hl.not_gt,
        false_and,sub_zero]
      ring
    · by_cases hσ : σ (mate A d x) + σ x = 0
      · simp only [hg,hσ,ne_eq,not_true_eq_false,and_false,↓reduceIte,hg.not_gt,
          false_and,sub_zero]
        rw [← add_mul,add_comm,hσ,zero_mul]
      simp only [hg,hσ,ne_eq,not_false_eq_true,and_self,↓reduceIte,hg.not_gt,
        false_and,sub_zero]
      ring
  · intro x hx hne hm
    exact hne (by simp [hm,hz x hx hm])
  · exact fun _ hx => mate_mem hx d
  · exact fun _ _ => mates ha d _

theorem real_plug (d : ℝ) (F : ℝ[X]) :
    plug d F = ((F.eval d : ℝ) : ℂ) :=
  eval₂_at_apply ofRealHom d

theorem opposed (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P)
    (hne : x ≠ y) (ht : slope x y = d) :
    plug d (Jet.weight P x) = -plug d (Jet.weight P y) := by
  rw [real_plug,real_plug,opposite hp hx hy hne ht,ofReal_neg]

theorem coincide (ha : Regular A) (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) (ht : slope x y = d) :
    project d x = project d y := by
  rw [← track_at,← track_at,real_plug,real_plug,(collision (ha.re_ne hx hy hne)).mpr ht]

end Spire

end Directions
