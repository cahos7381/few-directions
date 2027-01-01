/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.CGRealMin
public import Profile31.CGSharpEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.RealModel

/-! Second-order asymptotics in a real template. The complex
multiplier may vary with size before specializing to real scalars. -/

open Real

theorem real_transcendental {q : ℝ} (ht : Transcendental ℚ q) :
    Transcendental ℚ (q:ℂ) :=
  (transcendental_algebraMap_iff (R:=ℚ) (S:=ℝ) (A:=ℂ) Complex.ofReal_injective).mpr ht

theorem real_triangle (q : ℝ) : RealTemplate (triangle (q:ℂ)) := by
  intro p hp
  simp only [triangle,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl <;> simp [apex,←Complex.ofReal_inv]

theorem sharp_eq (q : ℂ) (k : ℕ) (mark : Bool) :
    Fibres.leastExcess (triangle q) k mark = Sharp.minimum Sharp.trianglePrice q k mark := by
  unfold Fibres.leastExcess Sharp.minimum Sharp.prices Fibres.eligible Sharp.trianglePrice
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq,and_assoc]

theorem complex_limit {q : ℕ → ℂ} (ht : ∀ k, Transcendental ℚ (q k)) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (Fibres.leastExcess (triangle (q k)) k (mark k):ℝ)*log k/k
      - log (log k)) atTop (nhds 0) := by
  simp_rw [sharp_eq]
  exact Sharp.triangle_second.limit ht mark

theorem triangle_limit {q : ℕ → ℝ} (ht : ∀ k, Transcendental ℚ (q k)) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastExcess (triangle (q k:ℂ)) k (mark k):ℝ)*log k/k
      - log (log k)) atTop (nhds 0) := by
  simp_rw [least_eq (real_triangle _)]
  exact complex_limit (q:=fun k => (q k:ℂ)) (fun k => real_transcendental (ht k)) mark

theorem triangle_fixed {q : ℝ} (ht : Transcendental ℚ q) (mark : Bool) :
    Tendsto (fun k : ℕ => (leastExcess (triangle (q:ℂ)) k mark:ℝ)*log k/k
      - log (log k)) atTop (nhds 0) :=
  triangle_limit (q:=fun _ => q) (fun _ => ht) (fun _ => mark)

end Directions.Critical.ComplexGap.RealModel
