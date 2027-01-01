/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Real.CGRealCartesian
public import Facets31.Real.CGRealLimit

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.RealModel

/-! Completely real statements for vertical-inclusive Cartesian slopes. -/

namespace Cartesian

open Real

def attainable (T : Finset (ℝ × ℝ)) (k : ℕ) (mark : Bool) :=
  {e : ℕ | ∃ A : Finset ℝ, eligible mark k A ∧ excess A T=e}

def leastExcess (T : Finset (ℝ × ℝ)) (k : ℕ) (mark : Bool) :=
  sInf (attainable T k mark)

theorem attainable_eq (T : Finset (ℝ × ℝ)) (k : ℕ) (mark : Bool) :
    attainable T k mark=RealModel.attainable (liftTemplate T) k mark := by
  unfold attainable RealModel.attainable
  simp_rw [excess_eq]

theorem least_eq (T : Finset (ℝ × ℝ)) (k : ℕ) (mark : Bool) :
    leastExcess T k mark=Fibres.leastExcess (liftTemplate T) k mark := by
  rw [leastExcess,attainable_eq,←RealModel.least_eq (real_lift T)]
  rfl

theorem triple_eq (q : ℝ) (k : ℕ) (mark : Bool) :
    leastExcess (triangle q) k mark=Fibres.leastExcess (ComplexGap.triangle (q:ℂ)) k mark := by
  rw [least_eq,triangle_eq]

theorem triangle_limit {q : ℕ → ℝ} (ht : ∀ k, Transcendental ℚ (q k)) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastExcess (triangle (q k)) k (mark k):ℝ)*log k/k
      - log (log k)) atTop (nhds 0) := by
  simp_rw [triple_eq]
  exact complex_limit (q:=fun k => (q k:ℂ)) (fun k => real_transcendental (ht k)) mark

theorem triangle_fixed {q : ℝ} (ht : Transcendental ℚ q) (mark : Bool) :
    Tendsto (fun k : ℕ => (leastExcess (triangle q) k mark:ℝ)*log k/k
      - log (log k)) atTop (nhds 0) :=
  triangle_limit (q:=fun _ => q) (fun _ => ht) (fun _ => mark)

theorem lower {q : ℝ} (ht : Transcendental ℚ q) {A : Finset ℝ}
    (hk : 2≤A.card) (hl : 64≤log (log A.card)) :
    (A.card:ℝ)*(log (log A.card)-Sharp.loss (log (log A.card))) ≤
      (excess A (triangle q):ℝ)*log A.card := by
  have hc := card_image_of_injective A Complex.ofReal_injective
  have hh := Sharp.triangle (A:=A.image Complex.ofReal)
    (real_transcendental ht) (by rwa [hc]) (by rwa [hc])
  rw [hc] at hh
  rw [excess_eq,triangle_eq]
  exact hh

theorem upper {q : ℝ} (hq : q≠0) {k : ℕ} (hk : 2≤k) (hl : 16≤log (log k)) :
    ∃ A : Finset ℝ, 0∈A ∧ 1∈A ∧ A.card=k ∧
      (excess A (triangle q):ℝ)*log k ≤ (k:ℝ)*(log (log k)+15/log (log k)) := by
  obtain ⟨B,h₀,h₁,hb,he⟩ := triangle_upper_explicit (Complex.ofReal_ne_zero.mpr hq) hk hl
  obtain ⟨A,ha,ha₀,ha₁,hh⟩ := project (real_triangle q) B
  refine ⟨A,ha₀ h₀,ha₁ h₁,ha.trans hb,?_⟩
  rw [excess_eq,triangle_eq,hh]
  exact he

end Cartesian

end Directions.Critical.ComplexGap.RealModel
