/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Orders.ExampleData
public import Profile31.Real.CGRealProject

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

open GrowthTypes

namespace Examples

variable {r : ℕ}

/-- All positive, real orders with the iterated logarithm.
The display gives explicit coordinates for any independent tuple. -/
theorem pure_family (hq : AlgebraicIndependent ℚ q)
    (hi : ∀ i, (q i).im = 0) (hp : ∀ i, 0 < (q i).re)
    (hd : 1 ≤ d) (hr : d+1 ≤ r) (h₃ : 3 ≤ r) :
    let T := template (factors q) (r-d)
    T.card = r ∧ RealModel.RealTemplate T ∧ (∀ z ∈ T, 0 < z.2.re) ∧
      Admissible T ∧ Law T d true := by
  have hm : 0 < r-d := by omega
  have hc : (factors q).card+(r-d)=r := by rw [factors_card hq]; omega
  have ha := admissible hm (by rw [hc]; exact h₃) (factors_pos hp)
    ⟨_,factor_at q ⟨0,hd⟩,Fibres.trans_infinite (hq.transcendental _)⟩
  have H := data hq (Subset.refl _) (subset_insert 2 _) hm
  exact ⟨(card _ _).trans hc,real (factors_real hi) _,pos (factors_pos hp) _,ha,
    H.pure_law ha (fun z hz => tied (ratios _ _ z hz))⟩

/-- The order without the iterated logarithm. The scalar 2 supplies a
nontorsion algebraic ratio even when the tuple is empty. -/
theorem mixed_family (hq : AlgebraicIndependent ℚ q)
    (hi : ∀ i, (q i).im = 0) (hp : ∀ i, 0 < (q i).re)
    (hr : d+2 ≤ r) (h₃ : 3 ≤ r) :
    let T := template (insert 2 (factors q)) (r-(d+1))
    T.card = r ∧ RealModel.RealTemplate T ∧ (∀ z ∈ T, 0 < z.2.re) ∧
      Admissible T ∧ Law T (d+1) false := by
  let U := insert (2:ℂ) (factors q)
  have hm : 0 < r-(d+1) := by omega
  have hc : U.card+(r-(d+1))=r := by
    rw [show U = insert (2:ℂ) (factors q) from rfl, card_insert_of_notMem (factors_two hq),
      factors_card hq]
    omega
  have h₁ : ∀ u ∈ U, u.im=0 := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · norm_num
    exact factors_real hi _ hu
  have h₂ : ∀ u ∈ U, 0<u.re := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · norm_num
    exact factors_pos hp _ hu
  have ha := admissible hm (by rw [hc]; exact h₃) h₂
    ⟨2,mem_insert_self _ _,expanding (by norm_num)⟩
  exact ⟨(card _ _).trans hc,real h₁ _,pos h₂ _,ha,mixed_data hq hm ha⟩

end Examples

theorem pure_example {r : ℕ} (hd : 1 ≤ d) (hr : d+1 ≤ r) (h₃ : 3 ≤ r) :
    ∃ T : Finset Point, T.card = r ∧ RealModel.RealTemplate T ∧ (∀ z ∈ T, 0 < z.2.re) ∧
      Admissible T ∧ Law T d true := by
  obtain ⟨q,hq,hi,hp⟩ := Examples.independent d
  exact ⟨_,Examples.pure_family hq hi hp hd hr h₃⟩

theorem mixed_example {r : ℕ} (hr : d+2 ≤ r) (h₃ : 3 ≤ r) :
    ∃ T : Finset Point, T.card = r ∧ RealModel.RealTemplate T ∧ (∀ z ∈ T, 0 < z.2.re) ∧
      Admissible T ∧ Law T (d+1) false := by
  obtain ⟨q,hq,hi,hp⟩ := Examples.independent d
  exact ⟨_,Examples.mixed_family hq hi hp hr h₃⟩

theorem real_law_bounds {s : ℕ} {b : Bool} (hT : RealModel.RealTemplate T) (hl : Law T s b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      (∀ A : Finset ℝ, A.card = k →
        c*(k:ℝ)^s*factor b k ≤ (excess (A.image Complex.ofReal) T:ℝ)^s*W k) ∧
      (∃ A : Finset ℝ, 0 ∈ A ∧ 1 ∈ A ∧ A.card=k ∧
        (excess (A.image Complex.ofReal) T:ℝ)^s*W k ≤ C*(k:ℝ)^s*factor b k) := by
  obtain ⟨c,hc,h⟩ := hl.lower
  obtain ⟨C,hC,h'⟩ := hl.upper
  refine ⟨c,C,hc,hC,fun k hk => ⟨?_,?_⟩⟩
  · intro A ha
    have he := (card_image_of_injective _ Complex.ofReal_injective).trans ha
    simpa only [he] using h (A.image Complex.ofReal) (he.symm ▸ hk)
  obtain ⟨A,h₀,h₁,ha,hx⟩ := h' k hk
  obtain ⟨B,hb,h₀',h₁',he⟩ := RealModel.project hT A
  exact ⟨B,h₀' h₀,h₁' h₁,hb.trans ha,by rw [he]; exact hx⟩

end ComplexGap


end Directions.Critical
