/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Torus.ExpandGeometry
public import Profile31.Orders.CGTranscendence

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

open MvPolynomial

/-- Evaluation of any polynomial at independent coordinates admits all specializations. -/
theorem specialize_graph (hq : AlgebraicIndependent ℚ q) (F : MvPolynomial (Fin d) ℚ)
    (w : Fin d → ℂ) : Specializes q (aeval q F) w (aeval w F) := by
  intro f hf
  let g : Option (Fin d) → MvPolynomial (Fin d) ℚ := fun j => j.elim F X
  have h (v : Fin d → ℂ) : aeval v (aeval g f) =
      aeval (fun i : Option (Fin d) => i.elim (aeval v F) v) f := by
    rw [comp_aeval_apply]
    have h' : (fun i => aeval v (g i)) =
        (fun i : Option (Fin d) => i.elim (aeval v F) v) := by
      funext i
      cases i <;> simp [g]
    rw [h']
  have h₀ : aeval g f = 0 := hq (by rw [h q,hf,map_zero])
  rw [←h w,h₀,map_zero]

theorem expansion_on_one_add (hq : AlgebraicIndependent ℚ q) (i : Fin d) :
    ExpansionOn q (1+q i) := by
  refine ⟨fun _ => 1,fun _ => norm_one,1/2,by norm_num,?_⟩
  intro w _ hw
  refine ⟨1+w i,?_,?_⟩
  · have h := norm_sub_norm_le (2:ℂ) (1+w i)
    rw [show (2:ℂ)-(1+w i) = -(w i-1) by ring,norm_neg] at h
    norm_num at h
    linarith [hw i]
  have h := specialize_graph hq (1+X i) w
  rw [map_add,map_one,aeval_X,map_add,map_one,aeval_X] at h
  exact h

/-- The first nonlinear example, with q and 1+q in the group of height ratios. -/
theorem one_add_lower (he : ∀ z ∈ T, z.2 ≠ 0)
    (hn : ∃ p ∈ T, ∃ z ∈ T, ∃ w ∈ T, determinant p z w ≠ 0)
    {x : ℂ} (ht : Transcendental ℚ x) (hx : x ∈ heightGroup T)
    (hy : 1+x ∈ heightGroup T) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℂ, 2 ≤ A.card →
      c * (A.card:ℝ)^2 ≤ (excess A T:ℝ)^2*(1+Real.log (1+A.card:ℝ)) := by
  have hq : AlgebraicIndependent ℚ (fun _ : Fin 1 => x) :=
    algebraicIndependent_unique_type_iff.mpr ht
  exact expansion_on_lower he hn _ (fun _ => hx) hy (expansion_on_one_add hq 0)

theorem one_add_matching (he : ∀ z ∈ T, z.2 ≠ 0) (hp : p ∈ T)
    (hn : ∃ p ∈ T, ∃ z ∈ T, ∃ w ∈ T, determinant p z w ≠ 0)
    {x : ℂ} (ht : Transcendental ℚ x) (hx : x ∈ heightGroup T)
    (hy : 1+x ∈ heightGroup T)
    (hb : ∀ z ∈ T, IsAlgebraic (IntermediateField.adjoin ℚ ({x}:Set ℂ)) (p.2/z.2)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      (∀ A : Finset ℂ, A.card = k →
        c * (k:ℝ)^2 ≤ (excess A T:ℝ)^2*(1+Real.log (1+k:ℝ))) ∧
      (∃ A : Finset ℂ, 0 ∈ A ∧ 1 ∈ A ∧ A.card = k ∧
        (excess A T:ℝ)^2*(1+Real.log (1+k:ℝ)) ≤ C*(k:ℝ)^2) := by
  obtain ⟨c,hc,hl⟩ := one_add_lower he hn ht hx hy
  have hr : Set.range (fun _ : Fin 1 => x) = ({x}:Set ℂ) := by
    ext y
    simp [eq_comm]
  obtain ⟨C,hC,hu⟩ := field_upper he hp (fun _ : Fin 1 => x) (by rw [hr]; exact hb)
  refine ⟨c,C,hc,hC,fun k hk => ⟨?_,hu k hk⟩⟩
  rintro A rfl
  exact hl A hk

end ComplexGap


end Directions.Critical
