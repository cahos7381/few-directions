/-
Few Directions Project. Apache-2.0.
A client of the bundled library. All proofs below use statements exported
by the package. None of its definitions is imported into this namespace.
-/
import Power31

open Finset
open scoped Classical
noncomputable section

namespace PowerClient

/-- The distinct unoriented slopes, with one extra value for vertical chords. -/
def m (P : Finset ℂ) : ℕ :=
  (P.offDiag.image (fun pq =>
    if pq.2.re = pq.1.re then (none : Option ℝ)
    else some ((pq.2.im-pq.1.im)/(pq.2.re-pq.1.re)))).card

theorem power (C : ℝ) (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → (m P:ℝ) ≤ C*P.card →
      ∃ X ⊆ P, (P.card:ℝ)^δ ≤ X.card ∧
        ∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
          ∀ z ∈ X, a*z.re^2+b*z.re*z.im+c*z.im^2+d*z.re+e*z.im+f = 0 := by
  obtain ⟨δ,hd,N,h⟩ := Directions.BandGap.Lift.Power.elekes_power hC
  refine ⟨δ,hd,N,?_⟩
  intro P hn hm
  obtain ⟨X,hx,hc,he,_⟩ := h P hn hm
  exact ⟨X,hx,hc,he⟩

/-- At fewer than three directions per point the loss is at most three
unless there is a polynomial-size line. One exponent covers the strip. -/
theorem below_three :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : ℝ, C < 3 → ∃ N : ℕ, ∀ P : Finset ℂ,
      N ≤ P.card → (m P:ℝ) ≤ C*P.card →
      (∃ X ⊆ P, P.card ≤ X.card+3 ∧ ∃ F : ℂ ≃ᵃ[ℝ] ℂ,
        (∀ z ∈ P, z ∈ X ↔ ‖F z‖ = 1) ∨
        (∀ z ∈ P, z ∈ X ↔ (F z).im = (F z).re^2) ∨
        (∀ z ∈ P, z ∈ X ↔ (F z).re * (F z).im = 1)) ∨
      ∃ Y ⊆ P, Collinear ℝ (Y : Set ℂ) ∧ (P.card:ℝ)^δ ≤ Y.card ∧ 5 < Y.card := by
  obtain ⟨δ,hd,h⟩ := Directions.BandGap.Lift.Power.principal_dichotomy (D:=2) (by decide)
  refine ⟨δ,hd,?_⟩
  intro C hc
  obtain ⟨N,hN⟩ := h C (by norm_num;exact hc)
  refine ⟨N,?_⟩
  intro P hn hm
  rcases hN P hn hm with ⟨X,hx,_,he,hs,_⟩|h
  · exact Or.inl ⟨X,hx,hs,he⟩
  exact Or.inr h

/-- One six-point line forces long lines even inside every half-sized subset. -/
theorem half :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → m P ≤ 2*P.card →
    (∃ A ⊆ P, Collinear ℝ (A : Set ℂ) ∧ A.card = 6) →
    ∀ Y ⊆ P, P.card ≤ 2*Y.card →
      ∃ X ⊆ Y, Collinear ℝ (X : Set ℂ) ∧ (P.card:ℝ)^δ ≤ X.card := by
  obtain ⟨δ,hd,h⟩ := Directions.BandGap.Lift.Power.density (D:=2) (η:=1/2)
    (by decide) (by norm_num)
  obtain ⟨N,hN⟩ := h 2 (by norm_num)
  refine ⟨δ,hd,N,?_⟩
  rintro P hn hm ⟨A,ha,hA,hh⟩ Y hy hY
  have ht : (m P:ℝ) ≤ 2*(P.card:ℝ) := by exact_mod_cast hm
  refine hN P hn ht (fun hb => ?_) Y hy ?_
  · have h₀ := hb A ha hA
    omega
  have h₀ : (P.card:ℝ) ≤ 2*(Y.card:ℝ) := by exact_mod_cast hY
  linarith

/-- The negative result allows arbitrary constant prefactors and even
polynomials of degree less than two. -/
theorem endpoint (d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ : 1/(d:ℝ) < δ)
    (K : ℝ) (hK : 0 < K) (N : ℕ) :
    ∃ P : Finset ℂ, N ≤ P.card ∧
      (m P:ℝ) < ((2:ℝ)^(d-1)/(∑' j : ℕ, 1/((j:ℝ)+1)^d))*P.card ∧
      ∀ X ⊆ P, (∃ a b c e f g : ℝ,
        (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0 ∨ g ≠ 0) ∧
          ∀ z ∈ X, a*z.re^2+b*z.re*z.im+c*z.im^2+e*z.re+f*z.im+g = 0) →
            (X.card:ℝ) < K*(P.card:ℝ)^δ :=
  Directions.BandGap.Lift.Box.exponent_obstruction_zeta hd le_rfl hδ hK N

#print axioms power
#print axioms below_three
#print axioms half
#print axioms endpoint
#print axioms Directions.BandGap.Lift.Power.principal_dichotomy
#print axioms Directions.BandGap.Lift.Power.dense_alternative
#print axioms Directions.BandGap.Lift.Power.small_spectrum
#print axioms Directions.BandGap.Lift.Power.simultaneous_sharpness
#print axioms Directions.BandGap.Lift.Power.fixed_cost
#print axioms Directions.BandGap.Lift.Box.no_uniform_exponent
#print axioms Directions.BandGap.Lift.Box.exponent_obstruction_zeta
#print axioms Directions.BandGap.Lift.AffineConic.criterion
#print axioms Directions.BandGap.Lift.AffineConic.all_views

end PowerClient
