module

public import Addenda.Asymptotics.Power28UniformArc

/-!
# A common choice of centers and labels in each normalized sample
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open Filter
open scoped Topology

variable {P : Finset ℂ} {A H K L k : ℕ} {c α η : ℝ}

/-- All centers enjoying the two estimates at once. -/
def centers (P : Finset ℂ) (A K : ℕ) (α : ℝ) :=
  P.filter fun x => x ∉ closeSet P (((P.card:ℝ)^A)⁻¹) ∧
    ∀ r : ℝ, 0 ≤ r → ((others P r x).card : ℝ) ≤ 4*K*P.card*r^α

def labels (P : Finset ℂ) (H K : ℕ) (η : ℝ) :=
  (optimizer P H K η).choose

/-- The selected sets do not depend on the loss parameter k. -/
structure Bounds (P : Finset ℂ) (A H K k : ℕ) (α η : ℝ) : Prop where
  sub : centers P A K α ⊆ P
  small : k*(P \ centers P A K α).card ≤ P.card
  far : ∀ x ∈ centers P A K α, x ∉ closeSet P (((P.card:ℝ)^A)⁻¹)
  balls : Scaled P (centers P A K α) K α
  disks : Sift.Power P (P \ centers P A K α) (8*K*2^α) α
  angle : Angular P (labels P H K η) H K η
  loss_bound : k*loss P (labels P H K η) ≤ P.card^2

theorem both_bounds (hc : (2*k)*(closeSet P (((P.card:ℝ)^A)⁻¹)).card ≤ P.card)
    (hs : ∃ E, E ⊆ P ∧ (2*k)*E.card ≤ P.card ∧ Scaled P (P \ E) K α)
    (ha : ∃ T, Angular P T H K η ∧ k*loss P T ≤ P.card^2) :
    Bounds P A H K k α η := by
  obtain ⟨E,_,hE,hS⟩ := hs
  obtain ⟨T,hT,hl⟩ := ha
  obtain ⟨hang,hloss⟩ := (optimizer P H K η).choose_spec.2 T hT
  have hg : Scaled P (centers P A K α) K α := fun _ hx => (mem_filter.mp hx).2.2
  refine ⟨filter_subset _ _,?_,fun _ hx => (mem_filter.mp hx).2.1,hg,?_,hang,
    (Nat.mul_le_mul_left _ hloss).trans hl⟩
  · have hsub : P \ centers P A K α ⊆ E ∪ closeSet P (((P.card:ℝ)^A)⁻¹) := by
      intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      by_contra he
      rw [mem_union,not_or] at he
      exact hn (mem_filter.mpr ⟨hx,he.2,hS x (mem_sdiff.mpr ⟨hx,he.1⟩)⟩)
    linarith only [hc,hE,Nat.mul_le_mul_left k ((card_le_card hsub).trans (card_union_le ..))]
  apply Scaled.power
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  exact hg x (of_not_not fun hh => hn (mem_sdiff.mpr ⟨hx,hh⟩))

/-- Uniform finite estimates for any sample-dependent coefficient above a threshold.
The powers are chosen before either the tolerance or the cardinality. -/
theorem uniform_bounds (hc : c < 2) :
    ∃ A H : ℕ, 0 < A ∧ 0 < H ∧ ∃ α η : ℝ, 0 < α ∧ 0 < η ∧
      ∀ k : ℕ, 0 < k → ∃ K : ℕ, 0 < K ∧ Ultimately c (fun P =>
        ∀ L ≥ K, Bounds P A H L k α η) := by
  obtain ⟨A,hA,hclose⟩ := uniform_close hc
  obtain ⟨α,hα,hsp⟩ := uniform_trim hc
  obtain ⟨H,hH,η,hη,hang⟩ := uniform_angular hc
  refine ⟨A,H,hA,hH,α,η,hα,hη,?_⟩
  intro k hk
  obtain ⟨N,hN⟩ := hclose (2*k) (by positivity)
  obtain ⟨K,hK,M,hM⟩ := hsp (2*k) (by positivity)
  obtain ⟨J,_,R,hR⟩ := hang k hk
  refine ⟨max K J,hK.trans_le (le_max_left _ _),max N (max M R),?_⟩
  intro P h hn L hl
  obtain ⟨E,hE,hloss,hb,_⟩ := hM P h (by omega)
  obtain ⟨T,hT,hloss'⟩ := hR P h (by omega)
  exact both_bounds (hN P h (by omega)) ⟨E,hE,hloss,hb.mono (by omega)⟩
    ⟨T,hT.mono (by exact_mod_cast (show J ≤ L by omega)),hloss'⟩

end Directions.BandGap.Escape28.Power28

