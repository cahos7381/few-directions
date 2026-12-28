module

public import Directions.Occupancy.ViewBridge
public import Directions.Occupancy.Spectrum

/-!
# Seven directions below twice the point count

The exact spectrum and inverse theorem now cover every integer through 2n−7
for all sufficiently large n. There is no conic hypothesis.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {n m : ℕ} {P V : Finset ℂ} {p r : ℂ}

/-- Geometric classification at a constant distance from 2n. -/
theorem cyclic_seven_iff (hn : 60000 ≤ P.card) (hm : m+7 ≤ 2*P.card) :
    (General P ∧ SingleInterior P p ∧ (lines P).card = m) ↔
    ∃ q h, InPattern P p q h ∧ m = (2*q-1)*h := by
  constructor
  · rintro ⟨hg,hi,rfl⟩
    exact centred_cyclic hg hi.1 (single_seven hn hg hi hm) hm
  · rintro ⟨q,h,hs,rfl⟩
    exact hs.valid

/-- Arithmetic classification in the same range. -/
theorem spectrum_seven_iff (hn : 60000 ≤ n) (hm : m+7 ≤ 2*n) :
    m ∈ spectrum n ↔ ∃ q h, Feasible n m q h := by
  constructor
  · rintro ⟨P,p,rfl,hg,hi,hl⟩
    obtain ⟨q,h,hs,hd⟩ := (cyclic_seven_iff hn hm).mp ⟨hg,hi,hl⟩
    obtain ⟨he,hq,ho,hc⟩ := hs.parameters
    exact ⟨q,h,he,hq,ho,hc,hd⟩
  · rintro ⟨q,h,hs⟩
    exact hs.mem (by omega)

theorem spectrum_prime_seven (hn : 60000 ≤ n) (hm : m+7 ≤ 2*n) :
    m ∈ spectrum n ↔ Odd m ∧
      ∃ p, Nat.Prime p ∧ p%4 = 3 ∧ p ∣ m ∧ 2*n ≤ m + m/p + 2 :=
  (spectrum_seven_iff hn hm).trans feasible_prime_iff

/-- Direct statement over the real affine plane. -/
theorem direction_spectrum {n m : ℕ} (hn : 60000 ≤ n) (hm : m+7 ≤ 2*n) :
    (∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      (∃! x, x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))) ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m) ↔
    Odd m ∧ ∃ p, Nat.Prime p ∧ p%4 = 3 ∧ p ∣ m ∧ 2*n ≤ m + m/p + 2 := by
  have he := spectrum_prime_seven hn hm
  rw [← literal_spectrum] at he
  exact he

theorem two_nonvertices_six {C : ℕ} (hc : 0 < C) (hn : sevenThreshold C ≤ P.card)
    (hg : General P) (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x) (ha : P.card ≤ C*V.card)
    (hp : p ∈ P) (hr : r ∈ P) (hpv : ¬Vertex P p) (hrv : ¬Vertex P r) (hne : p ≠ r) :
    2*P.card ≤ (lines P).card + 6 := by
  by_contra! h
  have he := seven_of_convex hc hn hg (by omega) hs hv ha
  exact hrv ((he.nonvertex hp hpv).2 r hr hne.symm)

end Directions
