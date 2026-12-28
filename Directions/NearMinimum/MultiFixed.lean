module

public import Directions.NearMinimum.OddMultiple
public import Directions.NearMinimum.MultiStatement

/-!
# The exact minimum with any fixed positive number of interior points

For 2 ≤ k and n sufficiently large in terms of k the only possibilities
are 2n−6, 2n−4 and 2n−3, with the value fixed by n mod 2 and k mod 4.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {P : Finset ℂ} {n k m : ℕ}

theorem multi_lower (hn : 10^15 ≤ P.card) (hg : General P)
    (hk : 2 ≤ (innerPoints P).card) (ha : 4*(innerPoints P).card+37 < P.card) :
    multiMin P.card (innerPoints P).card ≤ (lines P).card := by
  obtain ⟨V,hs,hv,hc⟩ := half_convex hg (by omega) (by omega)
  unfold multiMin
  by_cases hm : (lines P).card+5 ≤ 2*P.card
  · obtain ⟨he,hb,_⟩ := multiple_necessary (by decide) (seven_two.trans hn) hg hk hm hs hv hc
    rw [ite_eq_left (And.intro hb.1 hb.2.1)]
    omega
  split
  · omega
  split
  next h =>
    by_contra! hl
    exact odd_multiple_residue hn hg h.1 (by omega) hk ha h.2
  omega

theorem fixed_interior_min (hn : 10^15 ≤ n) (hk : 2 ≤ k) (ha : 4*k+37 < n) :
    IsLeast {m | Attains n k m} (multiMin n k) := by
  refine ⟨multi_upper (by omega),?_⟩
  rintro m ⟨P,hc,hg,hi,hm⟩
  have he := multi_lower (P := P) (by omega) hg (by omega) (by omega)
  rwa [hc,hi,hm] at he

/-- The original geometric conditions, including the exact number of
interior points. No predicates for the model family occur here. -/
theorem direction_minimum_fixed {n k : ℕ} (hn : 10^15 ≤ n) (hk : 2 ≤ k)
    (ha : 4*k+37 < n) :
    IsLeast {m : ℕ | ∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m}
      (if Even n ∧ 4 ∣ k then 2*n-6
       else if Odd n ∧ k%4 = 1 then 2*n-3 else 2*n-4) := by
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  exact fixed_interior_min hn hk ha

theorem two_inside_min (hn : 10^15 ≤ n) :
    IsLeast {m | Attains n 2 m} (2*n-4) := by
  simpa [multiMin] using fixed_interior_min hn (by decide : 2 ≤ 2) (by omega)

theorem five_inside_min (hn : 10^15 ≤ n) (ho : Odd n) :
    IsLeast {m | Attains n 5 m} (2*n-3) := by
  simpa [multiMin,ho] using fixed_interior_min hn (by decide : 2 ≤ 5) (by omega)

end Directions
