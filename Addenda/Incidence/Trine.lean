module

public import Addenda.Incidence.Trine4Switch

/-!
# Explicit cubic fibres for six-point conics
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Trace Trace.Trine Trace.Trine.Four Trace.Spectrum Cardinal
open scoped Classical
variable {Y X : Finset ℂ} {h k j m : ℕ}

theorem direction_six_triple_formula (hh : 40<h) (Q : TripleSet h Y) :
    extra (roots h) (key Y) =
      (if Trine.square h Y then 6 else 0) + (if 3 ∣ h then 2*(squares h Y).card else 0) ∧
    extra (roots h) (key Y) ≤ 12 ∧
    ∀ X, X ∈ Triple.tests (roots h) (key Y) ↔ quadratic h Y X ∨ linear h Y X :=
  ⟨exact_count Q hh,bound Q hh,fun _ => Four.iff Q hh⟩

theorem direction_six_square_formula (hk : 20<k) (Q : TripleSet (2*k) Y) :
    extra (roots (2*k)) (key Y) = offset k (Y ∩ roots k).card :=
  compute hk Q

theorem direction_six_fixed_estimate (hk : 27500 ≤ k) (hm : m ≤ 3) (hn : 2 < offset k m) :
    (fibre k m).Finite ∧
    k.choose m * k.choose (3-m) ≤ 2*(fibre k m).ncard + (2*k).choose 2 * fee (2*k) ∧
    (2*k+2)^3 ≤ 96*(fibre k m).ncard + 84*10^15*(2*k+2)^2 ∧
    (fibre k m).ncard ≤ 5*10^15*(2*k+2)^3 :=
  ⟨Four.finite hk hm (by omega),Four.lower hk hm (by omega),Four.fixed hk hm hn⟩

theorem direction_six_cubic_fibres (hk : 15*10^17 ≤ k) (hj : j ∈ offsets k) :
    Cardinal.mk (groupAt k 3 j) = 𝔠 ∧
    (groupAt k 4 j).Finite ∧
    (2*k+2)^3 ≤ 100*(groupAt k 4 j).ncard ∧
    (groupAt k 4 j).ncard ≤ 5*10^15*(2*k+2)^3 ∧
    (∃ P, innerPoints P = ∅ ∧ affineClass P ∈ groupAt k 4 j) ∧
    ∀ d ≥ 5, groupAt k d j = ∅ :=
  full_size hk hj

theorem direction_six_cubic_examples (hk : 27500 ≤ k)
    (hg : 272<(2*k)/(2*k).gcd (2*Generic.conductor)) (hj : j ∈ offsets k) :
    Cardinal.mk (groupAt k 3 j) = 𝔠 ∧
    (groupAt k 4 j).Finite ∧ k ≤ (groupAt k 4 j).ncard ∧
    (∃ P, innerPoints P = ∅ ∧ affineClass P ∈ groupAt k 4 j) ∧
    ∀ d ≥ 5, groupAt k d j = ∅ :=
  construct hk hg hj

theorem direction_six_55010 (hm : m ∈ ({378221260,378221264,378221268}:Finset ℕ)) :
    Cardinal.mk (classes 55010 3 m) = 𝔠 ∧
    (classes 55010 4 m).Finite ∧ 27504 ≤ (classes 55010 4 m).ncard ∧
    (∃ P, innerPoints P = ∅ ∧ affineClass P ∈ classes 55010 4 m) ∧
    ∀ d ≥ 5, classes 55010 d m = ∅ := by
  have ha (j) (hj : j ∈ offsets 27504) := direction_six_cubic_examples
    (k:=27504) (by decide) (by decide) hj
  have hb : offsets 27504 = {4,8,12} := by simp [offsets,show 3 ∣ 27504 by decide,show Even 27504 by decide]
  have hc : floorCount 55008=378221256 := by
    have hl (a : ℕ) (he : 2*a + 27504 = 27504^2) : a=378221256 := by omega
    rw [floorCount,show 55008/2=27504 by decide]
    exact hl ((27504:ℕ).choose 2) (Numeric.choose 27504)
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · simpa only [groupAt,countAt,show 2*27504=55008 by decide,hc,show 55008+2=55010 by decide,
      show 378221256+4=378221260 by decide] using ha 4 (by rw [hb];simp)
  · simpa only [groupAt,countAt,show 2*27504=55008 by decide,hc,show 55008+2=55010 by decide,
      show 378221256+8=378221264 by decide] using ha 8 (by rw [hb];simp)
  simpa only [groupAt,countAt,show 2*27504=55008 by decide,hc,show 55008+2=55010 by decide,
    show 378221256+12=378221268 by decide] using ha 12 (by rw [hb];simp)

end Directions
