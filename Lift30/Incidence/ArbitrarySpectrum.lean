/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryClassify
public import Lift30.Pencils.Wheel

/-!
# The exact orders where the first exceptional count is attainable
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Literal

variable {P : Finset ℂ} {B n : ℕ}

namespace Wheel

/-- High line caps allow both polygon parities modulo sixty.
The shifted model needs an odd multiple of thirty. -/
def Admissible (B n : ℕ) : Prop :=
  n%30 = 2+n%2 ∧ (B < 4+n%2 → n%60 = 32+n%2)

theorem admissible_iff : Admissible B n ↔
    ∃ k : ℕ, n = 30*k+2+n%2 ∧ (B < 4+n%2 → Odd k) := by
  unfold Admissible
  constructor
  · intro h
    refine ⟨n/30,by omega,fun he => ?_⟩
    have := h.2 he
    rw [Nat.odd_iff]
    omega
  rintro ⟨k,hk,ho⟩
  refine ⟨by omega,fun he => ?_⟩
  have := Nat.odd_iff.mp (ho he)
  omega

theorem Canonical.admissible (hc : Canonical P B) : Admissible B P.card :=
  admissible_iff.mpr hc.sizes

theorem Admissible.realize (h : Admissible B n) (hb : 3 ≤ B) (hn : 4 ≤ n) :
    ∃ P : Finset ℂ, P.card = n ∧ LineBound P B ∧ ¬EllipseOrCentre P ∧
      (lines P).card + threshold B n = 2*n+1 := by
  obtain ⟨k,hk,ho⟩ := admissible_iff.mp h
  have hk' : 0 < k := by omega
  by_cases hc : B < 4+n%2
  · obtain ⟨P,g⟩ := pair_six ceiling hk' (ho hc)
    by_cases he : n%2 = 0
    · have := g.without
      have := g.count
      refine ⟨P,by omega,g.cap.weaken hb,g.exceptional,?_⟩
      unfold threshold
      split_ifs <;> omega
    have := g.withCentre
    have := g.countCentre
    refine ⟨insert 0 P,by omega,g.capCentre.weaken hb,g.exceptionalCentre,?_⟩
    unfold threshold
    split_ifs <;> omega
  obtain ⟨P,g⟩ := pair_seven ceiling hk'
  by_cases he : n%2 = 0
  · have := g.without
    have := g.count
    refine ⟨P,by omega,g.cap.weaken (by omega),g.exceptional,?_⟩
    unfold threshold
    split_ifs <;> omega
  have := g.withCentre
  have := g.countCentre
  refine ⟨insert 0 P,by omega,g.capCentre.weaken (by omega),g.exceptionalCentre,?_⟩
  unfold threshold
  split_ifs <;> omega

end Wheel

/-- All bounded-collinearity exceptions at the sharp gap or better are
the explicitly specified affine images. -/
theorem bounded_wheel_classification (B : ℕ) (hB : 3 ≤ B) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card →
      ((LineBound P B ∧ ¬EllipseOrCentre P ∧
        (slopes P).card + Wheel.threshold B P.card ≤ 2*P.card+1) ↔
      ∃ F : PlaneMap, Wheel.Canonical (P.image F) B) := by
  obtain ⟨N,hN⟩ := bounded_chief 2 B le_rfl
  refine ⟨N+9000000*2^7,?_⟩
  intro P hn
  rw [card_slopes]
  constructor
  · rintro ⟨hb,he,hm⟩
    have := Wheel.threshold_low B P.card
    have ha := hN P hb (by omega) (by omega)
    have hl : 2*P.card < (lines P).card + Wheel.threshold B P.card :=
      lt_of_not_ge (fun h => he (ha.sharp Wheel.ceiling hb (by omega) h))
    exact (ha.edge_iff hb (by omega)).mp ⟨he,by omega⟩
  rintro ⟨F,hc⟩
  exact ⟨hc.pullback.2.2 hB,hc.pullback.1,hc.pullback.2.1.le⟩

/-- Necessary and sufficient congruences for the extremal orders. -/
theorem bounded_wheel_orders (B : ℕ) (hB : 3 ≤ B) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ((∃ P : Finset ℂ, P.card = n ∧ LineBound P B ∧ ¬EllipseOrCentre P ∧
        (slopes P).card + Wheel.threshold B n = 2*n+1) ↔ Wheel.Admissible B n) := by
  obtain ⟨N,hN⟩ := bounded_wheel_classification B hB
  refine ⟨N+4,?_⟩
  intro n hn
  constructor
  · rintro ⟨P,rfl,hb,he,hm⟩
    obtain ⟨F,hc⟩ := (hN P (by omega)).mp ⟨hb,he,hm.le⟩
    have := hc.admissible
    rwa [card_image_of_injective _ F.injective] at this
  intro h
  obtain ⟨P,hp,hb,he,hm⟩ := h.realize hB (by omega)
  exact ⟨P,hp,hb,he,by rwa [card_slopes]⟩

/-- For all other orders the direction cutoff improves by at least one. -/
theorem bounded_ellipse_extra (B : ℕ) (hB : 3 ≤ B) :
    ∃ N : ℕ, ∀ P : Finset ℂ, LineBound P B → N ≤ P.card → ¬Wheel.Admissible B P.card →
      (slopes P).card + Wheel.threshold B P.card ≤ 2*P.card+1 → EllipseOrCentre P := by
  obtain ⟨N,hN⟩ := bounded_wheel_classification B hB
  refine ⟨N,?_⟩
  intro P hb hn h hm
  by_contra he
  obtain ⟨F,hc⟩ := (hN P hn).mp ⟨hb,he,hm⟩
  apply h
  have := hc.admissible
  rwa [card_image_of_injective _ F.injective] at this

end Directions.BandGap.Lift

