module

public import Addenda.Asymptotics.SlopeSum29Expansion

/-!
# Treating the smallest displacements

With at most H distinct possible remainders in the unit interval, H+1
candidate magnifications suffice. Each candidate can request its own
accuracy. Their disjoint forbidden intervals avoid any dependence cycle.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.SlopeSum

open scoped Classical Pointwise

open BandGap.Escape28.Clock BandGap.Escape28.Clock.Focus

variable {S T A B U V X Y F : Finset ℝ} {x y a b t u v g : ℝ}
    {L K M N n r q C H R i j : ℕ}


def low (Y : Finset ℝ) (g : ℝ) (p : ℕ) :=
  (core Y g).filter fun t => 0 ≤ t ∧ (p:ℝ)/g*t < 1

theorem magnify (hg : 0 < g) {p p' : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ K)
    (hp' : p*K = p') (hf : ¬Ready Y g p K) :
    (low Y g p').card < (low Y g p).card := by
  have hw (t : ℝ) : (p':ℝ)/g*t = K*((p:ℝ)/g*t) := by
    rw [← hp',Nat.cast_mul]
    ring
  have hv : 1 ≤ (K:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hu : 0 < p := by omega
  unfold Ready at hf
  push Not at hf
  obtain ⟨t,ht,h₁,h₂,h₃⟩ := hf
  apply card_lt_card
  constructor
  · intro y hy
    obtain ⟨hy,ha,hb⟩ := mem_filter.mp hy
    rw [hw] at hb
    exact mem_filter.mpr ⟨hy,ha,(le_mul_of_one_le_left (by positivity) hv).trans_lt hb⟩
  intro hi
  have hh := (mem_filter.mp (hi (mem_filter.mpr ⟨ht,h₁,h₂⟩))).2.2
  rw [hw] at hh
  exact h₃.not_ge hh.le

theorem magnifications (J : ℕ → ℕ) (hj : ∀ p, 2 ≤ J p) (p : ℕ) (hp : 2 ≤ p) (H : ℕ) :
    ∃ B : ℕ, ∀ (Y : Finset ℝ) (g : ℝ), 0 < g → (low Y g p).card ≤ H →
      ∃ i ≤ B, 2 ≤ i ∧ Ready Y g i (J i) := by
  induction H generalizing p with
  | zero =>
    refine ⟨p,fun Y g hg ht => ⟨p,le_rfl,hp,?_⟩⟩
    by_contra hn
    have := magnify hg hp (hj p) rfl hn
    omega
  | succ H ih =>
    have h₀ : 2 ≤ p*J p := hp.trans (Nat.le_mul_of_pos_right _ (by have := hj p; omega))
    obtain ⟨B,h⟩ := ih _ h₀
    refine ⟨B+p,fun Y g hg ht => ?_⟩
    by_cases hh : Ready Y g p (J p)
    · exact ⟨p,by omega,hp,hh⟩
    have := magnify hg hp (hj p) rfl hh
    obtain ⟨i,hi,h₁,h₂⟩ := h Y g hg (by omega)
    exact ⟨i,by omega,h₁,h₂⟩

theorem usable (J : ℕ → ℕ) (hj : ∀ p, 2 ≤ J p) (H : ℕ) :
    ∃ B : ℕ, ∀ (Y : Finset ℝ) (g : ℝ), 0 < g → (core Y g).card ≤ H →
      ∃ i ≤ B, 2 ≤ i ∧ Ready Y g i (J i) := by
  obtain ⟨B,h⟩ := magnifications J hj 2 (by decide) H
  exact ⟨B,fun Y g hg ht => h Y g hg ((card_filter_le _ _).trans ht)⟩

end Directions.SlopeSum
