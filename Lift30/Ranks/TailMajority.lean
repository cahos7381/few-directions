/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.TailTransition

/-!
# A uniform majority from increasingly saturated local windows
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

variable {ι : Type*} {g : Grid ι} {C : ℕ → ι → Prop} {P : ℕ → Finset ι}

structure Sweep (g : Grid ι) (P : ℕ → Finset ι) : Prop where
  size : ∀ r, (P r).card = 2*r+1
  nested : ∀ r, P r ⊆ P (r+1)
  cover : ∃ c : ℕ, ∀ᶠ r in atTop, 2*omitted g (P r) (c*r) ≤ r^2

def Scarce (g : Grid ι) (C : ℕ → ι → Prop) : Prop :=
  ∃ B : ℕ, ∀ c k q : ℕ, ∃ N₀ : ℕ, ∀ᶠ r in atTop, ∀ N ≥ N₀,
    q*exceptional g k (C N) (c*r) B < r^2

def Exhausts (C : ℕ → ι → Prop) : Prop := ∀ i, ∀ᶠ N in atTop, C N i

theorem Sweep.majority (h : Sweep g P) (he : Exhausts C) (hs : Scarce g C) :
    ∀ᶠ N in atTop, ∀ r : ℕ, Majority (P r) (C N) := by
  obtain ⟨c,hc⟩ := h.cover
  obtain ⟨B,hs⟩ := hs
  obtain ⟨M,hM⟩ := hs (c+1) (width c B) (2*(width c B+1))
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((hc.and hM).and (eventually_ge_atTop (width c B)))
  have h₀ : ∀ᶠ N in atTop, ∀ i ∈ P R, C N i :=
    (eventually_all_finset _).mpr (fun i _ => he i)
  filter_upwards [h₀,eventually_ge_atTop M] with N hN hM'
  intro r
  induction r with
  | zero =>
    have hsub := monotone_nat_of_le_succ h.nested (Nat.zero_le R)
    have ht : (P 0).filter (C N) = P 0 :=
      filter_true_of_mem (fun i hi => hN i (hsub hi))
    simp [Majority,ht,h.size]
  | succ r ih =>
    apply step (h.nested r) (h.size r) (h.size (r+1)) ih
    rcases le_total R (r+1) with h₁ | h₁
    · obtain ⟨⟨ho,hb⟩,hw⟩ := hR _ h₁
      exact no_half (h.size _) hw ho (hb N hM')
    have hsub := monotone_nat_of_le_succ h.nested h₁
    have ht : (P (r+1)).filter (C N) = P (r+1) :=
      filter_true_of_mem (fun i hi => hN i (hsub hi))
    rw [ht,h.size]
    omega

theorem Sweep.contra (h : Sweep g P) (he : Exhausts C) (hs : Scarce g C)
    (hl : ∀ N : ℕ, ∀ᶠ r in atTop, 2*((P r).filter (C N)).card ≤ (P r).card) : False := by
  obtain ⟨N,hN⟩ := (h.majority he hs).exists
  obtain ⟨r,hr⟩ := (hl N).exists
  exact (not_lt.mpr hr) (hN r)

end Directions.BandGap.Lift.Tail
