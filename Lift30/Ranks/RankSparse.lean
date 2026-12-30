/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankOrigins

public import Lift30.Ranks.TailDensity

/-!
# Translating the square maximal estimate to two-sided spatial intervals
-/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift.Rank

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def strip (E : ℤ → Set Ω) (p : Tail.Window) := E p.2

def badSet (E : ℤ → Set Ω) (ω : Ω) (n : ℕ) :=
  (Tail.axis n).filter fun i => ω ∈ E i

theorem Stationary.strip_law {E : ℤ → Set Ω} (h : Stationary μ E) :
    Tail.Stationary μ (strip E) := by
  refine ⟨fun p => h.sets p.2,?_⟩
  intro p
  obtain ⟨T,ht,hm⟩ := h.move p.2
  refine ⟨T,ht,?_⟩
  filter_upwards [hm] with ω hw w
  exact hw w.2

omit [MeasurableSpace Ω] in
theorem strip_count (E : ℤ → Set Ω) (ω : Ω) (n : ℕ) :
    n * (badSet E ω n).card ≤ Tail.hits (strip E) (Tail.box n) ω := by
  have h : n ≤ (Tail.axis n).card := by rw [Tail.size_axis]; omega
  apply (Nat.mul_le_mul_right _ h).trans
  rw [← card_product]
  apply card_le_card
  intro p hp
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  obtain ⟨hc,hd⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,hd⟩

variable [IsFiniteMeasure μ] {E : ℕ → ℤ → Set Ω}

def Thin (E : ℕ → ℤ → Set Ω) (ω : Ω) : Prop :=
  ∀ q : ℕ, ∃ N, ∀ᶠ n in atTop, q*(badSet (E N) ω n).card < n

theorem thin_ae (h : ∀ N, Stationary μ (E N)) (hm : Antitone fun N => E N 0)
    (he : ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop, ω ∉ E N 0) :
    ∀ᵐ ω ∂μ, Thin E ω := by
  unfold Thin
  apply ae_all_iff.mpr
  intro q
  filter_upwards [Tail.ae_sparse (E:=fun N => strip (E N))
    (fun N => (h N).strip_law) hm he q 1] with ω hw
  obtain ⟨N,hN⟩ := hw
  refine ⟨N,?_⟩
  filter_upwards [hN] with n hn
  rw [one_mul,sq] at hn
  have hb := (Nat.mul_le_mul_left q (strip_count (E N) ω n)).trans_lt hn
  rw [mul_left_comm] at hb
  exact lt_of_mul_lt_mul_left hb (Nat.zero_le _)

end Directions.BandGap.Lift.Rank

