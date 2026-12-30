/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildSwap
public import Lift30.Flows.FlowIntensity

/-!
# A linear bound on the number of crossings with small past separation
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {Ω : Type*}

namespace Flow

variable (P : Flow Ω) (d : ℤ)

/-- The two particles crossing at the origin had small separation at every
negative time past the cutoff. -/
def narrow (q M : ℕ) : Set Ω := {ω | P.Site d ω} ∩ ⋂ n : ℕ, ⋂ _ : M ≤ n,
  {ω | q * (P.rank ω (-(n:ℤ)) d - P.rank ω (-(n:ℤ)) 0).natAbs ≤ n}

theorem narrow_iff (q M : ℕ) (ω : Ω) :
    ω ∈ P.narrow d q M ↔ P.Site d ω ∧
      ∀ n : ℕ, M ≤ n → q * (P.rank ω (-(n:ℤ)) d - P.rank ω (-(n:ℤ)) 0).natAbs ≤ n := by
  simp [narrow]

theorem narrow_mono (q : ℕ) : Monotone (P.narrow d q) := by
  intro M N h ω hω
  rw [P.narrow_iff] at hω ⊢
  exact ⟨hω.1, fun _ hn => hω.2 _ (h.trans hn)⟩

theorem narrow_count {ω : Ω} (hs : P.Single ω) (q M : ℕ) :
    #{n ∈ range (q * (M+1)) | P.follow.move (n:ℕ) ω ∈ P.narrow d q M} ≤ 3 * (M + 1) := by
  let A := {n ∈ range (q * (M+1)) | P.follow.move (n:ℕ) ω ∈ P.narrow d q M}
  let B := {n ∈ A | M ≤ n}
  have hspl : A ⊆ range M ∪ B := by
    intro n hn
    exact mem_union.mpr <| or_iff_not_imp_left.mpr fun h =>
      mem_filter.mpr ⟨hn, le_of_not_gt (mt mem_range.mpr h)⟩
  have hB : B.card ≤ (Tail.axis M).card := by
    apply card_le_card_of_injOn (fun n : ℕ => P.peer d ω n)
    · intro n hn
      obtain ⟨hn',hN⟩ := mem_filter.mp hn
      obtain ⟨hr,he⟩ := mem_filter.mp hn'
      have h : q * (P.peer d ω n).natAbs ≤ n := ((P.narrow_iff d q M _).mp he).2 _ hN
      have ht := Nat.lt_of_mul_lt_mul_left (h.trans_lt (mem_range.mp hr))
      have ha : |P.peer d ω n| ≤ (M:ℤ) := by
        rw [← Int.natCast_natAbs]
        omega
      exact mem_Icc.mpr (abs_le.mp ha)
    · intro n hn k hk he
      have hn' := ((P.narrow_iff d q M _).mp (mem_filter.mp (mem_filter.mp hn).1).2).1
      have hk' := ((P.narrow_iff d q M _).mp (mem_filter.mp (mem_filter.mp hk).1).2).1
      have h₁ := P.swap_peer d hn'
      have h₂ := P.swap_peer d hk'
      change P.peer d ω n = P.peer d ω k at he
      rw [he] at h₁
      exact Int.ofNat_injective (hs h₁ h₂)
  rw [Tail.size_axis] at hB
  have h := (card_le_card hspl).trans (card_union_le _ _)
  rw [card_range] at h
  change A.card ≤ _
  omega

variable [MeasurableSpace Ω] {μ : Measure Ω} {P}

theorem Stationary.measurable_narrow (h : P.Stationary μ) (q M : ℕ) :
    MeasurableSet (P.narrow d q M) := by
  refine (h.measurable_site d).inter (MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    measurableSet_le ?_ measurable_const)
  exact (measurable_of_countable fun z : ℤ => q * z.natAbs).comp
    ((h.ranks (-(n:ℤ)) d).sub (h.ranks _ 0))

variable [IsFiniteMeasure μ]

theorem Stationary.narrow_bound (h : P.Stationary μ) (hs : ∀ᵐ ω ∂μ, P.Single ω)
    {q : ℕ} (hq : 0 < q) (M : ℕ) :
    (q:ℝ) * μ.real (P.narrow d q M) ≤ 3 * μ.real Set.univ := by
  have hr : (range (q * (M + 1))).Nonempty := nonempty_range_iff.mpr (by positivity)
  have ht := intensity_scaled (fun i : ℕ => h.follow i) (h.measurable_narrow d q M) _ hr
    (q := q) (D := 3)
  norm_num at ht
  apply ht
  filter_upwards [hs] with ω hω
  exact (Nat.mul_le_mul_left q (P.narrow_count d hω q M)).trans_eq (by ring)

end Flow

end Directions.BandGap.Lift.Rank.Wild
