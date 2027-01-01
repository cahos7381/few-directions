/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.AnchorPair

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-- A consecutive rank event, possibly empty or unbounded. -/
def Slice (P : ℕ → Prop) : Prop :=
  ∀ ⦃i j k⦄, i ≤ j → j ≤ k → P i → P k → P j

def mass (a n : ℕ) (P : ℕ → Prop) := hits P a n / n

variable {a n b m : ℕ} {P Q : ℕ → Prop} {f : ℕ → ℝ} {s t : ℝ}

theorem slice_bar (b m : ℕ) : Slice (fun i => i ∈ bar b m) := by
  intro i j k hij hjk hi hk
  exact mem_bar.mpr ⟨(mem_bar.mp hi).1.trans hij,hjk.trans_lt (mem_bar.mp hk).2⟩

theorem slice_closed (h : Monotone f) (s t : ℝ) : Slice (fun i => s ≤ f i ∧ f i ≤ t) := by
  intro i j k hij hjk hi hk
  exact ⟨hi.1.trans (h hij),(h hjk).trans hk.2⟩

theorem slice_open (h : Monotone f) (s t : ℝ) : Slice (fun i => s < f i ∧ f i < t) := by
  intro i j k hij hjk hi hk
  exact ⟨hi.1.trans_le (h hij),(h hjk).trans_lt hk.2⟩

theorem slice_half (h : Monotone f) (s t : ℝ) : Slice (fun i => s ≤ f i ∧ f i < t) := by
  intro i j k hij hjk hi hk
  exact ⟨hi.1.trans (h hij),(h hjk).trans_lt hk.2⟩

theorem Slice.bar_eq (h : Slice P) (a n : ℕ) :
    ∃ b m, Inside a n b m ∧ (bar a n).filter P = bar b m := by
  let S := (bar a n).filter P
  rcases S.eq_empty_or_nonempty with he|he
  · exact ⟨a,0,⟨le_rfl,by omega⟩,he.trans (by simp [bar])⟩
  let b := S.min' he
  let c := S.max' he
  have hb : b ∈ S := min'_mem ..
  have hc : c ∈ S := max'_mem ..
  have hl := (mem_bar.mp (mem_filter.mp hb).1).1
  have hr := (mem_bar.mp (mem_filter.mp hc).1).2
  have hh : b ≤ c := min'_le _ _ hc
  refine ⟨b,c+1-b,⟨hl,by omega⟩,?_⟩
  ext i
  constructor
  · intro hi
    have hi' : i ≤ c := le_max' _ _ hi
    exact mem_bar.mpr ⟨min'_le _ _ hi,by omega⟩
  intro hi
  obtain ⟨h₁,h₂⟩ := mem_bar.mp hi
  have h₃ : i ≤ c := by omega
  exact mem_filter.mpr ⟨mem_bar.mpr ⟨hl.trans h₁,h₃.trans_lt hr⟩,
    h h₁ h₃ (mem_filter.mp hb).2 (mem_filter.mp hc).2⟩

theorem mass_bar (h : Inside a n b m) :
    mass a n (fun i => i ∈ bar b m) = m/(n:ℝ) := by
  rw [mass,hits]
  apply congrArg (fun x : ℝ => x / n)
  apply congrArg (Nat.cast : ℕ → ℝ)
  refine Eq.trans ?_ (bar_size b m)
  apply congrArg Finset.card
  ext i
  simp only [mem_filter]
  exact ⟨And.right,fun hi => ⟨h.sub hi,hi⟩⟩

theorem mass_nonneg (a n : ℕ) (P : ℕ → Prop) : 0 ≤ mass a n P :=
  div_nonneg (hits_nonneg ..) (Nat.cast_nonneg _)

theorem mass_le_one (a n : ℕ) (P : ℕ → Prop) : mass a n P ≤ 1 :=
  div_le_one_of_le₀ (hits_upper ..) (Nat.cast_nonneg _)

theorem Slice.test (h : Slice P) (a n : ℕ) (Q : ℕ → Prop) :
    |hits (fun i => P i ∧ Q i) a n - mass a n P * hits Q a n| ≤ 2 * error Q a n := by
  obtain ⟨b,m,hb,he⟩ := h.bar_eq a n
  have h₁ : hits P a n = m := by rw [hits,he,bar_size]
  have h₂ : hits (fun i => P i ∧ Q i) a n = hits Q b m := by
    rw [hits,hits,←he]
    apply congrArg (Nat.cast : ℕ → ℝ)
    apply congrArg Finset.card
    ext i
    simp only [mem_filter,and_assoc]
  rw [mass,h₁,h₂]
  exact hb.test Q

end Directions.BandGap.Lift.Polar
