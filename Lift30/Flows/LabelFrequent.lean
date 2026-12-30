/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankLate

/-!
# Every nonempty stationary set fills proportional intervals

The proof uses the one-dimensional maximal estimate. Up to a sparse
exceptional set each position is within a fixed distance of a visit.
-/

@[expose] public section
noncomputable section

open Finset Filter MeasureTheory
open scoped Classical
open Directions.BandGap.Lift Directions.BandGap.Lift.Rank

namespace Lift30.Second

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {P : ℕ → Ω → ℤ → Prop} {E : ℤ → Set Ω}

theorem thin_delay [IsFiniteMeasure μ] (hm : ∀ k i, MeasurableSet {ω | P k ω i})
    (hp : ∀ ⦃k l : ℕ⦄, k ≤ l → ∀ ω i, P k ω i → P l ω i)
    (ht : ∀ j : ℤ, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
      ∀ᵐ ω ∂μ, ∀ k i, P k ω (j+i) ↔ P k (T ω) i) :
    ∀ᵐ ω ∂μ, Thin (late P) ω := by
  apply thin_ae
  · intro k
    constructor
    · intro i
      change MeasurableSet ({ω | P k ω i}ᶜ ∩ {ω | ∃ l, P l ω i})
      rw [Set.ofPred_exists]
      exact (hm k i).compl.inter (.iUnion fun l => hm l i)
    intro j
    obtain ⟨T,hT,hs⟩ := ht j
    refine ⟨T,hT,?_⟩
    filter_upwards [hs] with ω hw i
    simp only [late,Set.mem_ofPred_eq,hw]
  · exact fun _ _ h ω hw => ⟨fun hh => hw.1 (hp h ω 0 hh),hw.2⟩
  filter_upwards with ω
  by_cases he : ∃ l, P l ω 0
  · obtain ⟨l,hl⟩ := he
    filter_upwards [eventually_ge_atTop l] with k hk
    exact fun hw => hw.1 (hp hk ω 0 hl)
  exact Eventually.of_forall fun _ hw => he hw.2

def nearby (E : ℤ → Set Ω) (k : ℕ) (ω : Ω) (i : ℤ) :=
  ∃ b ∈ Tail.axis k, ω ∈ E (i+b)

theorem thin_nearby [IsFiniteMeasure μ] (h : Stationary μ E) :
    ∀ᵐ ω ∂μ, Thin (late (nearby E)) ω := by
  apply thin_delay
  · intro k i
    unfold nearby
    rw [Set.ofPred_exists]
    exact .iUnion fun b => (MeasurableSet.const _).inter (h.sets _)
  · intro k l hkl ω i hw
    obtain ⟨b,hb,he⟩ := hw
    exact ⟨b,by simp only [Tail.axis,mem_Icc] at hb ⊢;omega,he⟩
  intro j
  obtain ⟨T,ht,hs⟩ := h.move j
  refine ⟨T,ht,?_⟩
  filter_upwards [hs] with ω hw k i
  simp only [nearby,add_assoc,hw]

def interval (a : ℤ) (m : ℕ) := Icc (a - (m:ℤ)) (a + (m:ℤ))

def visits (E : ℤ → Set Ω) (ω : Ω) (m : ℕ) (a : ℤ) :=
  (interval a (m/8)).filter (fun i => ω ∈ E i)

def Frequent (E : ℤ → Set Ω) (ω : Ω) :=
  (∃ i, ω ∈ E i) → ∃ D : ℕ, 0 < D ∧
    ∀ᶠ m : ℕ in atTop, ∀ a ∈ Tail.axis (m/2), m ≤ D*(visits E ω m a).card

omit [MeasurableSpace Ω] in
theorem frequent_of_thin {ω : Ω} (h : Thin (late (nearby E)) ω) : Frequent E ω := by
  rintro ⟨j,hj⟩
  obtain ⟨k,hk⟩ := h 32
  refine ⟨16*(2*k+1),by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 64,eventually_ge_atTop (16*k)] with m hm hm₀ hm₁ a ha
  let A := interval a (m/16)
  let B := badSet (late (nearby E) k) ω m
  let C := visits E ω m a
  have he : A ⊆ B ∪ (C ×ˢ Tail.axis k).image (fun p => p.1-p.2) := by
    intro i hi
    by_cases hn : nearby E k ω i
    · obtain ⟨b,hb,hb'⟩ := hn
      apply mem_union_right
      refine mem_image.mpr ⟨(i+b,b),mem_product.mpr ⟨mem_filter.mpr ⟨?_,hb'⟩,hb⟩,by simp⟩
      simp only [A,interval,Tail.axis,mem_Icc] at hi hb ⊢
      omega
    apply mem_union_left
    refine mem_filter.mpr ⟨?_,hn,(j-i).natAbs,j-i,?_,?_⟩
    · simp only [A,interval,Tail.axis,mem_Icc] at hi ha ⊢
      omega
    · rw [Tail.axis,mem_Icc,Int.natCast_natAbs]
      exact abs_le.mp le_rfl
    rwa [add_sub_cancel]
  have hc := (card_le_card he).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_image_le _))
  change 32*B.card < m at hm
  rw [card_product,Tail.size_axis,show A.card = 2*(m/16)+1 by
    rw [show A = interval a (m/16) from rfl,interval,Int.card_Icc];omega] at hc
  change m ≤ 16*(2*k+1)*C.card
  rw [mul_assoc,mul_comm (2*k+1)]
  omega

theorem frequent [IsFiniteMeasure μ] (h : Stationary μ E) :
    ∀ᵐ ω ∂μ, Frequent E ω := by
  filter_upwards [thin_nearby h] with ω hw
  exact frequent_of_thin hw

end Lift30.Second

