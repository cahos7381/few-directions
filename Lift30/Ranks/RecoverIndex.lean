/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalRowLaw

/-!
# Choosing two intrinsic rational cuts in the speed order
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank


open MeasureTheory Function

namespace Gauge
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Flow Ω}
  {σ τ : ℤ → ℝ} {e : ℤ ≃ ℤ}

def cuts : ℕ → ℚ × ℚ := (exists_surjective_nat (ℚ × ℚ)).choose

def Fits (σ : ℤ → ℝ) (p : ℚ × ℚ) :=
  ∃ i j k l, σ i < p.1 ∧ p.1 < σ j ∧ σ j < σ k ∧ σ k < p.2 ∧ p.2 < σ l

theorem has_cuts (h : Injective σ) : ∃ p, Fits σ p := by
  obtain ⟨S,hs,he⟩ := (Set.infinite_range_of_injective h).exists_subset_card_eq 4
  have ha (i : Fin 4) : ∃ j, σ j = S.orderEmbOfFin he i :=
    hs (S.orderEmbOfFin_mem he i)
  choose f hf using ha
  have hm : StrictMono (σ ∘ f) := by
    rw [show σ ∘ f = ⇑(S.orderEmbOfFin he) from funext hf]
    exact (S.orderEmbOfFin he).strictMono
  obtain ⟨a,h₁,h₂⟩ := exists_rat_btwn (hm (by decide : (0 : Fin 4) < 1))
  obtain ⟨b,h₃,h₄⟩ := exists_rat_btwn (hm (by decide : (2 : Fin 4) < 3))
  exact ⟨(a,b),f 0,f 1,f 2,f 3,h₁,h₂,hm (by decide : (1 : Fin 4) < 2),h₃,h₄⟩

def candidate (σ : ℤ → ℝ) (n : ℕ) := Fits σ (cuts n) ∨ ¬∃ p, Fits σ p

theorem exists_index (σ : ℤ → ℝ) : ∃ n, candidate σ n := by
  by_cases he : ∃ p, Fits σ p
  · obtain ⟨p,hp⟩ := he
    obtain ⟨n,hn⟩ := (exists_surjective_nat (ℚ × ℚ)).choose_spec p
    exact ⟨n,.inl (by rwa [cuts,hn])⟩
  exact ⟨0,.inr he⟩

def index (σ : ℤ → ℝ) := Nat.find (exists_index σ)

theorem fits_index (h : Injective σ) : Fits σ (cuts (index σ)) :=
  (Nat.find_spec (exists_index σ)).resolve_right (not_not.mpr (has_cuts h))

theorem fits_move (h : ∀ i, τ (e i) = σ i) (p : ℚ × ℚ) :
    Fits σ p ↔ Fits τ p := by
  constructor
  · rintro ⟨i,j,k,l,he⟩
    exact ⟨e i,e j,e k,e l,by simpa only [h] using he⟩
  rintro ⟨i,j,k,l,he⟩
  exact ⟨e.symm i,e.symm j,e.symm k,e.symm l,by
    simpa only [← h,Equiv.apply_symm_apply] using he⟩

theorem index_move (h : ∀ i, τ (e i) = σ i) : index τ = index σ := by
  have hi (n : ℕ) : candidate σ n ↔ candidate τ n := by
    simp_rw [candidate,fits_move h]
  exact Nat.le_antisymm (Nat.find_min' (exists_index τ)
    ((hi _).mp (Nat.find_spec (exists_index σ))))
    (Nat.find_min' (exists_index σ) ((hi _).mpr (Nat.find_spec (exists_index τ))))

theorem measurable_fits (hs : F.Stationary μ) (p : ℚ × ℚ) :
    MeasurableSet {x | Fits (F.speed x) p} := by
  simp only [Fits,Set.ofPred_exists,Set.ofPred_and]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun l => ?_
  exact (measurableSet_lt (hs.measurable_speed i) measurable_const).inter
    ((measurableSet_lt measurable_const (hs.measurable_speed j)).inter
      ((measurableSet_lt (hs.measurable_speed j) (hs.measurable_speed k)).inter
        ((measurableSet_lt (hs.measurable_speed k) measurable_const).inter
          (measurableSet_lt measurable_const (hs.measurable_speed l)))))

theorem measurable_candidate (hs : F.Stationary μ) (n : ℕ) :
    MeasurableSet {x | candidate (F.speed x) n} := by
  change MeasurableSet ({x | Fits (F.speed x) (cuts n)} ∪ {x | ∃ p, Fits (F.speed x) p}ᶜ)
  rw [Set.ofPred_exists]
  exact (measurable_fits hs _).union (MeasurableSet.iUnion (measurable_fits hs)).compl

end Gauge

end Directions.BandGap.Lift.Rank
