/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.TailProbability
public import Lift30.Ranks.TailSpan

/-!
# Almost sure scarcity of the exceptional windows
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {E : ℕ → Window → Set Ω}

theorem maximal_vanish (h : ∀ N, Stationary μ (E N))
    (hm : Antitone fun N => E N 0)
    (he : ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop, ω ∉ E N 0) (q : ℕ) :
    ∀ᵐ ω ∂μ, ∃ N, ω ∉ maximal (E N) q := by
  have hz : μ (⋂ N, E N 0) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp he)
    intro ω hw ht
    obtain ⟨N,hN⟩ := ht.exists
    exact hN (Set.mem_iInter.mp hw N)
  have hv := tendsto_measure_iInter_atTop (μ:=μ)
    (fun i => ((h i).sets 0).nullMeasurableSet) hm ⟨0,measure_ne_top μ _⟩
  change Tendsto (fun i => μ (E i 0)) atTop (nhds (μ (⋂ N, E N 0))) at hv
  rw [hz] at hv
  have ht : Tendsto (fun N => 16*(q:ℝ)*μ.real (E N 0)) atTop (nhds 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero,mul_zero,measureReal_def] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hv).const_mul (16*(q:ℝ))
  apply ae_iff.mpr
  apply (measureReal_eq_zero_iff ..).mp
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto' ht
  intro N
  exact (measureReal_mono (fun ω hw => by
    by_contra he
    exact hw ⟨N,he⟩)).trans ((h N).maximal_bound q)

theorem ae_sparse (h : ∀ N, Stationary μ (E N)) (hm : Antitone fun N => E N 0)
    (he : ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop, ω ∉ E N 0) (q c : ℕ) :
    ∀ᵐ ω ∂μ, ∃ N, ∀ᶠ r in atTop, q*hits (E N) (box (c*r)) ω < r^2 := by
  filter_upwards [maximal_vanish h hm he ((2*c+1)^2*q)] with ω hω
  obtain ⟨N,hN⟩ := hω
  refine ⟨N,?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hu := outside_maximal hN (c*r)
  rw [mul_assoc] at hu
  have ha : 2*(c*r)+1 ≤ (2*c+1)*r := by linarith only [hr]
  have hb := hu.trans_le (Nat.pow_le_pow_left ha 2)
  rw [mul_pow] at hb
  exact lt_of_mul_lt_mul_left hb (Nat.zero_le _)

variable {K ι : Type*} [Field K] [NumberField K]

def errors (g : Ω → Grid ι) (Q : Ω → ι → K × K) (k N : ℕ) (w : Window) : Set Ω :=
  {ω | ¬ Fits (g ω) (Q ω) k N w}

theorem ae_rare {g : Ω → Grid ι} {Q : Ω → ι → K × K}
    (hs : ∀ k N, Stationary μ (errors g Q k N)) :
    ∀ᵐ ω ∂μ, Rare (g ω) (Q ω) := by
  apply ae_all_iff.mpr
  intro c
  apply ae_all_iff.mpr
  intro k
  apply ae_all_iff.mpr
  intro q
  have hm : Antitone fun N => errors g Q k N 0 :=
    fun _ _ h _ h' he => h' (he.mono h)
  have he : ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop, ω ∉ errors g Q k N 0 := by
    exact Eventually.of_forall fun ω => (eventual_fits (Q ω) (g ω) k 0).mono fun _ hn => not_not.mpr hn
  filter_upwards [ae_sparse (hs k) hm he q c] with ω hω
  obtain ⟨N,hN⟩ := hω
  refine ⟨N,?_⟩
  filter_upwards [hN] with r hr
  apply lt_of_le_of_lt _ hr
  exact Nat.mul_le_mul_left _ (card_le_card (fun _ hw =>
    mem_filter.mpr ⟨(mem_filter.mp hw).1, (mem_filter.mp hw).2⟩))

end Directions.BandGap.Lift.Tail
