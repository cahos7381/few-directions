module

public import Directions.Reduction.CanopyRoof

/-!
# Fractional sizes, directional excess and rank margins
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Canopy

open Filter MeasureTheory Frost Fekete BandGap
open scoped Classical Topology
variable {Q R S T : ℕ → Finset ℂ} {μ ν ρ Λ : Measure ℂ}
    {C α B β : ℝ} {φ ψ : ℕ → ℕ} {x v : ℂ} {b : ℕ → ℕ}

variable {u : ℕ → ℂ} {a : ℕ → ℂ → ℂ} {F : ℂ → ℝ}
    {E M ε : ℝ} {r : ℕ → ℕ}
open Bearing Wiring
variable {P : Finset ℂ} {n l k m : ℕ} {L H t : ℝ}

def size (Q : ℕ → Finset ℂ) (β : ℝ) := fun i => ⌊β*(Q i).card⌋₊

theorem size_le (Q : ℕ → Finset ℂ) (hβ : 0<β) (i : ℕ) :
    (size Q β i:ℝ) ≤ β*(Q i).card :=
  Nat.floor_le (by positivity)

theorem fraction (h : Cloud atTop Q R μ C α B) (hβ : 0<β) :
    Portion Q (size Q β) β := by
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop h.cast_size
  have hl : Tendsto (fun i => β-1/((Q i).card:ℝ)) atTop (𝓝 β) := by
    simpa using (tendsto_const_nhds (x:=β)).sub ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [h.card_pos] with i hi
    rw [sub_le_iff_le_add,←add_div]
    exact (le_div_iff₀ hi).mpr (Nat.lt_floor_add_one _).le
  filter_upwards [h.card_pos] with i hi using (div_le_iff₀ hi).mpr (size_le Q hβ i)

theorem small_rank (hb : Portion Q b β) (hβ : 0<β) (hr : Thin atTop Q r) :
    ∀ᶠ i in atTop, r i<b i := by
  filter_upwards [hr.eventually_lt hb hβ] with i hi
  by_contra! hu
  exact (not_le_of_gt hi)
    (div_le_div_of_nonneg_right (by exact_mod_cast hu) (by positivity))

theorem ratio_bound (h : Cloud atTop Q R μ C α B) (hd : DirectionLaw Q Λ) (hβ : 0<β) :
    ∀ᶠ i in atTop, 2*((lines (Q i)).card:ℝ)+3 ≤ (3+β)*(Q i).card := by
  have ht := ((hd.ratio.const_mul 2).add
    ((tendsto_const_nhds (x:=(3:ℝ))).div_atTop h.cast_size))
  have hs : 2*Λ.real Set.univ + 0 < 3+β := by linarith [hd.mass]
  filter_upwards [ht.eventually_lt_const hs,h.card_pos] with i hi hu
  rw [card_lines]
  unfold directionRatio at hi
  rw [←mul_div_assoc,←add_div] at hi
  exact ((div_lt_iff₀ hu).mp hi).le

theorem rank_forces (hg : Regular P) (hv : v.im≠0)
    (hk : k<l) (hw : Reaches P.card l k E v (cubic P v) P L) :
    3*P.card ≤ 2*l+2*(lines P).card+1 := by
  obtain ⟨Z,hZ,hv'⟩ := hw
  rw [cubic_matrix hg] at hv'
  exact Lancet.nonzero_bound hg hv (hZ.1.trans_lt hk)
    (norm_pos_iff.mp ((Real.exp_pos _).trans_le hv'))

theorem floor_ratio (h : Cloud atTop Q R μ C α B) (hd : DirectionLaw Q Λ)
    (hl : ∀ᶠ i in atTop, 3*(Q i).card ≤ 2*b i+2*(lines (Q i)).card+1)
    (hb : Portion Q b β) : 3/2 ≤ Λ.real Set.univ + β := by
  have ht := (((hb.const_mul 2).add (hd.ratio.const_mul 2)).add
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop h.cast_size))
  suffices 3 ≤ 2*β+2*Λ.real Set.univ+0 by linarith
  apply ge_of_tendsto ht
  filter_upwards [hl,h.card_pos] with i hi hu
  rw [card_lines] at hi
  unfold directionRatio
  rw [←mul_div_assoc,←mul_div_assoc,←add_div,←add_div]
  apply (le_div_iff₀ hu).mpr
  exact_mod_cast hi

end Canopy

end Directions
