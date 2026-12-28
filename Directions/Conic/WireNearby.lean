module

public import Directions.Conic.WireTraffic

/-!
# The short bars have few possible right endpoints
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep Sweep.Equation
variable {U : Finset (Finset ℂ)} {f : Branch} {b₁ : Bool}
  {e₁ e₂ e₃ : ℂ × ℂ} {R T L : ℕ}
variable {v₀ v₁ : Bar} {D : Finset Bar}

namespace Survey
variable (σ : Survey P U)

def close (K L i : ℕ) :=
  (σ.near K i).filter fun j => i<j ∧ (σ.stretch K i j).card<L

def closePairs (K L : ℕ) := (range P.card).biUnion fun i =>
  (σ.close K L i).image fun j => (i,j)

theorem few_targets (K L i : ℕ) : (σ.close K L i).card≤L := by
  let A := σ.close K L i
  rcases A.eq_empty_or_nonempty with hh|hh
  · change A.card≤L
    simp [hh]
  have hk := max'_mem A hh
  have ha := (mem_filter.mp hk).2.2
  apply le_trans _ ha.le
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1,le_max' A j hj⟩

theorem pairs_bound (K L : ℕ) : (σ.closePairs K L).card ≤ P.card*L := by
  apply card_biUnion_le.trans
  rw [←card_range P.card,←smul_eq_mul,←sum_const,card_range]
  apply sum_le_sum
  intro i _
  exact card_image_le.trans (σ.few_targets K L i)

def pair (v : Bar) := (σ.src v,σ.dst v)

theorem repeated (hD : D⊆bars P U) (z : ℕ × ℕ) :
    (D.filter fun v => σ.pair v=z).card≤12 := by
  let e := (σ.G.read z.1,σ.G.read z.2)
  have he (v) (hv : v∈D.filter fun v => σ.pair v=z) : v.2=e := by
    obtain ⟨hv,hh⟩ := mem_filter.mp hv
    obtain ⟨h₀,h₁⟩ := σ.member (hD hv)
    unfold e
    rw [←hh]
    change v.2=(σ.G.read (σ.G.col v.2.1),σ.G.read (σ.G.col v.2.2))
    rw [σ.G.right _ h₀,σ.G.right _ h₁]
  apply le_trans _ (chosen_repeats σ.reg U e)
  apply card_le_card_of_injOn Sigma.fst
  · intro v hv
    rw [←he v hv]
    exact mem_filter.mpr (part_bar (hD (mem_filter.mp hv).1))
  intro v hv w hw hh
  exact Sigma.ext hh (heq_of_eq ((he _ hv).trans (he _ hw).symm))

end Survey

end Wiring

end Directions
