module

public import Directions.Conic.WireSurvey

/-!
# The selected intervals of a branch have disjoint interiors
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

def interval (e : ℂ × ℂ) := Ico (σ.G.col e.1) (σ.G.col e.2)

theorem disjoint (hx : X∈U) :
    (↑(chosen P X) : Set (ℂ × ℂ)).PairwiseDisjoint σ.interval := by
  intro e he f hf hne
  apply disjoint_left.mpr
  intro i hi hi'
  obtain ⟨hl,hr⟩ := mem_Ico.mp hi
  obtain ⟨hl',hr'⟩ := mem_Ico.mp hi'
  rcases lt_trichotomy (σ.G.col e.1) (σ.G.col f.1) with hh|hh|hh
  · have := σ.follow hx he hf hh
    omega
  · have hs := (σ.full _ hx).sub
    exact hne (σ.one_origin hx he hf (σ.G.inj (hs (ends_mem he).1) (hs (ends_mem hf).1) hh))
  have := σ.follow hx hf he hh
  omega

def motion (f : ℕ → ℕ) (e : ℂ × ℂ) :=
  ∑ j∈σ.interval e,Sweep.gap (f j) (f (j+1))

theorem motion_le (hx : X∈U) (f : ℕ → ℕ) :
    (∑ e∈chosen P X,σ.motion f e) ≤ travel f P.card := by
  unfold motion travel
  rw [←sum_biUnion (σ.disjoint hx)]
  apply sum_le_sum_of_subset
  intro i hi
  obtain ⟨e,he,h⟩ := mem_biUnion.mp hi
  exact mem_range.mpr ((mem_Ico.mp h).2.trans
    (σ.G.bound _ ((σ.full _ hx).sub (ends_mem he).2.1)))

theorem motion_at (f : ℕ → ℕ) (v : Bar) (hi : σ.src v ≤ i) (hj : i≤σ.dst v) :
    Sweep.gap (f (σ.src v)) (f i)≤σ.motion f v.2 := by
  have hh := (travel_bound f hi).trans (travel_mono f hj)
  have he : travel f (σ.src v) + σ.motion f v.2=travel f (σ.dst v) :=
    sum_range_add_sum_Ico _ (hi.trans hj)
  omega

def change (v : Bar) :=
  σ.motion (σ.table.low v.1) v.2 + σ.motion (σ.table.high v.1) v.2

theorem total_change : (∑ v∈bars P U,σ.change v) ≤ 156*U.card^2 := by
  rw [bars,sum_sigma]
  have he (X) (hx : X∈U) :
      (∑ e∈chosen P X,σ.change ⟨X,e⟩) ≤ 2*78*U.card := by
    have ht := σ.table.variation σ.stable hx
    rw [mass] at ht
    simp only [change,sum_add_distrib]
    exact le_trans (Nat.add_le_add (σ.motion_le hx _) (σ.motion_le hx _)) ht
  apply (sum_le_sum he).trans_eq
  rw [sum_const,smul_eq_mul]
  ring

theorem one (hv : v₀∈bars P U) (hw : v₁∈bars P U)
    (ha : i∈σ.interval v₀.2) (hb : i∈σ.interval v₁.2) (he : v₀.1=v₁.1) : v₀=v₁ := by
  rcases v₀ with ⟨X,e⟩
  rcases v₁ with ⟨Y,f⟩
  change X=Y at he
  subst Y
  obtain ⟨hx,he⟩ := part_bar hv
  have hf := (part_bar hw).2
  by_cases hh : e=f
  · rw [hh]
  exact (disjoint_left.mp (σ.disjoint hx he hf hh) ha hb).elim

end Survey

end Wiring

end Directions
