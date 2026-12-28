module

public import Directions.Conic.WireSpan

/-!
# Counting ties at starts of selected edges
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

def ties (v : Bar) := σ.table.depth (σ.src v)

theorem ties_eq (hv : v₀ ∈ bars P U) :
    σ.ties v₀ = ∑ Y∈U, if IsHit (branch P Y) v₀.2.1 then 1 else 0 := by
  unfold ties Frame.depth
  apply sum_congr rfl
  intro Y _
  simp only [table,src,σ.G.right _ (σ.member hv).1,IsHit]
  congr 1

include σ

theorem contacts (hx : X∈U) (hy : Y∈U) :
    (∑ e∈chosen P X, if IsHit (branch P Y) e.1 then 1 else 0) ≤
      4+(if X=Y then (chosen P X).card else 0) := by
  rw [←card_filter]
  split
  next => exact (card_filter_le ..).trans (by omega)
  next hn =>
    have hc : (X∩Y).card≤4 := by
      by_contra! he
      exact hn ((σ.full _ hx).same σ.reg.gen (σ.full _ hy) (by omega))
    rw [Nat.add_zero]
    apply le_trans _ hc
    apply card_le_card_of_injOn Prod.fst
    · intro e he
      obtain ⟨he,hh⟩ := mem_filter.mp he
      have hm := (ends_mem he).1
      exact mem_inter.mpr ⟨hm,rail_sound (σ.full _ hy) ((σ.full _ hx).sub hm) hh⟩
    intro e he f hf hh
    exact σ.one_origin hx (mem_filter.mp he).1 (mem_filter.mp hf).1 hh

theorem total_ties :
    (∑ v∈bars P U,σ.ties v) ≤ 4*U.card^2+(bars P U).card := by
  rw [bars,sum_sigma,card_sigma,show 4*U.card^2=U.card*(U.card*4) by ring,
    ←smul_eq_mul,←sum_const,←sum_add_distrib]
  apply sum_le_sum
  intro X hx
  rw [sum_congr rfl (fun e he => σ.ties_eq (v₀:=⟨X,e⟩) (mem_sigma.mpr ⟨hx,he⟩)),sum_comm]
  apply (sum_le_sum fun Y hy => σ.contacts hx hy).trans
  simp [sum_add_distrib,hx]

end Survey

end Wiring

end Directions
