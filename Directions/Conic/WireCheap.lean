module

public import Directions.Conic.WireWeight

/-!
# Discarding bars whose rank variation or initial multiplicity is large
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

def cost (v : Bar) := σ.ties v + σ.change v

def keep (K : ℕ) := (bars P U).filter fun v => σ.cost v ≤ K

theorem good (hv : v₀∈σ.keep K) :
    v₀∈bars P U ∧ σ.ties v₀ + σ.change v₀≤K := mem_filter.mp hv

theorem cost_le (h : ∀ X∈U,u≤(lamps P X).card) (ht : 0<T) (hw : U.card≤T*u) :
    (∑ v∈bars P U,σ.cost v)≤641*T*(bars P U).card := by
  simp only [cost,sum_add_distrib]
  have h₁ := Nat.mul_le_mul_left U.card hw
  have h₂ := Nat.mul_le_mul_left T (σ.bars_large h)
  have h₃ := Nat.mul_le_mul_right (bars P U).card ht
  linarith only [σ.total_ties,σ.total_change,h₁,h₂,h₃]

theorem keep_large (h : ∀ X∈U,u≤(lamps P X).card) (ht : 0<T) (hw : U.card≤T*u) :
    U.card*u ≤ 8*(σ.keep (1282*T)).card := by
  let D := (bars P U).filter fun v => ¬σ.cost v ≤ 1282*T
  have hu : 1282*T*D.card≤641*T*(bars P U).card := by
    apply le_trans _ (σ.cost_le h ht hw)
    apply le_trans _ (sum_le_sum_of_subset (show D⊆bars P U from filter_subset ..))
    rw [mul_comm,←smul_eq_mul,←sum_const]
    exact sum_le_sum fun v hv => (lt_of_not_ge (mem_filter.mp hv).2).le
  have hd : 2*D.card≤(bars P U).card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<641*T by positivity)
    linarith only [hu]
  have he : (σ.keep (1282*T)).card + D.card = (bars P U).card :=
    card_filter_add_card_filter_not (fun v => σ.cost v ≤ 1282*T)
  have hx := σ.bars_large h
  omega

end Survey

end Wiring

end Directions
