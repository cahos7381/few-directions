module

public import Directions.Conic.WireNearby

/-!
# Balancing long and short retained edges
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

def short (K L : ℕ) := (σ.keep K).filter fun v => (σ.traffic K v).card<L

theorem short_le (K L : ℕ) : (σ.short K L).card ≤ P.card*L*12 := by
  have hf : Set.MapsTo σ.pair ↑(σ.short K L) ↑(σ.closePairs K L) := by
    intro v hv
    obtain ⟨hv,hk⟩ := mem_filter.mp hv
    have hs := σ.columns (σ.good hv).1
    exact mem_biUnion.mpr ⟨σ.src v,mem_range.mpr (hs.1.trans hs.2),
      mem_image.mpr ⟨σ.dst v,mem_filter.mpr ⟨σ.distance hv,hs.1,hk⟩,rfl⟩⟩
  have hh (z) (_ : z∈σ.closePairs K L) :
      ((σ.short K L).filter fun v => σ.pair v=z).card ≤ 12 :=
    σ.repeated (fun _ hv => (σ.good (mem_filter.mp hv).1).1) z
  rw [card_eq_sum_card_fiberwise hf]
  apply (sum_le_sum hh).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (σ.pairs_bound ..)

theorem dichotomy (hk : 0<K) (L : ℕ) :
    L*(σ.keep K).card ≤ L*(P.card*L*12) + P.card*(8*K) := by
  let D := (σ.keep K).filter fun v => ¬ (σ.traffic K v).card < L
  have h : L*D.card ≤ P.card*(8*K) := by
    apply le_trans _ (σ.traffic_sum hk)
    apply le_trans _ (sum_le_sum_of_subset (show D⊆σ.keep K from filter_subset ..))
    rw [mul_comm,←smul_eq_mul,←sum_const]
    exact sum_le_sum fun _ hv => le_of_not_gt (mem_filter.mp hv).2
  have he : (σ.short K L).card + D.card=(σ.keep K).card :=
    card_filter_add_card_filter_not _
  rw [←he,mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (σ.short_le K L)) h

include σ

theorem bound (h : ∀ X∈U,u≤(lamps P X).card) (ht : 0<T) (hw : U.card≤T^2*u) :
    U.card*u≤5615*P.card*T := by
  have he := σ.keep_large h (show 0<T^2 by positivity) hw
  have hl := σ.dichotomy (show 0<1282*T^2 by positivity) (30*T)
  apply Nat.le_of_mul_le_mul_left _ ht
  linarith only [Nat.mul_le_mul_left T he,hl,Nat.zero_le (P.card*T^2)]

end Survey

end Wiring

end Directions
