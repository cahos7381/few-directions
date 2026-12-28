module

public import Directions.Conic.WireNarrow

/-!
# A uniform bound for all bars visiting one column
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

theorem column_bound (hk : 0<K) (i : ℕ) :
    ((σ.keep K).filter fun v => i∈σ.traffic K v).card ≤ 8*K := by
  let D := (σ.keep K).filter fun v => i∈σ.traffic K v
  let F := D.image Sigma.fst
  have he (v) (hv : v∈D) := (σ.good (mem_filter.mp hv).1).1
  have hp (v) (hv : v∈D) : i-1∈σ.interval v.2 := by
    have hl : σ.src v < i ∧ i≤σ.dst v := (mem_filter.mp (mem_filter.mp hv).2).2
    rw [interval,mem_Ico]
    unfold src dst at hl
    omega
  have hin : Set.InjOn (fun v : Bar => v.1) ↑D := by
    intro v hv w hw hh
    exact σ.one (he v hv) (he w hw) (hp v hv) (hp w hw) hh
  have hu : F⊆U := image_subset_iff.mpr fun v hv => (part_bar (he _ hv)).1
  let L := 2*K
  let b := σ.rankAt i / L
  have hl : b*L≤σ.rankAt i := Nat.div_mul_le_self ..
  have hh : σ.rankAt i < b*L+L := Nat.lt_div_mul_add (by unfold L;positivity)
  have hf : F.card≤4*L := by
    have ha (a) (ha : a∈F) :
        b*L≤σ.table.low a i+L ∧ σ.table.high a i≤b*L+3*L := by
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      obtain ⟨hv,hi⟩ := mem_filter.mp hv
      have := σ.narrow hv hi
      unfold L at *
      omega
    simpa [table] using σ.table.between hu (fun a h => (ha a h).1) (fun a h => (ha a h).2)
  unfold F at hf
  rw [card_image_of_injOn hin] at hf
  exact hf.trans_eq (by unfold L;ring)

theorem traffic_sum (hk : 0<K) :
    (∑ v∈σ.keep K, (σ.traffic K v).card) ≤ P.card*(8*K) := by
  have he (v) (_ : v∈σ.keep K) :
      (σ.traffic K v).card=∑ i∈range P.card,if i∈σ.traffic K v then 1 else 0 := by
    rw [←card_filter]
    congr 1
    ext i
    exact ⟨fun h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,h⟩,fun h => (mem_filter.mp h).2⟩
  rw [sum_congr rfl he,sum_comm]
  simpa only [card_filter,sum_const,smul_eq_mul,card_range] using
    sum_le_sum (s:=range P.card) fun i _ => σ.column_bound hk i

end Survey

end Wiring

end Directions
