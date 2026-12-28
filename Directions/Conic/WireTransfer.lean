module

public import Directions.Conic.WireAperture

/-!
# Transferring marks between overlapping windows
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

variable {R T L H W D B₁ : ℕ} {I : Finset ℕ} {a₀ a₁ : ℕ × ℂ}
namespace Local

def stretch (r b : ℕ) := r+b+100

theorem identify (hP : Regular P) (h : whole P s (stretch r b₀) p)
    (ht : Tied P s p X) (hi : i<r) (hj : j<b₀) (ha : Accepts P 0 (s+(i+j+97)) p) :
    next P (s+(i+j+97)) p∈lamps P X ∧
    (R≤(lamps P X).card → Accepts P R (s+(i+j+97)) p) := by
  obtain ⟨he,Y,hg,hl,hr,hq,_⟩ := ha
  rw [he.at_tick] at hl hr hg
  have hu : i+j+97<stretch r b₀ := by unfold stretch;omega
  have hy := hl.unique hP hg (hP.interval h hu ht)
  subst Y
  refine ⟨hq,fun hR => ⟨he,X,?_⟩⟩
  rw [he.at_tick]
  exact ⟨hg,hl,hr,hq,hR⟩

theorem tally_small (hP : Regular P) (h : whole P s (stretch r b₀) p) (ht : Tied P s p X) :
    tally P s r b₀ 0 p ≤ b₀*(lamps P X).card := by
  simp only [tally,card_filter]
  rw [sum_comm,←card_range b₀,←smul_eq_mul,←sum_const,card_range]
  apply sum_le_sum
  intro j hj
  rw [←card_filter]
  apply card_le_card_of_injOn (fun i => next P (s+(i+j+97)) p)
  · intro i hi
    obtain ⟨hi,hh⟩ := mem_filter.mp hi
    exact (identify (R:=0) hP h ht (mem_range.mp hi) (mem_range.mp hj) hh).1
  intro i hi l hl he
  have ha := (mem_filter.mp hi).2.1
  dsimp only at he
  rw [he] at ha
  have := ha.index (mem_filter.mp hl).2.1
  omega

theorem tally_lift (hP : Regular P) (h : whole P s (stretch r b₀) p)
    (ht : Tied P s p X) (hl : R≤(lamps P X).card) :
    tally P s r b₀ 0 p ≤ tally P s r b₀ R p := by
  apply sum_le_sum
  intro i hi
  apply card_le_card
  intro j hj
  obtain ⟨hj,hh⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj,(identify hP h ht (mem_range.mp hi) (mem_range.mp hj) hh).2 hl⟩

end Local

end Wiring

end Directions
