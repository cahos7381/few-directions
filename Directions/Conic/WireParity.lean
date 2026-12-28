module

public import Directions.Conic.WireOutline

/-!
# The construction for both parities of the total number of points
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

open LinearBound
variable {h : ℕ} {F : PlaneMap}

theorem build (hn : 4*k+6≤n) :
    ∃ P A, Case P A n k (n-2*k+n%2) := by
  let h := n-2*k+n%2
  have he : Even h := by rw [Nat.even_iff]; unfold h;omega
  have hh : 6≤h := by unfold h;omega
  have ht : h+2*k=n+n%2 := by unfold h;omega
  obtain ⟨A,F,hA⟩ := seed hh he
  obtain ⟨P,hP⟩ := hA.grow k
  have h₀ := hA.size
  have h₁ := hP.size
  have hu (x) (hx : x∈A) := hA.unit (by omega) hx
  by_cases hb : n%2=0
  · obtain ⟨hq,hr⟩ := only_circle hP.sub hu hP.beyond hA.imag (by omega)
    exact ⟨P,A,hP.sub,hP.reg,by omega,by omega,hA.dirs,hP.before,hP.dirs,hq,hr⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by omega)
  have hs := erase_subset_erase x hP.sub
  have ha := card_erase_add_one hx
  have hp := card_erase_add_one (hP.sub hx)
  have hj : Regular (P.erase x) :=
    ⟨hP.reg.gen.mono (erase_subset ..),hP.reg.sep.mono (coe_subset.mpr (erase_subset ..))⟩
  have ho (y) (hy : y∈P.erase x) (hne : y∉A.erase x) : 1 < |y.im| :=
    hP.beyond _ (mem_erase.mp hy).2 (fun h => hne (mem_erase.mpr ⟨(mem_erase.mp hy).1,h⟩))
  obtain ⟨hq,hr⟩ := only_circle hs (fun _ hy => hu _ (mem_erase.mp hy).2) ho hA.imag (by omega)
  have hd := hA.dense (by omega) (erase_subset x A) (by omega)
  have hf := hP.erase hA hh hx
  refine ⟨_,_,hs,hj,by omega,by omega,?_,?_,?_,hq,hr⟩
  · rw [card_lines,hd,←card_lines,hA.dirs]
  · have h := hP.before
    unfold Prefix slopeSet at h ⊢
    rwa [hd,hf]
  rw [card_lines,hf,←card_lines,hP.dirs]

end Local

end Wiring

end Directions
