module

public import Directions.Conic.WireFraction

/-!
# Applying the local theorem to a bound on the total number of slopes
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

theorem default_quiet (hP : Regular P) (hm : (slopeSet P).card≤P.card+k) (N : ℕ) :
    Quiet P (range (P.card-N)) N (P.card*(k+1)) := by
  intro i hi
  rw [←holes_count hP hm]
  by_cases he : N≤P.card
  · exact slide (fun s => (holes P s).card) (by omega : P.card-N+i≤P.card+k)
  simp [Nat.sub_eq_zero_of_le (le_of_not_ge he)]

theorem major (hP : Regular P) (hm : (slopeSet P).card≤P.card+k)
    (hn : 2*10^14*(k+1)≤P.card) :
    ∃ X, Full P X ∧ 2*P.card<3*X.card := by
  have hi : 99*P.card≤100*1*(range (P.card-horizon 1)).card := by
    rw [card_range,horizon,margin]
    omega
  have hh : 2*10^14*1^2*(P.card*(k+1))≤P.card^2 := by
    linarith only [Nat.mul_le_mul_left P.card hn]
  simpa using extract hP (by decide) (by omega) (default_quiet hP hm _) hi hh

theorem polygon (hg : General P) (hm : (lines P).card≤P.card+k)
    (hn : 2*10^14*(k+1)≤P.card) :
    ∃ F : PlaneMap, P.image F ⊆ Directions.roots (lines P).card := by
  obtain ⟨F,hF⟩ := shear_separates P
  have hp := card_image_of_injective P F.injective
  have hq := card_lines_affine F P
  have he : (slopeSet (P.image F)).card≤(P.image F).card+k :=
    le_trans card_image_le (by rwa [←card_lines,hq,hp])
  have hu : Regular (P.image F) := ⟨hg.image_affine F,hF⟩
  obtain ⟨X,hx,ha⟩ := major hu he (by rwa [hp])
  obtain ⟨G,hi⟩ := polygon_of_major hu.gen (by omega) (by omega) hx.sub hx.conic ha.le
  rw [hq,image_image] at hi
  exact ⟨F.trans G,hi⟩

end Local

end Wiring

end Directions
