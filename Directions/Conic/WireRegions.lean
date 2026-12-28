module

public import Directions.Conic.WireEnlarge

/-!
# A local condition implying an absolute bound on deletions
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

def Blocks (P : Finset ℂ) (I : Finset ℕ) (W : ℕ) :=
  ∀ i < 30000000000*W+240500, 2*10^14*W*(∑ s∈I,(holes P (s+i)).card)≤I.card*P.card

theorem Blocks.quiet (h : Blocks P I W) (hw : 0<W) :
    Quiet P I (horizon W) (I.card*P.card/(2*10^14*W)) := by
  intro i hi
  apply (Nat.le_div_iff_mul_le (by positivity : 0<2*10^14*W)).mpr
  rw [mul_comm]
  exact h i (by unfold horizon margin at hi;omega)

theorem block_extract (hP : Regular P) (hw : 0<W) (hn : 0<P.card)
    (hi : 99*P.card≤100*W*I.card) (hq : Blocks P I W) :
    ∃ X, Full P X ∧ 2*P.card<3*W*X.card := by
  let M := I.card*P.card/(2*10^14*W)
  have hh : 2*10^14*W*M ≤ I.card*P.card := Nat.mul_div_le ..
  have he := (hq.quiet hw).pairs hP (R:=15000000000*W) (by omega) (by omega)
  change _ ≤ _+_*M at he
  have ha := Nat.mul_le_mul_right M (show 1≤W by omega)
  have hu : 84*(I.card*P.card)≤100*litSquare P (15000000000*W) := by
    linarith only [he,hh,ha,Nat.zero_le (I.card*P.card)]
  have hl : 83*P.card^2≤100*W*litSquare P (15000000000*W) := by
    linarith only [Nat.mul_le_mul_right P.card hi,Nat.mul_le_mul_left W hu,Nat.zero_le (P.card^2)]
  by_contra! hb
  have hs := scaled_upper hP hb (by omega : 0<15000000000*W)
  linarith only [hs,Nat.mul_le_mul_left W hl,Nat.mul_pos hw (pow_pos hn 2)]

theorem block_sharp (hP : Regular P) (hw : 0<W) (hd : 2≤D)
    (hn : 10^10*W^8*D^7≤P.card) (hm : (lines P).card≤D*P.card)
    (hi : 99*P.card≤100*W*I.card) (hq : Blocks P I W) :
    ∃ X, Full P X ∧ P.card≤X.card+2*(D-1) := by
  have hp : 0<P.card := lt_of_lt_of_le (by positivity) hn
  obtain ⟨X,hx,he⟩ := block_extract hP hw hp hi hq
  exact ⟨X,hx,promote_trace hP.gen hx hd hw he.le hn hm⟩

end Local

end Wiring

end Directions
