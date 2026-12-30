module

public import Lift30.Background.Groups.SpanSlant

/-!
# Fill unused sites and adjust the last gap to choose the parity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Join

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Full
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {s z M L₀ : ℕ}

theorem EndBlock.pad (h : EndBlock A a d) (hc : A.card≤n) (hn : n≤d+1) :
    ∃ C, EndBlock C a d ∧ C.card=n := by
  obtain ⟨C,h₁,h₂,h₃⟩ := exists_subsuperset_card_eq h.bound hc (by rwa [card_range])
  have := h.width
  have := h.lower
  refine ⟨C,⟨h.width,h.lower,h.start.trans h₁,h.finish.trans h₁,h₂,?_⟩,h₃⟩
  apply Subset.antisymm
  · have hh := sums_mono h₂
    rwa [interval (by omega : 2≤d+1),show 2*(d+1)-3=2*d-1 by omega] at hh
  rw [←h.cover]
  exact sums_mono h₁

theorem EndBlock.full (h : EndBlock A a d) (hc : A.card≤n) (hn : n≤d+1) :
    ∃ C, FullModel C n (2*d-1) a := by
  have := h.width
  have := h.lower
  obtain ⟨C,hC,he⟩ := h.pad hc hn
  exact ⟨C,hC.start,hC.bound.trans (range_mono (by omega)),he,hC.cover⟩

theorem EndBlock.even (h : EndBlock A a d) (hc : A.card≤n) (hn : n≤d+1) :
    ∃ C, FullModel C (n+1) (2*d+2) a := by
  have := h.width
  have := h.lower
  obtain ⟨C,hC,he⟩ := h.pad hc hn
  have hx : d+2∉C := fun hv => by have := mem_range.mp (hC.bound hv);omega
  refine ⟨insert (d+2) C,hC.start.trans (subset_insert ..),?_,?_,?_⟩
  · exact insert_subset (mem_range.mpr (by omega)) (hC.bound.trans (range_mono (by omega)))
  · rw [card_insert_of_notMem hx,he]
  have hw := Full.extend h.width (by omega) hC.bound hC.finish
    (by rw [hC.cover,show 2*(d+1)-3=2*d-1 by omega])
  rwa [show 2*(d+1)=2*d+2 by omega] at hw

theorem bridge_frame (ha : 3≤a) (b : ℕ) (hw : 2*lengthD a b+E a+2≤w)
    (hu : w<3*lengthD a b+l*(lengthD a b+E a+1)) :
    ∃ C, EndBlock C a w ∧ C.card≤(l+4)*a+2*b := by
  let d := lengthD a b
  have hh := combine (frame_end ha b) (mixed ha b) (z:=w-d) (l:=l)
    (by unfold d;omega) (by unfold d;omega)
  rw [show w-d+lengthD a b=w by unfold d;omega] at hh
  refine ⟨_,hh,(joined_card ..).trans ?_⟩
  have hb := strip_card a b (leftPos a b)
  have ht := Nat.mul_le_mul_left l (slant_size a)
  rw [add_mul]
  unfold frame
  omega

end Turn.Join

end Directions
