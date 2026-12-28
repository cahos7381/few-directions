module

public import Directions.NearMinimum.ExtraRowsPrice

/-!
# Dense complete rows and the column budget
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

def rowLimit (d D Q l : ℕ) :=
  let g := 2*target Q D
  max (max 5 (max (Progressions.limit (2^30*D^5)) (extremes Q D)))
    (max (2*(g*(6*D))) (max (minimum Q D (precision d g l)) (allowance d D g l)))

namespace Stage
variable (a₀ : Stage P X I T D Q)
include a₀

theorem price (hn : rowLimit d D Q (l+1) < P.card) (hd : 0<D)
    (hx : X.card < P.card) (hr : k*P.card ≤ d*I.card)
    (hl : l*P.card ≤ I.card) (hi : 0<I.card) :
    d*(l+1)+k*(outside P X).card ≤ d*D := by
  let g := 2*target Q D
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hn
  obtain ⟨hn,hc⟩ := max_lt_iff.mp ha
  obtain ⟨he,ht⟩ := max_lt_iff.mp hc
  obtain ⟨hg,hf⟩ := max_lt_iff.mp hb
  obtain ⟨hm,hs⟩ := max_lt_iff.mp hf
  have hq : (P \ X).card ≤ g := a₀.coarse hd ht.le
  have h₁ := Nat.mul_le_mul_right (6*D) hq
  have h₂ := (Nat.mul_le_mul_left 2 h₁).trans hg.le
  obtain ⟨M,hm',ht',hv⟩ := a₀.choose_rows hn he hx h₂ hl hi
  have hu := a₀.combined hn hd (Nat.succ_pos _) hm.le hm' hv (le_refl _)
  rw [ht'] at hu
  have hw := (card_image_le (s:=(P \ X).erase 0) (f:=symmetry)).trans
    ((card_le_card (erase_subset ..)).trans hq)
  apply price_nat (x:=X.card) (j:=(contained I T X).card) hw hr _ _ hs
  · exact hu.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 a₀.colors_le) _) _) _)
  · have := card_sdiff_add_card_eq_card a₀.sub
    omega
  exact (a₀.cfg.loss hn a₀.colors_le X).trans (Nat.add_le_add_left h₁ _)

end Stage

end CompleteViews

end Directions
