/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.CountCodes
public import Fourteen.CountFour
public import Fourteen.CountValues

/-!
# Cardinalities of the two canonical lists
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


namespace Count

theorem book_size (gal : Bool) (d : ℕ) :
    (book gal d).card = ∑ i ∈ rows gal, tally gal i d := by
  rw [book,card_sigma]
  exact sum_congr rfl (fun i _ => verified gal i d)

theorem plain_size {d n : ℕ} (h : ∀ i, tally false i d = n) :
    (book false d).card = 5*n := by
  simp [book_size,rows,h]

theorem semi_size {d n m : ℕ} (h : tally true 0 d = n) (h' : tally true 1 d = m) :
    (book true d).card = n+m := by
  simp [book_size,rows,h,h']

theorem sizes :
    (book false 0).card=5 ∧ (book true 0).card=2 ∧
    (book false 1).card=20 ∧ (book true 1).card=7 ∧
    (book false 2).card=140 ∧ (book true 2).card=37 ∧
    (book false 3).card=470 ∧ (book true 3).card=111 ∧
    (book false 4).card=1330 ∧ (book true 4).card=292 :=
  ⟨plain_size (small_zero false),semi_size (small_zero true 0) (small_zero true 1),
    plain_size usual_one,semi_size primary_one second_one,
    plain_size usual_two,semi_size primary_two second_two,
    plain_size usual_three,semi_size primary_three second_three,
    plain_size usual_four,semi_size primary_four second_four⟩

end Count

end Fourteen
