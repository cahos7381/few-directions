module

public import Addenda.Angles.Ten28Main

/-!
# Five ordinates in an odd-order product and four under odd reflection
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Ten28
variable {Y : Finset ℂ} {h : ℕ} {a b c : ℂ}

theorem jamison_odd_reflection_four (s : Sample Y h a b c) {m : ℕ} (hm : Odd m)
    (hr : (c/a)^m = 1) : Y.card ≤ 4 :=
  s.symmetric hm hr

theorem jamison_odd_five_products (s : Sample Y h a b c) : Y.card ≤ 5 :=
  s.five

end Directions
