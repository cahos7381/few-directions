module

public import Lift30.Background.Groups.CyclicAuditNormalize

/-!
# A three-term run for the last seven-point realizations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Mask

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M s z offset fuel mask rem : ℕ}
theorem of_set (hp : 0<N) (hg : IsPrimitiveRoot g N) (hA : A⊆range N)
    (ha : range t⊆A) (hc : A.card=n) (hl : (labels N A).card=m) : Has g N n m t := by
  refine ⟨A.image (g^·),image_subset_iff.mpr (fun i _ => power_root hp hg.pow_eq_one i),
    image_mono (g^·) ha,?_,(label_count hp hg hA).trans hl⟩
  rw [card_image_of_injOn (fun _ hx _ hy =>
    hg.pow_inj (mem_range.mp (hA hx)) (mem_range.mp (hA hy))),hc]

theorem many_labels (hl : 31≤N) :
    (labels N {0,1,2,4,8,13,18}).card=21 := by
  let A : Finset ℕ := {0,1,2,4,8,13,18}
  have hr : sums A ⊆ Icc 1 31 := by decide +kernel
  have hi : Set.InjOn (fun i => i%N) (sums A) := by
    intro i hi j hj he
    obtain ⟨_,_⟩ := mem_Icc.mp (hr hi)
    obtain ⟨_,_⟩ := mem_Icc.mp (hr hj)
    exact Nat.ModEq.eq_of_abs_lt (m:=N) he (abs_lt.mpr (by constructor <;> omega))
  change ((sums A).image (·%N)).card=21
  rw [card_image_of_injOn hi]
  decide +kernel

theorem many (hg : IsPrimitiveRoot g N) (hl : 31≤N) :
    Has g N 7 21 3 := by
  have ha : ({0,1,2,4,8,13,18} : Finset ℕ)⊆range 31 := by decide
  exact of_set (by omega) hg (ha.trans (range_mono hl)) (by decide) (by decide) (many_labels hl)

theorem seven_20 (hg : IsPrimitiveRoot g 20) : Has g 20 7 19 3 :=
  of_set (A:={0,1,2,4,8,11,16}) (by decide) hg (by decide) (by decide) (by decide) (by decide +kernel)

theorem seven_24 (hg : IsPrimitiveRoot g 24) : Has g 24 7 20 3 :=
  of_set (A:={0,1,2,4,8,13,18}) (by decide) hg (by decide) (by decide) (by decide) (by decide +kernel)

theorem seven_28 (hg : IsPrimitiveRoot g 28) : Has g 28 7 21 3 :=
  of_set (A:={0,1,2,4,8,15,20}) (by decide) hg (by decide) (by decide) (by decide) (by decide +kernel)

theorem seven_29 (hg : IsPrimitiveRoot g 29) : Has g 29 7 21 3 :=
  of_set (A:={0,1,2,5,9,18,24}) (by decide) hg (by decide) (by decide) (by decide) (by decide +kernel)

theorem seven_30 (hg : IsPrimitiveRoot g 30) : Has g 30 7 21 3 :=
  of_set (A:={0,1,2,4,8,16,21}) (by decide) hg (by decide) (by decide) (by decide) (by decide +kernel)

end Turn.Mask

end Directions
