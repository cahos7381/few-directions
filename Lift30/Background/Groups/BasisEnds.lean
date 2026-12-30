module

public import Lift30.Background.Results.JamisonPartition

/-!
# Two dense ends and interior points with bounded gaps
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Full

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M L₀ : ℕ}

/-- Interior points at step a. Truncating at the last available site allows short spans. -/
def peg (a l i : ℕ) := min (2*a-2+i*a) (l-1)

def strip (a b l : ℕ) :=
  (range a ∪ Ico l (l+a)) ∪ (range b).image (peg a l)

theorem strip_card (a b l : ℕ) : (strip a b l).card≤2*a+b := by
  have h := card_union_le (range a) (Ico l (l+a))
  rw [card_range,Nat.card_Ico] at h
  have hi : ((range b).image (peg a l)).card≤b := card_image_le.trans (card_range _).le
  exact (card_union_le _ _).trans (by omega)

theorem strip_sub (ha : 2≤a) (hl : a≤l) : strip a b l⊆range (l+a) := by
  intro i hi
  rcases mem_union.mp hi with h|h
  · rcases mem_union.mp h with h|h
    · exact range_mono (by omega : a≤l+a) h
    exact mem_range.mpr (mem_Ico.mp h).2
  obtain ⟨j,-,rfl⟩ := mem_image.mp h
  rw [peg,mem_range]
  omega

theorem low_sub : range a⊆strip a b l := (subset_union_left.trans subset_union_left)

theorem high_sub : Ico l (l+a)⊆strip a b l := (subset_union_right.trans subset_union_left)

theorem peg_near (ha : 2≤a) (hl : a<l) (hb : l+3≤2*a+b*a)
    (hi : 2*a-2≤ i) (hu : i≤l) :
    ∃ j∈strip a b l, a≤j ∧ j<l ∧ j≤ i ∧ i<j+a := by
  let k := (i-(2*a-2))/a
  have hk : k<b := (Nat.div_lt_iff_lt_mul (by omega : 0<a)).mpr (by omega)
  have hx : k*a≤ i-(2*a-2) := Nat.div_mul_le_self ..
  have hy : i-(2*a-2)<k*a+a := by
    rw [←Nat.succ_mul]
    have he := Nat.lt_mul_div_succ (i-(2*a-2)) (by omega : 0<a)
    rw [Nat.mul_comm k.succ]
    exact he
  refine ⟨peg a l k,mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hk)),?_⟩
  unfold peg
  omega

end Turn.Full

end Directions
