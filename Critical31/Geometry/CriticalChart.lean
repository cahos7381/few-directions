/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalGap

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A normalized chart around a ray of maximum occupancy. -/

variable {A B E F G U V W D : Finset ℝ} {a b c x y z u v w : ℝ}
  {i j k n m r : ℕ} {f g : ℝ → ℝ}

structure Chart where
  r : ℕ
  a : Finset ℝ
  a' : Finset ℝ
  D : Finset ℝ
  b : ℕ → ℝ
  U : ℕ → Finset ℝ
  V : ℕ → Finset ℝ
  large : 10000 ≤ a.card
  positive : ∀ x ∈ a, 0 < x
  positive' : ∀ x ∈ a', 0 < x
  count : a'.card = a.card
  some : 0 < r
  base : b 0 = 0
  strict : ∀ i j, i < j → j < r → b i < b j
  up : ∀ i < r, (U i).Nonempty
  unit : 1 ∈ U 0
  hU : ∀ i < r, ∀ x ∈ U i, 0 < x
  hV : ∀ i < r, ∀ x ∈ V i, 0 < x
  balance : ∀ i < r, (V i).card = (U i).card
  bound : ∀ i < r, (U i).card ≤ a.card
  cost : D.card + 1 ≤ 2*a.card + 2*∑ i ∈ range r, (U i).card
  along : ∀ i < r, b i ∈ D
  plus : ∀ i < r, ∀ x ∈ a, ∀ u ∈ U i, b i - x/u ∈ D
  minus : ∀ i < r, ∀ x ∈ a', ∀ v ∈ V i, b i - x/v ∈ D
  high : ∀ i < r, ∀ x ∈ a, ∀ v ∈ V i, b i + x/v ∈ D
  low : ∀ i < r, ∀ x ∈ a', ∀ u ∈ U i, b i + x/u ∈ D
  cross : ∀ i < r, ∀ j < r, ∀ u ∈ U i, ∀ v ∈ V j, mix (b i) u (b j) v ∈ D

namespace Chart

variable (C : Chart)

def d (i : ℕ) := (C.U i).card

def tally (i : ℕ) := ∑ j ∈ range i, C.d j

def last := C.r - 1

theorem tally_succ (i : ℕ) : C.tally (i+1) = C.tally i + C.d i :=
  sum_range_succ _ _

theorem tally_cost : C.D.card + 1 ≤ 2*C.a.card + 2*C.tally C.r := C.cost

theorem last_succ : C.last + 1 = C.r := Nat.sub_add_cancel C.some

theorem final : C.last < C.r := by have := C.last_succ;omega

theorem live : C.a.Nonempty := card_pos.mp (by have := C.large;omega)

theorem live' : C.a'.Nonempty := card_pos.mp (by rw [C.count]; have := C.large;omega)

theorem down (hi : i < C.r) : (C.V i).Nonempty :=
  card_pos.mp (by rw [C.balance _ hi]; exact card_pos.mpr (C.up _ hi))

theorem fresh (hi : i < C.r) : 0 < C.d i := card_pos.mpr (C.up _ hi)

theorem bpos (hi : 0 < i) (hj : i < C.r) : 0 < C.b i := by
  simpa [C.base] using C.strict _ _ hi hj

theorem bnn (hi : i < C.r) : 0 ≤ C.b i := by
  by_cases hh : i = 0
  · simp [hh,C.base]
  exact (C.bpos (by omega) hi).le

theorem contains_zero : 0 ∈ C.D := C.base ▸ C.along 0 C.some

theorem left : Ratios C.a (C.U 0) (leftWing C.D) := by
  refine ⟨C.live,C.up _ C.some,C.positive,C.hU _ C.some,fun x hx u hu => ?_⟩
  have hh := C.plus _ C.some _ hx _ hu
  rw [C.base,zero_sub] at hh
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hh,neg_neg_of_pos
    (div_pos (C.positive _ hx) (C.hU _ C.some _ hu))⟩,neg_neg _⟩

theorem left' : Ratios C.a' (C.V 0) (leftWing C.D) := by
  refine ⟨C.live',C.down C.some,C.positive',C.hV _ C.some,fun x hx u hu => ?_⟩
  have hh := C.minus _ C.some _ hx _ hu
  rw [C.base,zero_sub] at hh
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hh,neg_neg_of_pos
    (div_pos (C.positive' _ hx) (C.hV _ C.some _ hu))⟩,neg_neg _⟩

theorem right (hi : i < C.r) : Ratios C.a (C.V i) (rightWing C.D (C.b i)) := by
  refine ⟨C.live,C.down hi,C.positive,C.hV _ hi,fun x hx u hu => ?_⟩
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨C.high _ hi _ hx _ hu,lt_add_of_pos_right _
    (div_pos (C.positive _ hx) (C.hV _ hi _ hu))⟩,add_sub_cancel_left ..⟩

theorem between (hij : i < j) (hj : j < C.r) :
    Ratios (C.U j) (C.V i) (segment C.D (C.b i) (C.b j)) := by
  have hi := hij.trans hj
  refine ⟨C.up _ hj,C.down hi,C.hU _ hj,C.hV _ hi,fun u hu v hv => ?_⟩
  exact mix_ratio (C.strict _ _ hij hj) (by rw [mix_swap]; exact C.cross _ hj _ hi _ hu _ hv)
    (C.hV _ hi _ hv) (C.hU _ hj _ hu)

theorem between' (hij : i < j) (hj : j < C.r) :
    Ratios (C.V j) (C.U i) (segment C.D (C.b i) (C.b j)) := by
  have hi := hij.trans hj
  refine ⟨C.down hj,C.up _ hi,C.hV _ hj,C.hU _ hi,fun v hv u hu => ?_⟩
  exact mix_ratio (C.strict _ _ hij hj) (C.cross _ hi _ hj _ hu _ hv)
    (C.hU _ hi _ hu) (C.hV _ hj _ hv)

end Chart

end Directions.Critical
