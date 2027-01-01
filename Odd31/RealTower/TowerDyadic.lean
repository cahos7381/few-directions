/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.RealTower.TowerLayers

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Overlapping dyadic grids absorb many integer translates at once. -/

namespace Boundary

namespace Tower

namespace Uniform

variable {n r j a b : ℕ} {x : ℝ}

def length (n r : ℕ) := r*n*2^n

def seed (n r : ℕ) : Finset ℝ := (range (length n r)).image Nat.cast

def grid (n r : ℕ) := layers 2 (seed n r) n

def tail (n r j : ℕ) : Finset ℝ :=
  (range (r*2^j)).image fun i => (↑(length n r + i):ℝ) / 2^j

def tails (n r : ℕ) := (range n).biUnion (tail n r)

theorem length_lower (n r : ℕ) : r*n^2 ≤ length n r := by
  rw [length,pow_two,←mul_assoc]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le

theorem seed_card (n r : ℕ) : (seed n r).card = length n r := by
  rw [seed,card_image_of_injective _ Nat.cast_injective,card_range]

theorem grid_lower (hn : 0 < n) (r : ℕ) : length n r ≤ (grid n r).card := by
  rw [←seed_card]
  exact card_le_card (seed_subset _ _ hn)

theorem grid_upper (n r : ℕ) : (grid n r).card ≤ r*n^2*2^n := by
  have hb := layers_card 2 (seed n r) n
  rw [seed_card] at hb
  apply hb.trans
  rw [length]
  exact le_of_eq (by ring)

theorem small_mem (hn : 2 ≤ n) (ha : a < 2*r) : (a:ℝ) ∈ grid n r := by
  have hl : 2*r ≤ length n r := by
    calc
      _ = r*2 := by ring
      _ ≤ r*n^2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ _ := length_lower n r
  exact seed_subset _ _ (show 0<n by omega)
    (mem_image_of_mem _ (mem_range.mpr (ha.trans_le hl)))

theorem layer_mem (hj : j < n) (hb : b < length n r) :
    (b:ℝ) / 2^j ∈ grid n r :=
  mem_layers.mpr ⟨j,hj,_,mem_image_of_mem _ (mem_range.mpr hb),rfl⟩

theorem tails_card (n r : ℕ) : (tails n r).card ≤ r*2^n := by
  have hs : ∑ j∈range n, r*2^j ≤ r*2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,pow_succ,←mul_assoc]
      omega
  calc
    _ ≤ ∑ j∈range n, (tail n r j).card := card_biUnion_le
    _ ≤ ∑ j∈range n, r*2^j := by
      apply sum_le_sum
      intro j _
      exact card_image_le.trans (le_of_eq (card_range _))
    _ ≤ _ := hs

/-- Each scale has a single shared tail for all the translates. -/
theorem translated (hx : x ∈ grid n r) (ha : a < r) :
    x + a ∈ grid n r ∪ tails n r := by
  obtain ⟨j,hj,y,hy,rfl⟩ := mem_layers.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  have hbl := mem_range.mp hb
  let c := b+a*2^j
  have he : (b:ℝ)/2^j+a = (c:ℝ)/2^j := by
    unfold c
    push_cast
    rw [add_div,mul_div_cancel_right₀ _ (by positivity)]
  rw [he,mem_union]
  by_cases hc : c < length n r
  · exact Or.inl (layer_mem hj hc)
  have hu : c < length n r + r*2^j :=
    Nat.add_lt_add_of_lt_of_le hbl (Nat.mul_le_mul_right _ ha.le)
  right
  refine mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_image.mpr
    ⟨c-length n r,mem_range.mpr (by omega),?_⟩⟩
  rw [Nat.add_sub_of_le (le_of_not_gt hc)]

theorem tails_small (hn : 0 < n) (r : ℕ) :
    (tails n r).card ≤ (grid n r).card / n := by
  rw [Nat.le_div_iff_mul_le hn]
  calc
    _ ≤ r * 2^n * n := Nat.mul_le_mul_right _ (tails_card n r)
    _ = length n r := by rw [length];ring
    _ ≤ _ := grid_lower hn r

theorem double_small (hn : 0 < n) (r : ℕ) :
    ((grid n r).image (2 * ·) \ grid n r).card ≤ (grid n r).card / n := by
  rw [Nat.le_div_iff_mul_le hn,mul_comm]
  exact dilate_card (by norm_num) _ n

end Uniform

end Tower

end Boundary

end Directions.Critical
