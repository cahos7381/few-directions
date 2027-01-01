/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalCrossModels

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Direction cover for arbitrary initial integral and half-integral chains. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

theorem halves_sub (hx : x ∈ halves m n) (hi : (i:ℝ) < x) : x-i ∈ halves m n := by
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have hi' : i < j+1 := by exact_mod_cast hi
    have hn := mem_range.mp hj
    apply mem_union_left
    refine mem_image.mpr ⟨j-i,mem_range.mpr (by omega),?_⟩
    rw [Nat.cast_sub (by omega : i ≤ j)]
    ring
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have hi' : i < j+1 := by exact_mod_cast (show (i:ℝ) < j+1 by linarith)
  have hn := mem_range.mp hj
  apply mem_union_right
  refine mem_image.mpr ⟨j-i,mem_range.mpr (by omega),?_⟩
  rw [Nat.cast_sub (by omega : i ≤ j)]
  ring

theorem halves_int (hx : x ∈ halves m n) : ∃ j : ℤ, 2*x = j := by
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    refine ⟨2*i+2,?_⟩
    push_cast
    ring
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  refine ⟨2*i+1,?_⟩
  push_cast
  ring

theorem Middle.integral (hx : Middle (halves m n) x) : ∃ j : ℤ, 2*x = j := by
  rcases hx with rfl|hh|hh
  · exact ⟨0,by simp⟩
  · exact halves_int hh
  obtain ⟨j,hj⟩ := halves_int hh
  exact ⟨-j,by rw [Int.cast_neg];linarith⟩

def rowSlopes (r m n : ℕ) : Finset ℝ :=
  (range (2*r-1)).image (fun i : ℕ => (i:ℝ)/2) ∪
    ((halves m n).image Neg.neg ∪ (halves m n).image (fun x => (r:ℝ)-1+x))

theorem rowSlopes_card (r m n : ℕ) :
    (rowSlopes r m n).card ≤ (2*r-1) + 2*(m+n) := by
  rw [two_mul (m+n)]
  apply (card_union_le ..).trans
  apply Nat.add_le_add (card_image_le.trans (card_range _).le)
  exact (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans (halves_card ..).le)
    (card_image_le.trans (halves_card ..).le))

theorem rowSlopes_mid (m n : ℕ) (hl : 0 ≤ x) (hu : x ≤ (r:ℝ)-1)
    (he : ∃ j : ℤ, 2*x = j) : x ∈ rowSlopes r m n := by
  obtain ⟨j,hj⟩ := he
  have hj' : (0:ℤ) ≤ j := by exact_mod_cast (show 0 ≤ (j:ℝ) by linarith)
  have ht : j ≤ (r:ℤ)*2-2 := by exact_mod_cast (show (j:ℝ) ≤ (r:ℝ)*2-2 by linarith)
  apply mem_union_left
  refine mem_image.mpr ⟨j.toNat,mem_range.mpr (by omega),?_⟩
  rw [←Int.cast_natCast,Int.toNat_of_nonneg hj']
  linarith

theorem middle_positive (hx : Middle (halves m n) x) (hp : 0 < x) : x ∈ halves m n := by
  rcases hx with he|he|he
  · exact (hp.ne' he).elim
  · exact he
  have := Pos.halves m n _ he
  linarith

theorem rowSlopes_axis (hi : i < r) (hx : Middle (halves m n) x) :
    (i:ℝ) - x ∈ rowSlopes r m n := by
  have hi' : (i:ℝ) ≤ (r:ℝ) - 1 := by
    have hs : (i:ℝ)+1 ≤ (r:ℝ) := by exact_mod_cast hi
    linarith
  have hp : (0:ℝ) ≤ i := Nat.cast_nonneg _
  rcases lt_or_ge ((i:ℝ)-x) 0 with hl|hl
  · have ht : (i:ℝ) < x := by linarith
    have hh := halves_sub (middle_positive hx (by linarith)) ht
    exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨_,hh,neg_sub ..⟩))
  rcases le_or_gt ((i:ℝ)-x) ((r:ℝ)-1) with hu|hu
  · obtain ⟨j,hj⟩ := hx.integral
    apply rowSlopes_mid m n hl hu
    exact ⟨2*i-j,by push_cast;linarith⟩
  have hsub : ((r-1-i:ℕ):ℝ) = (r:ℝ)-1-i := by
    rw [Nat.cast_sub (by omega : i ≤ r-1),Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  have ht : ((r-1-i:ℕ):ℝ) < -x := by linarith
  have hh := halves_sub (middle_positive hx.neg (by linarith)) ht
  exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,hh,by linarith⟩))

end Directions.Critical
