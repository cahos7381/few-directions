module

public import Addenda.Asymptotics.SlopeSum29Chief

/-!
# The boundary family on the standard parabola

Integer parameters give exactly 2n-3 slopes. Adding or subtracting these
slopes preserves linear size.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.SlopeSum

open scoped Classical Pointwise

def parPoint (i : ℕ) : ℂ := ⟨i,(i:ℝ)^2⟩

def parSet (n : ℕ) := (range n).image parPoint

def ladder (n : ℕ) := (range n).image (Nat.cast : ℕ → ℝ)

variable {P : Finset ℂ} {x y : ℂ} {n m : ℕ}

theorem par_regular (h : ∀ x ∈ P, Par x) : Wiring.Regular P := by
  refine ⟨?_,fun _ hx _ hy => (h _ hx).eq (h _ hy)⟩
  intro x hx y hy z hz hxy hxz hyz hh
  have he := congrArg chart ((collinear_iff_code hxy hxz).mp hh)
  rw [(h _ hy).slope (h _ hx) hxy.symm,(h _ hz).slope (h _ hx) hxz.symm] at he
  exact hyz ((h _ hy).eq (h _ hz) (add_right_cancel he))

theorem parSet_on (n : ℕ) : ∀ x ∈ parSet n, Par x := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  rfl

theorem parSet_card (n : ℕ) : (parSet n).card = n := by
  have hi : Function.Injective parPoint := fun _ _ he =>
    Nat.cast_injective (R:=ℝ) (congrArg Complex.re he)
  exact (card_image_of_injective _ hi).trans (card_range _)

theorem ladder_card (n : ℕ) : (ladder n).card = n :=
  (card_image_of_injective _ (Nat.cast_injective (R:=ℝ))).trans (card_range _)

theorem slopes_sub (n : ℕ) :
    slopeSet (parSet n) ⊆ (Icc 1 (2*n-3)).image (Nat.cast : ℕ → ℝ) := by
  intro v hv
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
  obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_codes.mp hd
  rw [(parSet_on _ x hx).slope (parSet_on _ y hy) hxy]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have hne : i ≠ j := fun he => hxy (congrArg parPoint he)
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  exact mem_image.mpr ⟨i+j,mem_Icc.mpr (by omega),Nat.cast_add ..⟩

theorem par_count (hn : 2 ≤ n) :
    (lines (parSet n)).card = 2*n-3 := by
  have hl := para_lower (parSet_on n)
  rw [parSet_card,← card_lines] at hl
  have hr := (card_le_card (slopes_sub n)).trans card_image_le
  rw [Turn.slope_count (par_regular (parSet_on n)),Nat.card_Icc] at hr
  omega

theorem par_sub (n : ℕ) : slopeSet (parSet n) ⊆ ladder (2*n) := by
  refine (slopes_sub n).trans (image_mono _ ?_)
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
  exact mem_range.mpr (by omega)

theorem ladder_add (n m : ℕ) : ladder n + ladder m ⊆ ladder (n+m) := by
  intro d hd
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨i+j,mem_range.mpr (Nat.add_lt_add (mem_range.mp hi) (mem_range.mp hj)),
    Nat.cast_add ..⟩

theorem ladder_sub (n m : ℕ) :
    ladder n - ladder m ⊆ (ladder (n+m)).image (fun x => x-m) := by
  intro d hd
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  exact mem_image.mpr ⟨↑(i+m-j),mem_image.mpr ⟨i+m-j,mem_range.mpr (by omega),rfl⟩,
    by rw [Nat.cast_sub (by omega),Nat.cast_add];ring⟩

end Directions.SlopeSum
