module

public import Addenda.Angles.AngleGridOrder

/-!
# Circular pair order determines the carries of all pair sums
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleGrid

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}
variable {ι : Type} {R : ι → Fin n → ℝ} {b : ι → ℝ} {B : Finset ι}
    {x y d : Fin n → ℝ}

variable {f g : ι → ℝ} {a : ι}

theorem normalized.single (hf : normalized a f) (i : ι) : sums f i a = f i := by
  rw [sums,hf.1,add_zero,Int.fract_eq_self.mpr (hf.2 i)]

theorem normalized.detect (hf : normalized a f) (i j : ι) :
    f i+f j<1 ↔ sums f i a ≤ sums f i j := by
  rw [hf.single i,sums,Int.fract,hf.carry i j]
  obtain ⟨hj,hj'⟩ := hf.2 j
  split <;> push_cast <;> constructor <;> intro <;> linarith

theorem ordered.carry (h : ordered f g) (hf : normalized a f) (hg : normalized a g)
    (i j : ι) : ⌊f i+f j⌋=⌊g i+g j⌋ := by
  have hc := (hf.detect i j).trans ((h i a i j).trans (hg.detect i j).symm)
  simp only [hf.carry i j,hg.carry i j,hc]

theorem split_compare (x y : ℝ) (t : ℤ) :
    x≤y+t ↔ ⌊x⌋<⌊y⌋+t ∨ (⌊x⌋=⌊y⌋+t ∧ Int.fract x≤Int.fract y) := by
  have h1 := Int.fract_nonneg x
  have h2 := Int.fract_lt_one x
  have h3 := Int.fract_nonneg y
  have h4 := Int.fract_lt_one y
  have h5 := Int.floor_add_fract x
  have h6 := Int.floor_add_fract y
  rcases lt_trichotomy ⌊x⌋ (⌊y⌋+t) with ha|ha|ha
  · have : (⌊x⌋:ℝ)+1≤⌊y⌋+t := by exact_mod_cast Int.add_one_le_iff.mpr ha
    exact iff_of_true (by linarith) (Or.inl ha)
  · have : (⌊x⌋:ℝ)=⌊y⌋+t := by exact_mod_cast ha
    rw [ha];simp only [lt_self_iff_false,true_and,false_or]
    constructor <;> intro <;> linarith
  have : (⌊y⌋:ℝ)+t+1≤⌊x⌋ := by exact_mod_cast Int.add_one_le_iff.mpr ha
  exact iff_of_false (by linarith) (by omega)

theorem ordered.all (h : ordered f g) (hf : normalized a f) (hg : normalized a g)
    (i j k l : ι) (t : ℤ) : f i+f j≤f k+f l+t ↔ g i+g j≤g k+g l+t := by
  rw [split_compare,split_compare,h.carry hf hg i j,h.carry hf hg k l]
  exact or_congr Iff.rfl (and_congr Iff.rfl (h i j k l))

theorem ordered.iff_compare (hf : normalized a f) (hg : normalized a g) :
    ordered f g ↔ comparisons f g :=
  ⟨fun h i j k l t _ => h.all hf hg i j k l t,fun h => h.ordered hf hg⟩

end AngleGrid

end Directions
