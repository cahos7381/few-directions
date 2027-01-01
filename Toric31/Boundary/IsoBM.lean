/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Boundary.IsoLayer

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Lattice
open Real
open scoped Pointwise Topology
variable {d m n k : ℕ} {a b c x y z t : ℝ}

/-- Integer lattice in dimension `d`. -/
abbrev Grid (d : ℕ) := Fin d → ℤ

/-- The binary correction cube in the discretized Brunn–Minkowski inequality. -/
def cube (d : ℕ) : Finset (Grid d) := Fintype.piFinset fun _ => {0,1}

@[simp] theorem mem_cube {u : Grid d} :
    u ∈ cube d ↔ ∀ i, u i = 0 ∨ u i = 1 := by simp [cube]

@[simp] theorem zero_mem_cube (d : ℕ) : (0 : Grid d) ∈ cube d := by simp

def levels (X : Finset (Grid (d+1))) : Finset ℤ := X.image (fun u => u 0)

def fibre (X : Finset (Grid (d+1))) (i : ℤ) : Finset (Grid d) :=
  (X.filter fun u => u 0 = i).image (fun u => u ∘ Fin.succ)

variable {X Y Z : Finset (Grid (d+1))} {i j : ℤ}

theorem levels_nonempty (h : X.Nonempty) : (levels X).Nonempty := h.image _

theorem fibre_nonempty (hi : i ∈ levels X) : (fibre X i).Nonempty := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  exact (show (X.filter fun u => u 0 = x 0).Nonempty from
    ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩).image _

theorem fibre_card (X : Finset (Grid (d+1))) (i : ℤ) :
    (fibre X i).card = (X.filter fun u => u 0 = i).card := by
  unfold fibre
  apply card_image_of_injOn
  intro u hu v hv he
  funext a
  cases a using Fin.cases with
  | zero => exact (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  | succ j => exact congrFun he j

theorem sum_fibre (X : Finset (Grid (d+1))) :
    (∑ i ∈ levels X, ((fibre X i).card:ℝ)) = X.card := by
  rw [← Nat.cast_sum]
  simp only [levels, fibre_card]
  exact congrArg Nat.cast (card_eq_sum_card_image (fun x => x 0) X).symm

private def prepend (i : ℤ) (u : Grid d) : Grid (d+1) := Fin.cons i u

private theorem prepend_cube (hi : i = 0 ∨ i = 1) {u : Grid d} (hu : u ∈ cube d) :
    prepend i u ∈ cube (d+1) := by
  apply mem_cube.mpr
  intro a
  cases a using Fin.cases with
  | zero => exact hi
  | succ j => exact mem_cube.mp hu j

theorem add_levels (hi : i ∈ levels X) (hj : j ∈ levels Y)
    (h : X + Y + cube (d+1) ⊆ Z) {s : ℤ} (hs : s = 0 ∨ s = 1) :
    i+j+s ∈ levels Z := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
  exact mem_image.mpr ⟨x+y+prepend s 0, h (Finset.add_mem_add (Finset.add_mem_add hx hy)
    (prepend_cube hs (zero_mem_cube d))), rfl⟩

theorem add_fibre (h : X + Y + cube (d+1) ⊆ Z) {s : ℤ} (hs : s = 0 ∨ s = 1) :
    fibre X i + fibre Y j + cube d ⊆ fibre Z (i+j+s) := by
  intro w hw
  obtain ⟨z, hz, u, hu, rfl⟩ := mem_add.mp hw
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  obtain ⟨ha₁, rfl⟩ := mem_filter.mp ha
  obtain ⟨hb₁, rfl⟩ := mem_filter.mp hb
  exact mem_image.mpr ⟨a+b+prepend s u, mem_filter.mpr
    ⟨h (Finset.add_mem_add (Finset.add_mem_add ha₁ hb₁) (prepend_cube hs hu)), rfl⟩, rfl⟩

theorem levels_one (X : Finset (Grid 1)) : (levels (d := 0) X).card = X.card := by
  apply card_image_of_injective
  intro u v h
  funext i
  rw [show i = 0 by omega]
  exact h

/-- The finite lattice Brunn–Minkowski inequality with a binary correction
cube. This version allows a superset on the output side. -/
theorem brunn_minkowski_le {X Y Z : Finset (Grid d)} (hd : 0 < d)
    (hx : X.Nonempty) (hy : Y.Nonempty) (h : X + Y + cube d ⊆ Z) :
    root d X.card + root d Y.card ≤ root d Z.card := by
  induction d, hd using Nat.le_induction with
  | base =>
    have hc := adjacent (K := levels (d := 0) Z) (levels_nonempty hx) (levels_nonempty hy)
      (fun i hi j hj => ⟨by simpa only [add_zero] using add_levels hi hj h (s := 0) (Or.inl rfl),
        add_levels hi hj h (s := 1) (Or.inr rfl)⟩)
    rw [levels_one, levels_one, levels_one] at hc
    rw [root_one, root_one, root_one]
    exact_mod_cast hc
  | succ d hd ih =>
    rw [← sum_fibre X, ← sum_fibre Y, ← sum_fibre Z]
    apply aggregate hd (levels_nonempty hx) (levels_nonempty hy)
    · exact fun i hi => by exact_mod_cast card_pos.mpr (fibre_nonempty hi)
    · exact fun j hj => by exact_mod_cast card_pos.mpr (fibre_nonempty hj)
    · exact fun k _ => by positivity
    · intro i hi j hj
      have hh (s : ℤ) (hs : s = 0 ∨ s = 1) :=
        And.intro (add_levels hi hj h hs)
          (ih (fibre_nonempty hi) (fibre_nonempty hj) (add_fibre h hs))
      exact ⟨by simpa only [add_zero] using hh 0 (Or.inl rfl), hh 1 (Or.inr rfl)⟩

theorem brunn_minkowski {X Y : Finset (Grid d)} (hd : 0 < d)
    (hx : X.Nonempty) (hy : Y.Nonempty) :
    root d X.card + root d Y.card ≤ root d (X + Y + cube d).card :=
  brunn_minkowski_le hd hx hy (Subset.refl _)

end Lattice

end ComplexGap


end Directions.Critical
