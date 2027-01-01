/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Simplex.SimplexLayer
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Analysis.Convex.Mul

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

def root (d : ℕ) (x : ℝ) : ℝ := x^((d:ℝ)⁻¹)

theorem root_nonneg (d : ℕ) (hx : 0 ≤ x) : 0 ≤ root d x := rpow_nonneg hx _
theorem root_pos (d : ℕ) (hx : 0 < x) : 0 < root d x := rpow_pos_of_pos hx _

theorem root_pow (hd : 0 < d) (hx : 0 ≤ x) : (root d x)^d = x :=
  rpow_inv_natCast_pow hx hd.ne'

theorem pow_root (hd : 0 < d) (hx : 0 ≤ x) : root d (x^d) = x :=
  pow_rpow_inv_natCast hx hd.ne'

theorem root_mono (d : ℕ) (hx : 0 ≤ x) (h : x ≤ y) : root d x ≤ root d y :=
  rpow_le_rpow hx h (by positivity)

theorem le_root (hd : 0 < d) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ≤ root d y ↔ x^d ≤ y := by
  rw [← pow_le_pow_iff_left₀ hx (root_nonneg d hy) hd.ne', root_pow hd hy]

@[simp] theorem root_one (x : ℝ) : root 1 x = x := by simp [root]

/-- The two-term Hölder step for passing from the horizontal slices to the
next ambient dimension. -/
theorem holder_step (d : ℕ) (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x/a^d + y/b^d ≤ z/(a+b)^d) :
    root (d+1) x + root (d+1) y ≤ root (d+1) z := by
  let u := root (d+1) x
  let v := root (d+1) y
  have hu : 0 ≤ u := root_nonneg _ hx
  have hv : 0 ≤ v := root_nonneg _ hy
  have hsum : a/(a+b)+b/(a+b)=1 := by rw [← add_div, div_self (by positivity)]
  have hc := (convexOn_pow (𝕜 := ℝ) (d+1)).2
    (show u/a ∈ Set.Ici 0 from div_nonneg hu ha.le)
    (show v/b ∈ Set.Ici 0 from div_nonneg hv hb.le)
    (div_nonneg ha.le (add_pos ha hb).le) (div_nonneg hb.le (add_pos ha hb).le) hsum
  simp only [smul_eq_mul] at hc
  have h₁ : a/(a+b)*(u/a)+b/(a+b)*(v/b)=(u+v)/(a+b) := by field_simp
  have hu' : u^(d+1) = x := root_pow (Nat.succ_pos _) hx
  have hv' : v^(d+1) = y := root_pow (Nat.succ_pos _) hy
  have h₂ : a/(a+b)*(u/a)^(d+1)+b/(a+b)*(v/b)^(d+1) =
      (x/a^d+y/b^d)/(a+b) := by
    rw [div_pow, div_pow, hu', hv', pow_succ a, pow_succ b]
    field_simp
  rw [h₁, h₂] at hc
  have hh := hc.trans (div_le_div_of_nonneg_right h (add_pos ha hb).le)
  rw [div_pow] at hh
  apply (le_root (Nat.succ_pos _) (add_nonneg hu hv) hz).mpr
  apply (div_le_div_iff_of_pos_right (show 0 < (a+b)^(d+1) by positivity)).mp
  exact hh.trans_eq (by rw [pow_succ (a+b)]; field_simp)

variable {I J K : Finset ℤ}

/-- A pair of adjacent output levels allows both input cardinalities in full. -/
theorem adjacent (hi : I.Nonempty) (hj : J.Nonempty)
    (h : ∀ i ∈ I, ∀ j ∈ J, i+j ∈ K ∧ i+j+1 ∈ K) :
    I.card + J.card ≤ K.card := by
  obtain ⟨a, ha, hm⟩ := I.exists_max_image id hi
  obtain ⟨b, hb, hn⟩ := J.exists_min_image id hj
  let F := fun i : ℤ => i+b
  let G := fun j : ℤ => a+j+1
  have hf : Function.Injective F := fun _ _ he => add_right_cancel he
  have hg : Function.Injective G := fun _ _ he => add_left_cancel (add_right_cancel he)
  have hd : Disjoint (I.image F) (J.image G) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨j, hj, h'⟩ := mem_image.mp hz'
    have hi' : i ≤ a := hm _ hi
    have hj' : b ≤ j := hn _ hj
    unfold F G at h'
    omega
  have hs : I.image F ∪ J.image G ⊆ K := by
    intro z hz
    rcases mem_union.mp hz with hx | hx
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact (h _ hi _ hb).1
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      exact (h _ ha _ hj).2
  simpa only [card_union_of_disjoint hd, card_image_of_injective _ hf,
    card_image_of_injective _ hg] using card_le_card hs

end Lattice

end ComplexGap


end Directions.Critical
