/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Boundary.IsoPetridis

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

variable {X B : Finset (Grid d)}

/-- A tangent inequality written without negative powers. -/
theorem tangent_sum (d : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^d*(x+d*y) ≤ x*(x+y)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hh := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    have he := show 0 ≤ (d:ℝ)*x^d*y^2 by positivity
    push_cast
    rw [pow_succ, pow_succ]
    linarith only [hh, he]

private theorem numeric (hd : 0 < d) (ha : 0 < a) (hx : a ≤ x)
    (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hl : root d a + root d b ≤ root d z) (hu : z ≤ c*a) :
    d*root d b ≤ root d x*(c-1) := by
  let u := root d a
  let v := root d b
  have h₁ : 0 < u := root_pos _ ha
  have h₂ : 0 ≤ v := root_nonneg _ hb
  have hpow : (u+v)^d ≤ z := (le_root hd (by positivity) hz).mp hl
  have ht := tangent_sum d h₁.le h₂
  rw [show u^d = a from root_pow hd ha.le] at ht
  have hcap := ht.trans (mul_le_mul_of_nonneg_left (hpow.trans hu) h₁.le)
  have hh : d*v ≤ u*(c-1) := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [hcap]
  have hc : 0 ≤ c-1 := by
    apply nonneg_of_mul_nonneg_right _ h₁
    exact le_trans (by positivity) hh
  exact hh.trans (mul_le_mul_of_nonneg_right (root_mono _ ha.le hx) hc)

/-- Finite form of the lower estimate. A translate of the cube costs `m`
steps, while the cardinality inside the root comes from `n` steps. -/
theorem finite_bound (hd : 0 < d) (hx : X.Nonempty) (h₀ : 0 ∈ B)
    {v : Grid d} (hm : cube d + {v} ⊆ m • B) (n : ℕ) :
    d*root d (n • B).card ≤ root d X.card*((ratio X B)^(n+m)-1) := by
  obtain ⟨A, hs, ha, hp⟩ := petridis hx B
  have ht : A + n • B + cube d + {v} ⊆ A + (n+m) • B := by
    rw [add_assoc (A + n • B), add_nsmul, ← add_assoc A]
    exact add_subset_add (Subset.refl _) hm
  have hcard := card_le_card ht
  rw [card_add_singleton] at hcard
  have hu : ((A + n • B + cube d).card:ℝ) ≤ (ratio X B)^(n+m)*A.card :=
    (Nat.cast_le.mpr hcard).trans (hp _)
  exact numeric hd (by exact_mod_cast card_pos.mpr ha) (Nat.cast_le.mpr (card_le_card hs))
    (by positivity) (by positivity) (brunn_minkowski hd ha ⟨0, zero_mem_nsmul h₀⟩) hu

/-- A nonempty finite set cannot absorb every generator of the lattice. -/
theorem card_lt (hd : 0 < d) (hx : X.Nonempty) (h₀ : 0 ∈ B)
    (hgen : AddSubgroup.closure (B : Set (Grid d)) = ⊤) :
    X.card < (X+B).card := by
  obtain ⟨m, v, _, hm⟩ := shift_into h₀ hgen (cube d)
  have hh := finite_bound hd hx h₀ hm 0
  have hpos : 0 < root d (0 • B).card :=
    root_pos _ (by exact_mod_cast card_pos.mpr (show (0 • B).Nonempty from ⟨0, zero_mem_nsmul h₀⟩))
  by_contra! h
  have hi : ratio X B ≤ 1 :=
    (div_le_one (by exact_mod_cast card_pos.mpr hx)).mpr (by exact_mod_cast h)
  have hs := pow_le_one₀ (ratio_nonneg _ _) hi (n := 0+m)
  exact (mul_pos (show (0:ℝ) < d by positivity) hpos).not_ge
    (hh.trans (mul_nonpos_of_nonneg_of_nonpos (root_nonneg _ (by positivity))
      (sub_nonpos.mpr hs)))

end Lattice

end ComplexGap


end Directions.Critical
