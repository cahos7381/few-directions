module

public import Directions.Occupancy.Restricted
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
# Restricted products differ from ordinary products by o(|A|) at bounded doubling

For every omitted product d choose a single b with b²=d. The triangles indexed by
(a,d) have vertices (ab, a, b/a), using only AA, A and A/A as vertex classes.
The product of the two outer vertices recovers d, even in groups with 2-torsion.
A triangle made of three different witnesses would express an omitted product as
a product of distinct elements. We can therefore use the triangle removal lemma.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

open SimpleGraph SimpleGraph.TripartiteFromTriangles

namespace Diagonal

variable {G : Type*} [CommGroup G] [DecidableEq G] {A : Finset G}

def rep (d : ↥(missing A)) : G := (exists_square_of_missing d.property).choose

theorem rep_spec (d : ↥(missing A)) : rep d ∈ A ∧ rep d * rep d = d.val :=
  (exists_square_of_missing d.property).choose_spec

abbrev Cell (A : Finset G) := ↥(A * A) × ↥A × ↥(A / A)

def cell (a : ↥A) (d : ↥(missing A)) : Cell A :=
  (⟨a.val * rep d, mul_mem_mul a.property (rep_spec d).1⟩, a,
    ⟨rep d / a.val, div_mem_div (rep_spec d).1 a.property⟩)

def triangles (A : Finset G) : Finset (Cell A) :=
  univ.image fun p : ↥A × ↥(missing A) => cell p.1 p.2

theorem recover (a : ↥A) (d : ↥(missing A)) :
    (a.val * rep d) * (rep d / a.val) = d.val := by
  rw [mul_comm a.val, mul_assoc, mul_div_cancel, (rep_spec d).2]

theorem triangles_card (A : Finset G) :
    (triangles A).card = A.card * (missing A).card := by
  have hi : Function.Injective (fun p : ↥A × ↥(missing A) => cell p.1 p.2) := by
    rintro ⟨a,d⟩ ⟨b,e⟩ h
    have he : a = b := congrArg (fun p => p.2.1) h
    have hd : d = e := by
      apply Subtype.ext
      rw [← recover a d, ← recover b e]
      exact congrArg (fun p : Cell A => p.1.val * p.2.2.val) h
    exact Prod.ext he hd
  rw [triangles, card_image_of_injective _ hi, card_univ, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_coe]

variable {x : ↥(A * A)} {y : ↥A} {z : ↥(A / A)}

theorem witness (h : (x, y, z) ∈ triangles A) :
    ∃ d : ↥(missing A), x.val = y.val * rep d ∧ z.val = rep d / y.val := by
  obtain ⟨⟨a, d⟩, _, he⟩ := mem_image.mp h
  change cell a d = (x, y, z) at he
  simp only [cell, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact ⟨d, rfl, rfl⟩

theorem outer (h : (x, y, z) ∈ triangles A) : x.val * z.val ∈ missing A := by
  obtain ⟨d, hx, hz⟩ := witness h
  rw [hx, hz, recover]
  exact d.property

instance disjoint_triangles (A : Finset G) : ExplicitDisjoint (triangles A) where
  inj₀ x y z x' h k := by
    obtain ⟨d, hx, hz⟩ := witness h
    obtain ⟨e, hx', hz'⟩ := witness k
    have he := div_left_inj.mp (hz.symm.trans hz')
    exact Subtype.ext (by rw [hx, hx', he])
  inj₁ x y z y' h k := by
    obtain ⟨d, hx, hz⟩ := witness h
    obtain ⟨e, hx', hz'⟩ := witness k
    have hd : d = e := by
      apply Subtype.ext
      rw [← recover y d, ← recover y' e, ← hx, ← hz, ← hx', ← hz']
    subst e
    exact Subtype.ext (mul_right_cancel (hx.symm.trans hx'))
  inj₂ x y z z' h k := by
    obtain ⟨d, hx, hz⟩ := witness h
    obtain ⟨e, hx', hz'⟩ := witness k
    have he := mul_left_cancel (hx.symm.trans hx')
    exact Subtype.ext (by rw [hz, hz', he])

instance only_declared (A : Finset G) : NoAccidental (triangles A) where
  eq_or_eq_or_eq x x' y y' z z' h k l := by
    obtain ⟨d, hx', hz⟩ := witness h
    obtain ⟨e, hx, _⟩ := witness l
    have hm := outer k
    rw [hx, hz, mul_comm y.val, mul_assoc, mul_div_cancel] at hm
    have he := eq_of_missing (rep_spec e).1 (rep_spec d).1 hm
    exact Or.inl (Subtype.ext (by rw [hx, hx', he]))

def density (k : ℕ) : ℝ := 1 / ↑(169 * (k + 1) : ℕ)

theorem density_pos (k : ℕ) : 0 < density k := by unfold density; positivity

theorem triangle_density {k : ℕ} (hd : (A * A).card ≤ 3 * A.card)
    (h : A.card ≤ k * (missing A).card) :
    density k * ↑((Fintype.card ↥(A * A) + Fintype.card ↥A + Fintype.card ↥(A / A)) ^ 2 : ℕ) ≤
      ((triangles A).card : ℝ) := by
  have hdiv := div_card_bound hd
  rw [density, one_div, inv_mul_le_iff₀ (by positivity), triangles_card, Fintype.card_coe,
    Fintype.card_coe, Fintype.card_coe, ← Nat.cast_mul, Nat.cast_le]
  have hs : (A * A).card + A.card + (A / A).card ≤ 13 * A.card := by omega
  calc
    _ ≤ (13 * A.card) ^ 2 := Nat.pow_le_pow_left hs 2
    _ = 169 * A.card * A.card := by ring
    _ ≤ 169 * A.card * ((k + 1) * (missing A).card) :=
      Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_right _ (Nat.le_succ k)))
    _ = _ := by ring

theorem triangle_count {k : ℕ} (hd : (A * A).card ≤ 3 * A.card)
    (h : A.card ≤ k * (missing A).card) :
    triangleRemovalBound (density k) * (A.card : ℝ) ^ 3 ≤ (A.card : ℝ) ^ 2 := by
  have ht := (farFromTriangleFree _ (triangle_density hd h)).le_card_cliqueFinset
  rw [card_triangles, triangles_card, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at ht
  have hp := triangleRemovalBound_pos (density_pos k)
  have hle : A.card ≤ (A * A).card + (A.card + (A / A).card) := by omega
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) 3)
    hp.le).trans (ht.trans ?_)
  rw [Nat.cast_mul, sq]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_missing_le A)) (Nat.cast_nonneg _)

end Diagonal

open Diagonal

/-- A uniform threshold for the relative error 1/k. The size is immaterial
for the eventual theorem, and the regularity lemma makes it very large. -/
def removalThreshold (k : ℕ) : ℕ := ⌊(triangleRemovalBound (density k))⁻¹⌋₊ + 1

theorem missing_sparse {G : Type*} [CommGroup G] [DecidableEq G] {A : Finset G}
    {k : ℕ} (hA : removalThreshold k ≤ A.card)
    (hd : (A * A).card ≤ 3 * A.card) :
    k * (missing A).card < A.card := by
  have hp := triangleRemovalBound_pos (density_pos k)
  have hpos : 0 < A.card := lt_of_lt_of_le (Nat.succ_pos _) hA
  rw [removalThreshold, Nat.add_one_le_iff, Nat.floor_lt' (by positivity),
    inv_lt_iff_one_lt_mul₀' hp] at hA
  by_contra! h
  have h2 : 0 < (A.card : ℝ) ^ 2 := by positivity
  have hl := mul_lt_mul_of_pos_right hA h2
  have hu := triangle_count hd h
  nlinarith only [hl, hu]

end Directions
