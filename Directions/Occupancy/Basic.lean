module

public import  Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Real directions in the plane

The point type is ℂ viewed as a real vector space. Directions really are one-dimensional
real subspaces. We prove a separate coding theorem to do the counting in ℂ.
-/

@[expose] public section

noncomputable section
open scoped ComplexConjugate
open Finset

namespace Directions

def ray (z : ℂ) : Submodule ℝ ℂ := Submodule.span ℝ {z}

open scoped Classical in
/-- The set of directions of all nondegenerate chords, including the vertical direction. -/
def lines (P : Finset ℂ) : Finset (Submodule ℝ ℂ) :=
  P.offDiag.image fun ab => ray (ab.1 - ab.2)

def General (P : Finset ℂ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
    ¬Collinear ℝ ({x, y, z} : Set ℂ)

/-- Exactly one interior point and all other points are extreme. -/
def SingleInterior (P : Finset ℂ) (p : ℂ) : Prop :=
  p ∈ P ∧ p ∈ interior (convexHull ℝ (P : Set ℂ)) ∧
  (convexHull ℝ (P : Set ℂ)).extremePoints ℝ = ↑(P.erase p)

/-- A nonzero real quadratic polynomial of degree at most two vanishes on P.
This includes every ellipse as well as degenerate conics. -/
def OnConic (P : Finset ℂ) : Prop :=
  ∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
    ∀ z ∈ P, a * z.re ^ 2 + b * z.re * z.im + c * z.im ^ 2 +
      d * z.re + e * z.im + f = 0

def code (z : ℂ) : ℂ := z / conj z

def codes (P : Finset ℂ) : Finset ℂ :=
  P.offDiag.image fun ab => code (ab.1 - ab.2)

theorem mem_codes {P : Finset ℂ} {d : ℂ} :
    d ∈ codes P ↔ ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ code (x - y) = d := by
  simp only [codes, mem_image, mem_offDiag, Prod.exists, and_assoc]
  grind

theorem codes_mono {P Q : Finset ℂ} (h : P ⊆ Q) : codes P ⊆ codes Q :=
  image_mono _ (offDiag_mono h)

theorem code_sub_mem {P : Finset ℂ} {x y : ℂ} (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) :
    code (x - y) ∈ codes P :=
  mem_codes.mpr ⟨x, hx, y, hy, hne, rfl⟩

@[simp] theorem code_neg (z : ℂ) : code (-z) = code z := by simp [code]

theorem code_sub_swap (x y : ℂ) : code (x - y) = code (y - x) := by
  rw [← code_neg, neg_sub]

theorem code_mul (x y : ℂ) : code (x * y) = code x * code y := by
  simp only [code, map_mul, div_mul_div_comm]

theorem code_smul (z : ℂ) {r : ℝ} (hr : r ≠ 0) : code (r • z) = code z := by
  rw [Complex.real_smul, code_mul]
  simp [code, hr]

theorem code_eq_iff {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    code u = code v ↔ ∃ r : ℝ, r • v = u := by
  constructor
  · intro he
    have hreal : conj (u / v) = u / v := by
      rw [map_div₀, div_eq_div_iff (by simpa using hv) hv]
      rw [code, code, div_eq_div_iff (by simpa using hu) (by simpa using hv)] at he
      rw [mul_comm, ← he]
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hreal
    exact ⟨r, by rw [Complex.real_smul, ← hr, div_mul_cancel₀ _ hv]⟩
  · rintro ⟨r, rfl⟩
    exact code_smul v (fun hr => hu (by simp [hr]))

theorem ray_eq_iff {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ray u = ray v ↔ code u = code v := by
  unfold ray
  rw [le_antisymm_iff, Submodule.span_singleton_le_iff_mem,
    Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton,
    Submodule.mem_span_singleton, ← code_eq_iff hu hv, ← code_eq_iff hv hu]
  exact ⟨And.left, fun h => ⟨h, h.symm⟩⟩

theorem card_image_eq_of_fibers {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {s : Finset α} {f : α → β} {g : α → γ}
    (h : ∀ i ∈ s, ∀ j ∈ s, f i = f j ↔ g i = g j) :
    (s.image f).card = (s.image g).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hi := ih fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have hm : f a ∈ s.image f ↔ g a ∈ s.image g := by
      simp only [mem_image]
      exact exists_congr fun j => and_congr_right fun hj =>
        h j (mem_insert_of_mem hj) a (mem_insert_self ..)
    simp only [image_insert, card_insert_eq_ite, hi, hm]

theorem card_lines (P : Finset ℂ) : (lines P).card = (codes P).card := by
  classical
  apply card_image_eq_of_fibers
  intro i hi j hj
  exact ray_eq_iff (sub_ne_zero.mpr (mem_offDiag.mp hi).2.2)
    (sub_ne_zero.mpr (mem_offDiag.mp hj).2.2)

theorem collinear_iff_code {x y z : ℂ} (hxy : x ≠ y) (hxz : x ≠ z) :
    Collinear ℝ ({x, y, z} : Set ℂ) ↔ code (y - x) = code (z - x) := by
  rw [code_eq_iff (sub_ne_zero.mpr hxy.symm) (sub_ne_zero.mpr hxz.symm)]
  change _ ↔ ∃ r : ℝ, r • (z -ᵥ x) = y -ᵥ x
  rw [← vadd_left_mem_affineSpan_pair, vsub_vadd]
  constructor
  · intro h
    exact h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxz
  · intro h
    rw [Set.insert_comm]
    exact collinear_insert_of_mem_affineSpan_pair h

theorem unit_ne {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := fun h => by simp [h] at hz

theorem unit_conj {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  simp [Complex.mul_conj', hz]

theorem code_unit {z : ℂ} (hz : ‖z‖ = 1) : code z = z ^ 2 := by
  rw [code, div_eq_iff (by simpa using unit_ne hz), pow_two, mul_assoc, unit_conj hz, mul_one]

theorem code_chord {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) :
    code (x - y) = -(x * y) := by
  rw [code, div_eq_iff (by simpa only [map_ne_zero] using sub_ne_zero.mpr hne), map_sub]
  linear_combination y * unit_conj hx - x * unit_conj hy

end Directions
