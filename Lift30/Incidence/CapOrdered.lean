/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapConic
public import Directions.Occupancy.HullOrder

/-!
# Ordered bipartite directions under a uniform line bound
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift



/-- The rows are indexed by the observers `A`. The opposite team has a common
order `f` in which every row of labels strictly increases. Distinct rows may
reuse a direction, and a direction may have more than one label. -/
structure OrderedCross (A Y : Finset ℂ) (B D r : ℕ) (t : ℂ → ℂ → ℕ) (f : ℕ → ℂ) : Prop where
  bound : LineBound (A ∪ Y) B
  left : A.card = r
  right : Y.card = r
  disjoint : Disjoint A Y
  mem : ∀ i, i < r → f i ∈ Y
  small : ∀ x ∈ A, ∀ y ∈ Y, t x y < D*r
  reads : ∀ x ∈ A, ∀ y ∈ Y, ∀ u ∈ A, ∀ v ∈ Y, t x y = t u v → code (y-x) = code (v-u)
  increasing : ∀ x ∈ A, ∀ i j, i < j → j < r → t x (f i) < t x (f j)
  directions : ∀ x ∈ A, ∀ i j, i < j → j < r → code (f i-x) ≠ code (f j-x)

namespace OrderedCross

variable {A Y : Finset ℂ} {B D r i j : ℕ} {t : ℂ → ℂ → ℕ} {f : ℕ → ℂ} {x y : ℂ}

theorem ne (h : OrderedCross A Y B D r t f) (hx : x ∈ A) (hy : y ∈ Y) : x ≠ y :=
  fun he => disjoint_left.mp h.disjoint hx (he.symm ▸ hy)

theorem ordered (h : OrderedCross A Y B D r t f) (hij : i < j) (hj : j < r) :
    f i ≠ f j := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by rw [h.left];omega)
  exact ne_of_apply_ne (t x) (h.increasing x hx i j hij hj).ne

theorem inj (h : OrderedCross A Y B D r t f) : Set.InjOn f (↑(range r) : Set ℕ) := by
  intro i hi j hj he
  rcases lt_trichotomy i j with hl|rfl|hl
  · exact (h.ordered hl (mem_range.mp hj) he).elim
  · rfl
  exact (h.ordered hl (mem_range.mp hi) he.symm).elim

theorem image (h : OrderedCross A Y B D r t f) : (range r).image f = Y := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact h.mem i (mem_range.mp hi)
  rw [card_image_of_injOn h.inj,card_range,h.right]

theorem sees (h : OrderedCross A Y B D r t f) (hx : x ∈ A) (hij : i < j) (hj : j < r) :
    turn (f i) (f j) x ≠ 0 := by
  rw [← Corners.cycle]
  have h₁ := h.ne hx (h.mem _ (hij.trans hj))
  have h₂ := h.ne hx (h.mem _ hj)
  exact fun ht => h.directions _ hx _ _ hij hj
    ((collinear_iff_code h₁ h₂).mp ((collinear_iff_turn h₁ h₂).mpr ht))

end OrderedCross

end Directions.BandGap.Lift

