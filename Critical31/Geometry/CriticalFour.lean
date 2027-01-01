/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalTriples

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Four consecutive singletons in the unit-height row are symmetric and equally spaced. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

structure FourInChart (P : Finset ℂ) (a b c d : ℝ) : Prop where
  ha : SingleRay P a
  hb : SingleRay P b
  hc : SingleRay P c
  hd : SingleRay P d
  ab : Adjacent P a b
  bc : Adjacent P b c
  cd : Adjacent P c d

structure Run (P : Finset ℂ) (j : ℕ) : Prop where
  row : ∀ i : ℕ, i ≤ j → UnitPair P i
  steps : ∀ i : ℕ, i < j → Adjacent P i (i+1)

theorem front_of_single (h : Critical P) (ho : Balanced P 0) (e : Adjacent P x y)
    (hx : SingleRay P x) (hy : SingleRay P y) : Front P := by
  have hn : spoke x ≠ spoke y := fun he => e.lt.ne (congrArg Complex.re he)
  refine ⟨h,ho,?_,one_lt_card.mpr ⟨_,e.left,_,e.right,e.lt.ne⟩⟩
  have he : code (spoke x - spoke y) = code 1 := by
    rw [code_eq_iff_det (sub_ne_zero.mpr hn) one_ne_zero]
    simp [det,spoke]
  exact he ▸ code_sub_mem hx.point hy.point hn

theorem FourInChart.front (h : FourInChart P a b c d) (hp : Critical P) (ho : Balanced P 0) :
    Front P := front_of_single hp ho h.ab h.ha h.hb

theorem FourInChart.complete (h : FourInChart P a b c d) (g : Front P) :
    UnitPair P a ∧ UnitPair P b ∧ UnitPair P c ∧ UnitPair P d ∧ c = 2*b-a ∧ d = 3*b-2*a := by
  obtain ⟨x,hx⟩ := g.down h.ab.left
  obtain ⟨y,hy⟩ := g.down h.bc.left
  obtain ⟨u,hu⟩ := g.down h.cd.left
  obtain ⟨v,hv⟩ := g.down h.cd.right
  have h₁ := g.triple_low h.ab h.bc h.ha h.hb h.hc hx hy hu
  have h₂ := g.triple_low h.bc h.cd h.hb h.hc h.hd hy hu hv
  have h₃ := g.singleton_product h.ab h.ha h.hb hx hy
  have h₄ := mul_le_mul_of_nonneg_left h₂ (lower_pos hx).le
  have ha := g.opposite_one h.ha hx (by linarith)
  have hb := g.complete_unit h.ab ha h.hb
  have hc := g.complete_unit h.bc hb h.hc
  have hd := g.complete_unit h.cd hc h.hd
  have he := g.unit_mid h.ab h.bc ha h.hb hc
  have hf := g.unit_mid h.bc h.cd hb h.hc hd
  exact ⟨ha,hb,hc,hd,he,by linarith⟩

namespace Run

theorem first (h : Run P j) (hj : 1 ≤ j) : Adjacent P 0 1 := by
  simpa using h.steps 0 hj

theorem first_unit (h : Run P j) : UnitPair P 0 := by simpa using h.row 0 (Nat.zero_le _)

theorem second_unit (h : Run P j) (hj : 1 ≤ j) : UnitPair P 1 := by simpa using h.row 1 hj

theorem front (h : Run P j) (hj : 1 ≤ j) (hp : Critical P) (ho : Balanced P 0) :
    Front P := front_of_single hp ho (h.first hj) h.first_unit.1 (h.second_unit hj).1

theorem start (h : Run P j) (hi : i ≤ j) : Run P i :=
  ⟨fun _ he => h.row _ (he.trans hi),fun _ he => h.steps _ (he.trans_le hi)⟩

theorem cons (h : Run P j) (e : Adjacent P j (j+1)) (hu : UnitPair P (j+1)) : Run P (j+1) := by
  constructor
  · intro i hi
    rcases hi.eq_or_lt with rfl|hi
    · simpa
    exact h.row _ (by omega)
  intro i hi
  rcases (show i ≤ j by omega).eq_or_lt with rfl|hi
  · exact e
  exact h.steps _ hi

end Run

end Directions.Critical
