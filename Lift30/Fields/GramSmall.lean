/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.GramInterior
/-!
# Local endpoint counts for small polygons
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes


theorem included (hu : UnitSet P) (hx : x∈P) (hy : y∈P) (hne : x≠y) :
    x*y∈products P := (mem_products hu).mpr ⟨x,hx,y,hy,hne,rfl⟩

theorem small_one (hu : UnitSet P) (hn : P.card≤1) : (products P).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨x,hx,y,hy,hxy,_⟩ := (mem_products hu).mp hz
  exact hxy (card_le_one_iff.mp hn hx hy)

theorem small_two (hu : UnitSet P) (hn : P.card=2) : (products P).card=1 := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hn
  apply card_eq_one.mpr
  refine ⟨x*y,Subset.antisymm ?_
    (singleton_subset_iff.mpr (included hu (by simp) (by simp) hxy))⟩
  intro z hz
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := (mem_products hu).mp hz
  simp only [mem_insert,mem_singleton] at ha hb ⊢
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | rfl | exact mul_comm ..

theorem small_three (hu : UnitSet P) (hn : 3≤P.card) : 3≤(products P).card := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hn
  have hs : ({x*y,x*z,y*z} : Finset ℂ)⊆products P := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨included hu hx hy hxy,included hu hx hz hxz,included hu hy hz hyz⟩
  have he : ({x*y,x*z,y*z} : Finset ℂ).card=3 := by
    refine card_eq_three.mpr ⟨_,_,_,?_,?_,?_,rfl⟩
    · exact mt (mul_left_cancel₀ (unit_ne (hu _ hx))) hyz
    · rw [mul_comm x y]
      exact mt (mul_left_cancel₀ (unit_ne (hu _ hy))) hxz
    exact mt (mul_right_cancel₀ (unit_ne (hu _ hz))) hxy
  exact he.ge.trans (card_le_card hs)

theorem dense (ha : ‖a‖=1) (hh : 0<h) (hs : P⊆Directions.layer h a) (hd : h+2<2*P.card) :
    (products P).card=h := by
  let F := multiplyBy a⁻¹ (inv_ne_zero (unit_ne ha))
  have hv : P.image F⊆roots h := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    simp only [F,multiplyBy_apply,mem_roots hh,mul_pow,inv_pow,
      (mem_layer hh (unit_ne ha)).mp (hs hx),inv_mul_cancel₀ (pow_ne_zero _ (unit_ne ha))]
  have hc := OneLayer.of_dense hh hv (by rw [card_image_of_injective _ F.injective];exact hd)
  rw [prod_card,←card_codes_affine F,hc.card hh]

/-- The second component records the number of restricted products. -/
structure Stats (h n m : ℕ) : Prop where
  bound : n≤h
  one : n≤1 → m=0
  two : n=2 → m=1
  three : 3≤n → 3≤m
  dense : h+2<2*n → m=h

theorem stats (ha : ‖a‖=1) (hh : 0<h) (hs : P⊆Directions.layer h a) :
    Stats h P.card (products P).card := by
  have hu : UnitSet P := fun _ hx => layer_unit hh ha (hs hx)
  exact ⟨(card_le_card hs).trans_eq (card_layer hh (unit_ne ha)),small_one hu,
    small_two hu,small_three hu,dense ha hh hs⟩

theorem first_stats (c : Corona.Cut P a g h k) :
    Stats h (tip P a h).card (products (tip P a h)).card :=
  stats c.frame.anchor c.frame.pos inter_subset_right

theorem last_stats (c : Corona.Cut P a g h k) :
    Stats h (flank P a g h k).card (products (flank P a g h k)).card :=
  stats (c.frame.coord_unit _) c.frame.pos inter_subset_right

end Directions.BandGap.Lift.Drop.Gram
