/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Scales.ProductInput
public import Power31.Angular.SlopeTable
public import Power31.Angular.EdgeOrder

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

open Wiring

variable {P X Y : Finset ℂ} {r : ℝ} {x y : ℂ} {C : ℕ}

def scaled (r u : ℝ) (x : ℂ) := (x.re/r-u)/8

def height (r : ℝ) (x : ℂ) := (x.im/r)/8

theorem physical (hne : x.re ≠ y.re) (r u : ℝ) :
    (scaled r u y - scaled r u x) * slope x y = height r y - height r x := by
  have hh : (y.re-x.re)*slope x y = y.im-x.im := by
    rcases lt_or_gt_of_ne hne with h|h
    · rw [slope_eq h,mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')]
    rw [slope_symm,slope_eq h,←neg_sub x.re y.re,neg_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne'),
      neg_sub]
  unfold scaled height
  simp only [div_eq_mul_inv]
  linarith only [congrArg (fun a => a*r⁻¹*(8:ℝ)⁻¹) hh]

theorem scaled_width (u : ℝ) (h : 1 ≤ (y.re-x.re)/r ∧ (y.re-x.re)/r ≤ 4) :
    1/8 ≤ scaled r u y - scaled r u x ∧ scaled r u y - scaled r u x ≤ 1/2 := by
  rw [sub_div] at h
  unfold scaled
  constructor <;> linarith

theorem scaled_bounds (hX : X.Nonempty) (hY : Y.Nonempty)
    (h : ∀ x ∈ X, ∀ y ∈ Y, 1 ≤ (y.re - x.re)/r ∧ (y.re - x.re)/r ≤ 4) :
    ∃ u : ℝ, (∀ x ∈ X, 0 ≤ scaled r u x ∧ scaled r u x < 1) ∧
      ∀ y ∈ Y, 0 ≤ scaled r u y ∧ scaled r u y < 1 := by
  obtain ⟨x,hx,hu⟩ := exists_min_image X (fun p => p.re/r) hX
  let u := x.re/r
  have hx' : scaled r u x = 0 := by unfold scaled u; ring
  have hv : ∀ y ∈ Y, 0 ≤ scaled r u y ∧ scaled r u y < 1 := by
    intro y hy
    have ht := scaled_width u (h _ hx _ hy)
    constructor <;> linarith
  refine ⟨u,?_,hv⟩
  intro p hp
  obtain ⟨y,hy⟩ := hY
  have ht := scaled_width u (h _ hp _ hy)
  exact ⟨div_nonneg (sub_nonneg.mpr (hu p hp)) (by norm_num),by linarith [hv _ hy]⟩

namespace Table

def label (T : Table) (P : Finset ℂ) (i : ℕ) := tick P (T.x i) (T.y i)

structure Realizes (T : Table) (P X Y : Finset ℂ) : Prop where
  rows : T.X = X
  cols : T.Y = Y
  truth : ∀ i, T.f i = Directions.slope (T.x i) (T.y i)

end Table

theorem patch_table (h : Angles.Patch P X Y C) :
    ∃ T : Table, T.Realizes P X Y := by
  obtain ⟨r,_,hr⟩ := h.separated
  obtain ⟨u,hX,hY⟩ := scaled_bounds h.nonemptyX h.nonemptyY hr
  obtain ⟨e,he,hm,hb⟩ := ordered_list (fun p : ℂ × ℂ => tick P p.1 p.2)
    (h.nonemptyX.product h.nonemptyY)
  rw [card_product] at hb
  let x := fun i => (e i).1
  let y := fun i => (e i).2
  have hx : ∀ i, x i ∈ X := fun i => (mem_product.mp (he i)).1
  have hy : ∀ i, y i ∈ Y := fun i => (mem_product.mp (he i)).2
  have hne : ∀ i, (x i).re ≠ (y i).re := by
    intro i hi
    have hw := (hr _ (hx i) _ (hy i)).1
    rw [hi,sub_self,zero_div] at hw
    norm_num at hw
  have hedge : ∀ i, Wiring.Edge P (tick P (x i) (y i)) (x i) (y i) :=
    fun i => ⟨h.left (hx i),h.right (hy i),ne_of_apply_ne _ (hne i),rfl⟩
  have hmo : Monotone (fun i => slope (x i) (y i)) := by
    intro i j hij
    change slope (x i) (y i) ≤ slope (x j) (y j)
    have ht : tick P (x i) (y i) ≤ tick P (x j) (y j) := hm hij
    rcases ht.eq_or_lt with h'|h'
    · rw [←(hedge i).tilt_eq,←(hedge j).tilt_eq,h']
    exact ((hedge i).tick_lt (hedge j) h').le
  exact ⟨⟨X,Y,x,y,scaled r u,height r,(fun i => slope (x i) (y i)),hx,hy,hb,hmo,hX,hY,
    (fun a ha b hb => (scaled_width u (hr _ ha _ hb)).1),(fun i => physical (hne i) r u)⟩,
    rfl,rfl,fun _ => rfl⟩

end Directions.BandGap.Lift.Polar
