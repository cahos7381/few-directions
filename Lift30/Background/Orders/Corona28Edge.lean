module

public import Lift30.Background.Orders.Corona28Threshold

/-!
# The only defective product class is the square of an endpoint

If the product has any holes at all, orient the progression so that the
smallest phase class is the first one. The missing products are exactly
the missing values in the square of that class, with no other losses.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P : Finset ℂ} {h t : ℕ} {e x y r δ : ℝ}

/-- No distinct pair of phases has midpoint e. -/
def Edge (P : Finset ℂ) (e : ℝ) :=
  ∀ x∈P.image phase, ∀ y∈P.image phase, x+y=e+e → x=y

theorem Edge.ends (he : Edge P e) (hd : 0<δ) (hr : P.image phase = ruler r δ (classes P))
    (he' : e∈P.image phase) :
    e=r ∨ e=r-(↑(classes P-1):ℝ)*δ := by
  rw [hr] at he'
  obtain ⟨i,hi,hi'⟩ := mem_image.mp he'
  have h := mem_range.mp hi
  by_cases hz : i=0
  · left
    simpa [hz] using hi'.symm
  by_cases hj : i=classes P-1
  · right
    exact hi'.symm.trans (by rw [hj])
  have hl : r-(↑(i-1):ℝ)*δ∈P.image phase := by
    rw [hr]
    exact mem_image.mpr ⟨i-1,mem_range.mpr (by omega),rfl⟩
  have hu : r-(↑(i+1):ℝ)*δ∈P.image phase := by
    rw [hr]
    exact mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩
  have hc := he _ hl _ hu
  rw [Nat.cast_sub (show 1 ≤ i by omega),Nat.cast_add,Nat.cast_one] at hc
  have hp := hc (by rw [←hi'];ring)
  exfalso
  linarith

theorem Edge.track (hed : Edge P e) (o : Common P h) (he : e∈P.image phase) :
    ∃ a g:ℂ, Track P a g ∧ phase a=e := by
  obtain ⟨r,δ,hd,hr⟩ := phase_ruler o.unit o.small
  rcases hed.ends hd hr he with he'|he'
  · have ht : ∀ i<classes P, e+i*(-δ)∈P.image phase := by
      intro i hi
      rw [hr,he']
      exact mem_image.mpr ⟨i,mem_range.mpr hi,by ring⟩
    obtain ⟨a,g,hw,ha,_⟩ := track_of_progression o.unit o.width (neg_ne_zero.mpr hd.ne') ht
    exact ⟨a,g,hw,ha⟩
  have ht : ∀ i<classes P, e+i*δ∈P.image phase := by
    intro i hi
    rw [hr,he']
    refine mem_image.mpr ⟨classes P-1-i,mem_range.mpr (show classes P-1-i < classes P by omega),?_⟩
    rw [Nat.cast_sub (show i≤classes P-1 by omega)]
    ring
  obtain ⟨a,g,hw,ha,_⟩ := track_of_progression o.unit o.width hd.ne' ht
  exact ⟨a,g,hw,ha⟩

namespace Common

variable (o : Common P h)
include o

theorem edge (hn : fill (P*P) h ≠ P*P)
    (he : e∈P.image phase) (hmin : ∀ x∈P.image phase, (cell P e).card≤(cell P x).card) :
    Edge P e := by
  intro x hx y hy hxy
  by_contra hne
  apply hn
  apply Subset.antisymm _ (fill_sub o.pos _)
  intro z hz
  by_contra hnot
  have hg := o.product_gaps he hmin (mem_sdiff.mpr ⟨hz,hnot⟩)
  obtain ⟨w,hw,hw'⟩ := (in_fill o.pos).mp (mem_sdiff.mp hg).1
  obtain ⟨a,ha⟩ := cell_nonempty.mpr hx
  obtain ⟨b,hb⟩ := cell_nonempty.mpr hy
  obtain ⟨hw,he'⟩ := mem_cell.mp (cell_prod_subset o.unit e e hw)
  obtain ⟨hp,hp'⟩ := mem_cell.mp (cell_prod_subset o.unit x y (mul_mem_mul ha hb))
  have hpow := (o.product_iff hp hw).mpr (hp'.trans (hxy.trans he'.symm))
  apply hnot
  apply mul_subset_mul (cell_subset (P:=P) (x:=x)) (cell_subset (P:=P) (x:=y))
  rw [(o.orbit _ hx).full (o.orbit _ hy) (cell_unit o.unit _) (cell_unit o.unit _)
    o.pos ha hb (o.dense x hx y hy hne)]
  exact (mem_lift o.pos).mpr (mem_singleton.mpr (hpow.trans hw').symm)

theorem cell_square (hed : Edge P e) :
    cell (P*P) (e+e) = cell P e * cell P e := by
  apply Subset.antisymm _ (cell_prod_subset o.unit _ _)
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_cell.mp hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
  rw [phase_mul (o.unit _ ha) (o.unit _ hb)] at hz'
  have he := hed _ (mem_image_of_mem phase ha) _ (mem_image_of_mem phase hb) hz'
  exact mul_mem_mul (mem_cell.mpr ⟨ha,by linarith⟩) (mem_cell.mpr ⟨hb,by linarith⟩)

theorem gap_eq (hn : fill (P*P) h ≠ P*P)
    (he : e∈P.image phase) (hmin : ∀ x∈P.image phase, (cell P e).card≤(cell P x).card) :
    fill (P*P) h \ (P*P) = fill (cell P e * cell P e) h \ (cell P e * cell P e) := by
  apply Subset.antisymm (o.product_gaps he hmin)
  rw [←o.cell_square (o.edge hn he hmin)]
  exact cell_gaps (unit_mul o.unit o.unit) o.pos _

theorem exact_cost (hn : fill (P*P) h ≠ P*P)
    (he : e∈P.image phase) (hmin : ∀ x∈P.image phase, (cell P e).card≤(cell P x).card) :
    (P*P).card = (2*classes P-2)*h + (cell P e * cell P e).card := by
  have h₁ := card_sdiff_add_card_eq_card (fill_sub o.pos (cell P e * cell P e))
  have h₂ := card_sdiff_add_card_eq_card (fill_sub o.pos (P*P))
  have ho := o.orbit e he
  have hu := cell_unit o.unit e
  have hn' := cell_nonempty.mpr he
  rw [(ho.mul ho).filled_card (unit_mul hu hu) o.pos (hn'.mul hn')] at h₁
  rw [o.product_completion_card,o.gap_eq hn he hmin] at h₂
  have hw := o.width
  rw [show 2*classes P-1=2*classes P-2+1 by omega,Nat.succ_mul] at h₂
  omega

theorem defect (hn : fill (P*P) h ≠ P*P)
    (he : e∈P.image phase) (hmin : ∀ x∈P.image phase, (cell P e).card≤(cell P x).card) :
    ∃ d:ℕ, P.card+d=(classes P-1)*h+(cell P e).card ∧
      (cell P e * cell P e).card+2*d<2*(cell P e).card := by
  have h₁ := o.cell_limit he
  have h₂ := o.exact_cost hn he hmin
  have h₃ := o.small
  have hw := o.width
  rw [show 2*classes P-2=2*(classes P-1) by omega,mul_assoc] at h₂
  rw [show classes P = classes P-1+1 by omega,Nat.succ_mul] at h₁
  refine ⟨(classes P-1)*h+(cell P e).card-P.card,by omega,by omega⟩

end Common

end Directions.Corona
