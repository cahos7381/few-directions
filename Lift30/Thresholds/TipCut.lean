/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.TipBase
/-!
# Saturation outside the distinguished layer
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Tips

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {p c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}


theorem rotate_layer (hh : 0<h) (ha : a≠0) (hw : w^h=1) :
    w*x ∈ Directions.layer h a ↔ x ∈ Directions.layer h a := by
  rw [mem_layer hh ha,mem_layer hh ha,mul_pow,hw,one_mul]

theorem rotate_tail (hh : 0<h) (ha : a≠0) (hg : g≠0) (hw : w^h=1)
    (hx : x∈stack a g h k \ Directions.layer h a) : w*x∈stack a g h k \ Directions.layer h a := by
  obtain ⟨hu,hv⟩ := mem_sdiff.mp hx
  obtain ⟨i,hi,hm⟩ := mem_stack.mp hu
  exact mem_sdiff.mpr ⟨mem_stack.mpr ⟨i,hi,(rotate_layer hh
    (mul_ne_zero ha (pow_ne_zero i hg)) hw).mpr hm⟩,mt (rotate_layer hh ha hw).mp hv⟩

theorem periodic_square (hp : Periodic E r) : Periodic (E*E) r := by
  intro w hw z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  rw [←mul_assoc]
  exact mul_mem_mul (hp _ hw _ hx) hy

theorem orbit_stabilizer (hh : 0<h) (ha : a≠0) (hs : E⊆Directions.layer h a) (hne : E.Nonempty)
    (hw : ∀ z∈E, w*z∈E) : w^h = 1 := by
  obtain ⟨x,hx⟩ := hne
  have hz : x≠0 := fun h => (pow_ne_zero _ ha) (by
    rw [←(mem_layer hh ha).mp (hs hx),h,zero_pow hh.ne'])
  have he := layer_orbit hh ha _ (hs (hw _ hx)) _ (hs hx)
  rw [mul_pow] at he
  exact mul_right_cancel₀ (pow_ne_zero _ hz) (he.trans (one_mul _).symm)

namespace Solid

variable (o : Solid X K r)
include o

theorem saturated (c : Corona.Cut X a g h k) :
    stack a g h k \ Directions.layer h a ⊆ X := by
  let Y := X ∪ (stack a g h k \ Directions.layer h a)
  have hs : X⊆Y := subset_union_left
  have hu : Y⊆stack a g h k := union_subset c.sub sdiff_subset
  have he : tip Y a h=tip X a h := by
    ext z
    simp only [Y,tip,mem_inter,mem_union,mem_sdiff]
    tauto
  have hz : Corona.loss Y a g h k=0 := by
    unfold Corona.loss
    rw [sdiff_eq_empty_iff_subset.mpr subset_union_right,card_empty]
  have cy : Corona.Cut Y a g h k := ⟨c.frame,hu,by rw [he,hz];have := c.budget;omega⟩
  have hm : (Y*Y).card≤(X*X).card := by rw [cy.product_count,c.product_count,he]
  exact subset_union_right.trans (o.maximal Y hs cy.unit hm)

theorem zero_loss (c : Corona.Cut X a g h k) : Corona.loss X a g h k=0 := by
  unfold Corona.loss
  rw [sdiff_eq_empty_iff_subset.mpr (o.saturated c),card_empty]

theorem restored (c : Corona.Cut X a g h k) :
    X = (stack a g h k \ Directions.layer h a) ∪ tip X a h := by
  refine Subset.antisymm ?_ (union_subset (o.saturated c) inter_subset_left)
  intro x hx
  by_cases ht : x∈Directions.layer h a
  · exact mem_union_right _ (mem_inter.mpr ⟨hx,ht⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨c.sub hx,ht⟩)

theorem tip_balance (c : Corona.Cut X a g h k) :
    (tip X a h*tip X a h).card+r=2*(tip X a h).card := by
  have hc := c.point_count
  rw [o.zero_loss c] at hc
  have hb := o.balance
  rw [c.product_count,show 2*k-2=2*(k-1) by omega,mul_assoc] at hb
  omega

theorem tip_periodic (c : Corona.Cut X a g h k) : Periodic (tip X a h) r := by
  rw [c.frame.tip_eq c.sub]
  intro u hu v hv
  obtain ⟨hx,hph⟩ := mem_cell.mp hv
  have hm := o.period _ hu _ hx
  refine mem_cell.mpr ⟨hm,?_⟩
  exact ((Corona.phase_eq (o.unit _ hm) (o.unit _ hx)).mpr
    ⟨r,o.pos,by rw [mul_pow,(mem_roots o.pos).mp hu,one_mul]⟩).trans hph

theorem tip_divisor (c : Corona.Cut X a g h k) : r ∣ h := by
  have hw := Complex.isPrimitiveRoot_exp r o.pos.ne'
  exact hw.dvd_of_pow_eq_one _ (orbit_stabilizer c.frame.pos (unit_ne c.frame.anchor)
    (show tip X a h⊆Directions.layer h a from inter_subset_right) (card_pos.mp c.tip_pos)
    (o.tip_periodic c _ ((mem_roots o.pos).mpr hw.pow_eq_one)))

theorem tip_exact (c : Corona.Cut X a g h k) : Exact (tip X a h*tip X a h) r := by
  intro w
  refine ⟨?_,periodic_square (o.tip_periodic c) w⟩
  intro hw
  have ha := pow_ne_zero 2 (unit_ne c.frame.anchor)
  obtain ⟨x,hx⟩ := card_pos.mp c.tip_pos
  have he := orbit_stabilizer c.frame.pos ha (c.frame.tip_square X)
    ⟨_,mul_mem_mul hx hx⟩ hw
  apply (o.exact w).mp
  rw [c.products]
  intro z hz
  rcases mem_union.mp hz with hv|hv
  · exact mem_union_left _ (rotate_tail c.frame.pos ha (unit_ne c.frame.step) he hv)
  exact mem_union_right _ (hw _ hv)

end Solid

end Directions.BandGap.Lift.Drop.Tips
