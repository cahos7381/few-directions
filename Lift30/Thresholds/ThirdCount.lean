/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdFill
/-!
# Counting the directions of two-ended stacks
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
local notation "φ" => Corona.phase


namespace Border
variable (c : Border P a g h k)
include c

theorem unit : UnitSet P := fun _ hx => c.frame.unit _ (c.sub hx)
theorem tip_unit : UnitSet (tip P a h) := fun _ hx => c.unit _ (mem_inter.mp hx).1
theorem tips_unit : UnitSet (flank P a g h (k+2)) := fun _ hx => c.unit _ (mem_inter.mp hx).1

theorem occupied (hi : i<k+2) : (tip P (a*g^i) h).Nonempty := by
  by_cases hz : i=0
  · simpa [hz] using c.first
  by_cases he : i=k+1
  · rw [he];exact c.last
  have hx : a*g^i∈Directions.layer h (a*g^i) :=
    (mem_layer c.frame.pos (unit_ne (c.frame.coord_unit _))).mpr rfl
  exact ⟨_,mem_inter.mpr ⟨c.full _ (by omega) (by omega) hx,hx⟩⟩

theorem tip_full (hi : 0 < i) (hj : i<k+1) : (tip P (a*g^i) h).card=h := by
  rw [tip,inter_eq_right.mpr (c.full _ hi hj),card_layer c.frame.pos (unit_ne (c.frame.coord_unit _))]

theorem population :
    P.card=k*h+(tip P a h).card+(tip P (a*g^(k+1)) h).card := by
  have hs : (stack a g h (k+2) \ Directions.layer h a) \ P =
      Directions.layer h (a*g^(k+1)) \ P := by
    ext z
    simp only [mem_sdiff]
    constructor
    · rintro ⟨⟨hz,hne⟩,hp⟩
      obtain ⟨i,hi,ht⟩ := mem_stack.mp hz
      by_cases he : i=k+1
      · exact ⟨he ▸ ht,hp⟩
      have h₀ : i≠0 := by rintro rfl;exact hne (by simpa using ht)
      exact (hp (c.full _ (by omega) (by omega) ht)).elim
    rintro ⟨hz,hp⟩
    exact ⟨⟨mem_stack.mpr ⟨_,by omega,hz⟩,
      disjoint_left.mp (c.frame.first_disjoint (by omega : 0 < k+1)) hz⟩,hp⟩
  have hc := c.frame.loss_eq c.sub
  have hh := card_inter_add_card_sdiff (Directions.layer h (a*g^(k+1))) P
  rw [Corona.loss,hs,show k+2-1=k+1 by omega,add_mul,one_mul] at hc
  rw [card_layer c.frame.pos (unit_ne (c.frame.coord_unit _)),inter_comm] at hh
  unfold tip at *
  omega

theorem cross_full (hi : 0 < i) (hj : i < k+1) (hn : j < k+2) (hd : i≠j) :
    Directions.layer h (a^2*g^(i+j))⊆products P := by
  have he := layer_full c.frame.pos c.frame.anchor c.frame.step
    (show tip P (a*g^i) h ⊆ Directions.layer h (a*g^i) from inter_subset_right)
    (show tip P (a*g^j) h ⊆ Directions.layer h (a*g^j) from inter_subset_right)
    (by rw [c.tip_full hi hj];have := card_pos.mpr (c.occupied hn);omega)
  rw [←he]
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  obtain ⟨hy,hy'⟩ := mem_inter.mp hy
  exact (mem_products c.unit).mpr ⟨x,hx,y,hy,
    fun h => disjoint_left.mp (c.frame.disjoint hd) hx' (h ▸ hy'),rfl⟩

theorem mid_sub : middle a g h (k+2)⊆products P := by
  intro z hz
  obtain ⟨l,hl,hu,hz⟩ := (mid_mem c.frame).mp hz
  have hk := c.length
  by_cases hv : l<k+1
  · apply c.cross_full hl hv (j:=0) (by omega) (by omega)
    rwa [add_zero]
  by_cases he : l=k+1
  · apply c.cross_full (i:=k) (by omega) (by omega) (j:=1) (by omega) (by omega)
    rwa [he] at hz
  apply c.cross_full (i:=l-(k+1)) (by omega) (by omega) (j:=k+1) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega)]

theorem ends_formula :
    products P=middle a g h (k+2) ∪ (products (tip P a h) ∪ products (flank P a g h (k+2))) := by
  have hm : ∀ A⊆P, products A ⊆ products P :=
    fun _ hs => image_mono _ (codes_mono hs)
  refine Subset.antisymm ?_ (union_subset (c.mid_sub)
    (union_subset (hm _ inter_subset_left) (hm _ inter_subset_left)))
  intro z hz
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := (mem_products c.unit).mp hz
  obtain ⟨i,hi,ht⟩ := mem_stack.mp (c.sub hx)
  obtain ⟨j,hj,hv⟩ := mem_stack.mp (c.sub hy)
  by_cases he : i+j=0
  · rw [show i=0 by omega,pow_zero,mul_one] at ht
    rw [show j=0 by omega,pow_zero,mul_one] at hv
    exact mem_union_right _ (mem_union_left _ ((mem_products c.tip_unit).mpr
      ⟨x,mem_inter.mpr ⟨hx,ht⟩,y,mem_inter.mpr ⟨hy,hv⟩,hne,rfl⟩))
  by_cases hf : i+j=(k+2)-1+((k+2)-1)
  · rw [show i=(k+2)-1 by omega] at ht
    rw [show j=(k+2)-1 by omega] at hv
    exact mem_union_right _ (mem_union_right _ ((mem_products (c.tips_unit)).mpr
      ⟨x,mem_inter.mpr ⟨hx,ht⟩,y,mem_inter.mpr ⟨hy,hv⟩,hne,rfl⟩))
  exact mem_union_left _ ((mid_mem c.frame).mpr ⟨i+j,by omega,by omega,
    layer_mul_mem c.frame.pos (unit_ne c.frame.anchor) (unit_ne c.frame.step) ht hv⟩)

theorem ends_count :
    (codes P).card=(2*(k+2)-3)*h+(products (tip P a h)).card+(products (flank P a g h (k+2))).card := by
  obtain ⟨ha,hb⟩ := ends_sub c.frame c.unit
  have hi : Disjoint (middle a g h (k+2))
      (products (tip P a h) ∪ products (flank P a g h (k+2))) :=
    sdiff_disjoint.mono_right (union_subset_union ha hb)
  rw [←prod_card,c.ends_formula,card_union_of_disjoint hi,mid_count c.frame,
    card_union_of_disjoint ((end_disjoint c.frame).mono ha hb),add_assoc]


theorem test :
    (codes P).card+s=2*P.card ↔
    h+(products (tip P a h)).card+(products (tip P (a*g^(k+1)) h)).card+s=
      2*(tip P a h).card+2*(tip P (a*g^(k+1)) h).card := by
  rw [c.ends_count,c.population,flank,show k+2-1=k+1 by omega,
    show 2*(k+2)-3=2*k+1 by omega,add_mul,one_mul,mul_assoc]
  omega

end Border

end Directions.BandGap.Lift.Drop.Gram.Three
