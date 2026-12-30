/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.GramStack
/-!
# Restricted products fill every interior layer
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


def flank (P : Finset ℂ) (a g : ℂ) (h k : ℕ) := tip P (a*g^(k-1)) h

def middle (a g : ℂ) (h k : ℕ) := stack (a^2) g h (2*k-1) \
  (Directions.layer h (a^2) ∪ Directions.layer h (a^2*g^(k-1+(k-1))))

theorem mid_mem (f : Corona.Frame a g h k) :
    z∈middle a g h k ↔ ∃ l, 0<l ∧ l<k-1+(k-1) ∧ z∈Directions.layer h (a^2*g^l) := by
  have hk := f.width
  rw [middle,mem_sdiff,mem_union]
  constructor
  · rintro ⟨hz,hne⟩
    obtain ⟨l,hl,ht⟩ := mem_stack.mp hz
    have hc : l≠0 := by rintro rfl;exact hne (.inl (by simpa using ht))
    have hd : l≠k-1+(k-1) := by rintro rfl;exact hne (.inr ht)
    exact ⟨l,by omega,by omega,ht⟩
  rintro ⟨l,hl,hu,hz⟩
  exact ⟨mem_stack.mpr ⟨l,by omega,hz⟩,fun h => h.elim
    (disjoint_left.mp (f.square.first_disjoint hl) hz)
    (disjoint_left.mp (f.square.disjoint hu.ne) hz)⟩

theorem end_disjoint (f : Corona.Frame a g h k) :
    Disjoint (Directions.layer h (a^2)) (Directions.layer h (a^2*g^(k-1+(k-1)))) :=
  (f.square.first_disjoint (by have := f.width;omega)).symm

theorem mid_count (f : Corona.Frame a g h k) : (middle a g h k).card=(2*k-3)*h := by
  have hk := f.width
  have hs : Directions.layer h (a^2*g^(k-1+(k-1))) ⊆ stack (a^2) g h (2*k-1) :=
    Corona.Frame.layer_sub (by omega)
  rw [middle,card_sdiff_of_subset (union_subset f.square.first_sub hs),
    card_union_of_disjoint (end_disjoint f),f.square.stack_card,
    card_layer f.pos (unit_ne f.square.anchor),card_layer f.pos (unit_ne (f.square.coord_unit _)),
    show 2*k-1=2*k-3+2 by omega,add_mul]
  omega

theorem cross_full (c : Corona.Cut P a g h k) (hi : i<j) (hj : j<k) :
    Directions.layer h (a^2*g^(i+j))⊆products P := by
  have he := layer_full c.frame.pos c.frame.anchor c.frame.step
    (show tip P (a*g^i) h ⊆ Directions.layer h (a*g^i) from inter_subset_right)
    (show tip P (a*g^j) h ⊆ Directions.layer h (a*g^j) from inter_subset_right)
    (c.pair (by omega) hj (by omega))
  rw [←he]
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  obtain ⟨hy,hy'⟩ := mem_inter.mp hy
  exact (mem_products c.unit).mpr ⟨x,hx,y,hy,
    fun h => disjoint_left.mp (c.frame.disjoint hi.ne) hx' (h ▸ hy'),rfl⟩

theorem mid_sub (c : Corona.Cut P a g h k) : middle a g h k⊆products P := by
  intro z hz
  obtain ⟨l,hl,hu,hz⟩ := (mid_mem c.frame).mp hz
  by_cases hv : l<k
  · apply cross_full c hl hv
    rwa [zero_add]
  have hi : l-(k-1)<k-1 := by omega
  apply cross_full c hi (by omega)
  rwa [Nat.sub_add_cancel (by omega)]

theorem tips_unit (c : Corona.Cut P a g h k) : UnitSet (flank P a g h k) :=
  fun _ hx => c.unit _ (mem_inter.mp hx).1

theorem ends_sub (f : Corona.Frame a g h k) (hu : UnitSet P) :
    products (tip P a h) ⊆ Directions.layer h (a^2) ∧
    products (flank P a g h k) ⊆ Directions.layer h (a^2*g^(k-1+(k-1))) := by
  constructor
  · intro z hz
    obtain ⟨x,hx,y,hy,_,rfl⟩ := (mem_products
      (show UnitSet (tip P a h) from fun _ hx => hu _ (mem_inter.mp hx).1)).mp hz
    exact f.tip_square P (mul_mem_mul hx hy)
  intro z hz
  obtain ⟨x,hx,y,hy,_,rfl⟩ := (mem_products
    (show UnitSet (flank P a g h k) from fun _ hx => hu _ (mem_inter.mp hx).1)).mp hz
  exact layer_mul_mem f.pos (unit_ne f.anchor) (unit_ne f.step)
    (mem_inter.mp hx).2 (mem_inter.mp hy).2

theorem ends_formula (c : Corona.Cut P a g h k) :
    products P=middle a g h k ∪ (products (tip P a h) ∪ products (flank P a g h k)) := by
  have hm : ∀ A⊆P, products A ⊆ products P :=
    fun _ hs => image_mono _ (codes_mono hs)
  refine Subset.antisymm ?_ (union_subset (mid_sub c)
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
  by_cases hf : i+j=k-1+(k-1)
  · rw [show i=k-1 by omega] at ht
    rw [show j=k-1 by omega] at hv
    exact mem_union_right _ (mem_union_right _ ((mem_products (tips_unit c)).mpr
      ⟨x,mem_inter.mpr ⟨hx,ht⟩,y,mem_inter.mpr ⟨hy,hv⟩,hne,rfl⟩))
  exact mem_union_left _ ((mid_mem c.frame).mpr ⟨i+j,by omega,by omega,
    layer_mul_mem c.frame.pos (unit_ne c.frame.anchor) (unit_ne c.frame.step) ht hv⟩)

theorem ends_count (c : Corona.Cut P a g h k) :
    (codes P).card=(2*k-3)*h+(products (tip P a h)).card+(products (flank P a g h k)).card := by
  obtain ⟨ha,hb⟩ := ends_sub c.frame c.unit
  have hi : Disjoint (middle a g h k)
      (products (tip P a h) ∪ products (flank P a g h k)) :=
    sdiff_disjoint.mono_right (union_subset_union ha hb)
  rw [←prod_card,ends_formula c,card_union_of_disjoint hi,mid_count c.frame,
    card_union_of_disjoint ((end_disjoint c.frame).mono ha hb),add_assoc]

theorem ends_iff (c : Corona.Cut P a g h k) :
    (codes P).card+s=2*P.card ↔
    (products (tip P a h)).card+(products (flank P a g h k)).card+2*Corona.loss P a g h k+s =
      2*(tip P a h).card+h := by
  have hk := c.frame.width
  have he := c.point_count
  have hi : (2*k-3)*h+h=2*((k-1)*h) := by
    rw [←Nat.succ_mul,←mul_assoc,show (2*k-3).succ=2*(k-1) by omega]
  rw [ends_count c]
  omega

end Directions.BandGap.Lift.Drop.Gram
