/-
Few Directions Project. Apache-2.0.
-/
module

public import Addenda.Asymptotics.ClockPattern

/-!
# Collision estimates with exact velocities and rounded positions

A fixed velocity ratio and a bounded discrepancy in position already
force additive energy after rounding positions to integers. All velocity
coordinates remain exact. The coefficients can be arbitrary real numbers.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.ClockPattern

open Dilations

variable {P : Finset ℂ} {A : Finset (ℂ × ℂ)} {f g h : ℂ → ℂ} {L B C : ℕ}

def delta (f : ℂ → ℂ) (z : ℂ × ℂ) := f z.1 - f z.2

theorem mix_difference (P : Finset ℂ) (f g : ℂ → ℂ) :
    energy (P ×ˢ P) (fun z => f z.1+g z.2) ≤ mixed (P ×ˢ P) (delta f) (delta g) := by
  let swap := fun t : (ℂ × ℂ) × (ℂ × ℂ) => ((t.1.1,t.2.1),(t.2.2,t.1.2))
  apply card_le_card_of_injOn swap
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ h
    obtain ⟨hab,hcd,he⟩ := eq_mem.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha,hc⟩,mem_product.mpr ⟨hd,hb⟩⟩,?_⟩
    change f a - f c = g d - g b
    rw [sub_eq_sub_iff_add_eq_add,add_comm (g d)]
    exact he
  intro x _ y _ he
  simp only [swap,Prod.mk.injEq] at he
  exact Prod.ext (Prod.ext he.1.1 he.2.2) (Prod.ext he.1.2 he.2.1)

theorem mixed_difference_le (P : Finset ℂ) (f g : ℂ → ℂ)
    (hf : energy (P ×ˢ P) (delta f) ≤ C)
    (hg : energy (P ×ˢ P) (delta g) ≤ C) :
    energy (P ×ˢ P) (fun z => f z.1+g z.2) ≤ C := by
  apply (mix_difference P f g).trans
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  exact (mixed_sq _ _ _).trans (by rw [sq]; exact Nat.mul_le_mul hf hg)

theorem mapped_difference (hh : Set.InjOn h ↑P) :
    energy (P ×ˢ P) (delta h) ≤ additive (P.image h) := by
  let swap := fun t : (ℂ × ℂ) × (ℂ × ℂ) => ((h t.1.1,h t.2.2),(h t.2.1,h t.1.2))
  apply card_le_card_of_injOn swap
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hq
    obtain ⟨hab,hcd,he⟩ := eq_mem.mp hq
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    exact eq_mem.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hd⟩,
      mem_product.mpr ⟨mem_image_of_mem _ hc,mem_image_of_mem _ hb⟩,
      sub_eq_sub_iff_add_eq_add.mp he⟩
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hx ⟨⟨e,i⟩,⟨j,k⟩⟩ hy he
  change ((a,b),(c,d)) ∈ equal (P ×ˢ P) (delta h) at hx
  change ((e,i),(j,k)) ∈ equal (P ×ˢ P) (delta h) at hy
  simp only [eq_mem,mem_product] at hx hy
  simp only [swap,Prod.mk.injEq] at he
  exact Prod.ext (Prod.ext (hh hx.1.1 hy.1.1 he.1.1) (hh hx.1.2 hy.1.2 he.2.2))
    (Prod.ext (hh hx.2.1.1 hy.2.1.1 he.2.1) (hh hx.2.1.2 hy.2.1.2 he.1.2))

theorem shifted_difference (hh : Set.InjOn h ↑P) (z : ℂ) :
    mixed (P ×ˢ P) (delta h) (fun y => delta h y + z) ≤ additive (P.image h) := by
  have he : energy (P ×ˢ P) (fun y => delta h y + z) ≤ energy (P ×ˢ P) (delta h) :=
    energy_mono fun _ _ _ _ e => add_right_cancel e
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  exact (mixed_sq _ _ _).trans (by
    rw [sq]
    exact Nat.mul_le_mul (mapped_difference hh) (he.trans (mapped_difference hh)))

theorem few_deltas (hh : Set.InjOn h ↑P) (U : Finset ℂ)
    (hd : ∀ x y : ℂ × ℂ, delta f x = delta f y → delta h x - delta h y ∈ U) :
    energy (P ×ˢ P) (delta f) ≤ U.card * additive (P.image h) := by
  let R (z : ℂ) := ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun p => delta h p.1 = delta h p.2 + z
  have hs : equal (P ×ˢ P) (delta f) ⊆ U.biUnion R := by
    rintro ⟨x,y⟩ he
    obtain ⟨hx,hy,he⟩ := eq_mem.mp he
    refine mem_biUnion.mpr ⟨_,hd _ _ he,mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,?_⟩⟩
    exact (add_sub_cancel ..).symm
  apply ((card_le_card hs).trans card_biUnion_le).trans
  exact sum_le_card_nsmul _ _ _ fun z _ => shifted_difference hh z

def snap (x : ℂ) : ℂ := ⟨x.re,(⌊x.im⌋:ℝ)⟩

def scale (a : ℝ) (x : ℂ) : ℂ := ⟨a*x.re,(⌊a*x.im⌋:ℝ)⟩

def strip (L : ℕ) := (Icc (-(L:ℤ)) L).image (fun i : ℤ => (⟨0,(i:ℝ)⟩ : ℂ))

theorem strip_bound (L : ℕ) : (strip L).card ≤ 2*L+1 := by
  apply card_image_le.trans
  rw [Int.card_Icc]
  omega

theorem strip_mem {z : ℂ} (hr : z.re = 0) (hz : ∃ n : ℤ, z.im = (n:ℝ))
    (hb : |z.im| ≤ L) : z ∈ strip L := by
  obtain ⟨n,hn⟩ := hz
  rw [hn,abs_le] at hb
  refine mem_image.mpr ⟨n,mem_Icc.mpr ?_,Complex.ext hr.symm hn.symm⟩
  exact_mod_cast hb

theorem snap_injective (hx : Set.InjOn Complex.re ↑P) : Set.InjOn snap ↑P :=
  fun _ ha _ hb e => hx ha hb (by have he := congrArg Complex.re e; exact he)

theorem floor_four {x y z w : ℝ} :
    |((⌊x⌋:ℝ)-⌊y⌋)-((⌊z⌋:ℝ)-⌊w⌋) - ((x-y)-(z-w))| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le x,Int.floor_le y,Int.floor_le z,Int.floor_le w,
    Int.lt_floor_add_one x,Int.lt_floor_add_one y,Int.lt_floor_add_one z,Int.lt_floor_add_one w]

theorem scale_error {a : ℝ} (ha : a ≠ 0) (hL : 2 ≤ (L:ℝ)*|a|)
    (x y : ℂ × ℂ) (he : delta (scale a) x = delta (scale a) y) :
    delta snap x - delta snap y ∈ strip (L+2) := by
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp only [delta,scale,Complex.sub_re,Complex.sub_im] at hr hi
  apply strip_mem
  · simp only [delta,snap,Complex.sub_re]
    rw [sub_eq_zero]
    exact mul_left_cancel₀ ha (by simpa only [mul_sub] using hr)
  · refine ⟨(⌊x.1.im⌋-⌊x.2.im⌋)-(⌊y.1.im⌋-⌊y.2.im⌋),?_⟩
    simp only [delta,snap,Complex.sub_im,Int.cast_sub]
  simp only [delta,snap,Complex.sub_im]
  let r := (x.1.im-x.2.im)-(y.1.im-y.2.im)
  have hg : |r| ≤ L := by
    apply le_of_mul_le_mul_right _ (abs_pos.mpr ha)
    have hu := floor_four (x:=a*x.1.im) (y:=a*x.2.im) (z:=a*y.1.im) (w:=a*y.2.im)
    rw [hi,sub_self,zero_sub,abs_neg,← mul_sub,← mul_sub,← mul_sub,abs_mul,mul_comm] at hu
    exact hu.trans hL
  have hv := floor_four (x:=x.1.im) (y:=x.2.im) (z:=y.1.im) (w:=y.2.im)
  rw [abs_le] at hg hv ⊢
  unfold r at hg
  push_cast
  constructor <;> linarith

theorem scale_energy (hx : Set.InjOn Complex.re ↑P) {a : ℝ} (ha : a ≠ 0)
    (hL : 2 ≤ (L:ℝ)*|a|) :
    energy (P ×ˢ P) (delta (scale a)) ≤ (2*(L+2)+1) * additive (P.image snap) :=
  (few_deltas (snap_injective hx) _ (scale_error ha hL)).trans
    (Nat.mul_le_mul_right _ (strip_bound _))

theorem scale_near {x y z : ℂ} {a b : ℝ} (hr : a*x.re+b*y.re=z.re)
    (hi : |a*x.im+b*y.im-z.im| ≤ B) :
    scale a x + scale b y - snap z ∈ strip (B+2) := by
  apply strip_mem
  · simp only [scale,snap,Complex.sub_re,Complex.add_re,hr,sub_self]
  · refine ⟨⌊a*x.im⌋+⌊b*y.im⌋-⌊z.im⌋,?_⟩
    simp only [scale,snap,Complex.sub_im,Complex.add_im,Int.cast_sub,Int.cast_add]
  simp only [scale,snap,Complex.sub_im,Complex.add_im]
  rw [abs_le] at hi ⊢
  push_cast
  constructor <;> linarith [Int.floor_le (a*x.im),Int.floor_le (b*y.im),Int.floor_le z.im,
    Int.lt_floor_add_one (a*x.im),Int.lt_floor_add_one (b*y.im),Int.lt_floor_add_one z.im]

theorem near_pairs (hx : Set.InjOn Complex.re ↑P) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hLa : 2 ≤ (L:ℝ)*|a|) (hLb : 2 ≤ (L:ℝ)*|b|)
    (hs : A ⊆ P ×ˢ P) (he : ∀ q ∈ A, ∃ z ∈ P,
      a*q.1.re+b*q.2.re=z.re ∧ |a*q.1.im+b*q.2.im-z.im| ≤ B) :
    A.card^2 ≤ ((2*(B+2)+1)*P.card)*((2*(L+2)+1)*additive (P.image snap)) := by
  let H := fun q : ℂ × ℂ => scale a q.1 + scale b q.2
  let U := strip (B+2)
  have him : A.image H ⊆ (U ×ˢ P).image (fun z => z.1 + snap z.2) := by
    intro d hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    obtain ⟨z,hz,hr,hi⟩ := he q hq
    exact mem_image.mpr ⟨(_,z),mem_product.mpr ⟨scale_near hr hi,hz⟩,sub_add_cancel ..⟩
  have hcard : (A.image H).card ≤ (2*(B+2)+1)*P.card :=
    ((card_le_card him).trans card_image_le).trans
      (by rw [card_product]; exact Nat.mul_le_mul_right _ (strip_bound _))
  exact (image_bound A H).trans (Nat.mul_le_mul hcard ((energy_sub hs H).trans
    (mixed_difference_le P _ _ (scale_energy hx ha hLa) (scale_energy hx hb hLb))))

end Directions.ClockPattern
