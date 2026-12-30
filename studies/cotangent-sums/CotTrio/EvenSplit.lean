/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.Mixed

/-!
# The three sign pairs forced at a genuine even step
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cotangent
open Chord Polar

variable {p x y z w t u v : ℂ} {V : Finset ℂ} {m h n j : ℕ}

namespace EvenStep
variable {a b c d e f A B C T Z : ℂ}

structure Six (p : ℂ) (m : ℕ) where
  U : Finset ℂ
  A : ℂ
  B : ℂ
  many : 6 ≤ U.card
  even : Even m
  order : 0 < 2*m
  roots : U ⊆ Cotangent.roots (2*m)
  away : ∀ x∈U, x≠1
  paired : ∀ x∈U, partner p x∈U ∧ partner p (partner p x)=x
  fixed : ∀ x∈U, partner p x≠x
  diameter : ∀ x∈U, partner p x≠ -x
  a_ne : A≠0
  b_ne : B≠0
  sum : ∀ x∈U, value (partner p x)+value x=A
  moved : ∀ x∈U, value ((partner p x)^m * partner p x)+value (x^m*x)=B

namespace Six
variable (o : Six p m)

def neg := o.U.filter fun v => v^m= -1 ∧ (partner p v)^m= -1
def mix := o.U.filter fun y => y^m= -1 ∧ (partner p y)^m=1

include o in
theorem odd_ne {x : ℂ} (hx : x^m= -1) : x≠ -1 := by
  intro h
  rw [h,o.even.neg_pow,one_pow] at hx
  norm_num at hx

theorem neg_moved (hv : v∈o.neg) : value (-v)+value (-(partner p v))=o.B := by
  obtain ⟨hv,h₁,h₂⟩ := mem_filter.mp hv
  have h := o.moved _ hv
  rw [h₁,h₂,neg_one_mul,neg_one_mul,add_comm] at h
  exact h

theorem neg_prod (hv : v∈o.neg) : o.B*(value v*value (partner p v))=o.A := by
  obtain ⟨h,h₁,h₂⟩ := mem_filter.mp hv
  exact neg_product ((add_comm _ _).trans (o.sum _ h)) (o.neg_moved hv) (o.away _ h)
    (o.odd_ne h₁) (o.away _ (o.paired _ h).1) (o.odd_ne h₂)

theorem mix_moved (hy : y∈o.mix) : value (partner p y)+value (-y)=o.B := by
  obtain ⟨hy,h₁,h₂⟩ := mem_filter.mp hy
  have h := o.moved _ hy
  rwa [h₁,h₂,neg_one_mul,one_mul] at h

theorem neg_small : o.neg.card≤2 := by
  by_cases he : o.neg.Nonempty
  · obtain ⟨x,hx⟩ := he
    have hi : o.neg⊆{x,partner p x} := by
      intro y hy
      have hx' := (mem_filter.mp hx).1
      have hy' := (mem_filter.mp hy).1
      have hs := (o.sum _ hx').trans (o.sum _ hy').symm
      have hp := mul_left_cancel₀ o.b_ne ((o.neg_prod hx).trans (o.neg_prod hy).symm)
      have hh : (value y-value x)*(value y-value (partner p x))=0 := by
        linear_combination hp-value y*hs
      rw [mem_insert,mem_singleton]
      exact (mul_eq_zero.mp hh).imp (fun h => inject (o.away _ hy') (o.away _ hx') (sub_eq_zero.mp h))
        (fun h => inject (o.away _ hy') (o.away _ (o.paired _ hx').1) (sub_eq_zero.mp h))
    exact (card_le_card hi).trans card_le_two
  rw [not_nonempty_iff_eq_empty.mp he,card_empty]
  omega

theorem mix_prod (hx : x∈o.mix) (hy : y∈o.mix) (hn : x≠y) :
    value x*value y= -1 := by
  obtain ⟨hx',ha,_⟩ := mem_filter.mp hx
  obtain ⟨hy',hb,_⟩ := mem_filter.mp hy
  exact (mixed_negatives (o.sum _ hx') (o.sum _ hy') (o.mix_moved hx) (o.mix_moved hy)
    (negative (o.away _ hx') (o.odd_ne ha)) (negative (o.away _ hy') (o.odd_ne hb))
    (mt (inject (o.away _ hx') (o.away _ hy')) hn)).1

theorem mix_small : o.mix.card≤2 := by
  by_contra! h
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp h
  have h₁ := o.mix_prod hx hy hxy
  have h₂ := o.mix_prod hx hz hxz
  have h₀ : value x≠0 := by intro e;rw [e] at h₁;norm_num at h₁
  exact hyz (inject (o.away _ (mem_filter.mp hy).1) (o.away _ (mem_filter.mp hz).1)
    (mul_left_cancel₀ h₀ (h₁.trans h₂.symm)))

theorem no_equal (hy : y∈o.U) (hy' : y^m= -1) : o.A≠o.B := by
  intro h
  have hy₀ := (o.paired _ hy).1
  rcases half_sign (show 0<m by have := o.order;omega) (o.roots hy₀) with hv|hv
  · have ht := o.mix_moved (mem_filter.mpr ⟨hy,hy',hv⟩)
    rw [←h,←o.sum _ hy] at ht
    exact sign_change (o.away _ hy) (o.odd_ne hy') (unit_ne (roots_unit o.order (o.roots hy)))
      (add_left_cancel ht)
  have ht := o.neg_prod (mem_filter.mpr ⟨hy,hy',hv⟩)
  rw [h] at ht
  exact o.diameter _ hy (antipodal (o.away _ hy) (o.away _ hy₀)
    (mul_left_cancel₀ o.b_ne (ht.trans (mul_one _).symm)))

theorem split (hne : o.A≠o.B) : o.neg.Nonempty ∧ 1<o.mix.card := by
  have hr := o.order
  have hc : o.U⊆o.neg∪o.mix∪o.mix.image (partner p) := by
    intro x hx
    obtain ⟨hy,hi⟩ := o.paired _ hx
    rcases half_sign (show 0<m by omega) (o.roots hx) with h₁|h₁ <;>
      rcases half_sign (show 0<m by omega) (o.roots hy) with h₂|h₂
    · have ht := o.moved _ hx
      rw [h₁,h₂,one_mul,one_mul,o.sum _ hx] at ht
      exact (hne ht).elim
    · exact mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨hy,h₂,by rwa [hi]⟩,hi⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,h₁,h₂⟩))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,h₁,h₂⟩))
  have h := (card_le_card hc).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) card_image_le))
  have := o.many
  have := o.neg_small
  have := o.mix_small
  exact ⟨card_pos.mp (by omega),by omega⟩

end Six

end EvenStep

end Cotangent
