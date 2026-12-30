/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.CotEight

/-!
# At most three secants in the unique-tangent, no-antipode case
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Cotangent

open Chord Polar
variable {p x y z w t u v a b c : ℂ} {V : Finset ℂ} {m h n j : ℕ}

namespace Witt
open Reduction
variable {κ : Type} [Field κ] [CharP κ 2] {ρ : Integers →+* κ}
variable {σ : ℂ ≃+* ℂ}
variable {a₀ b₀ c₀ d₁ e₀ v₀ w₀ s₀ t₀ : κ}

namespace Pencil
variable (o : Pencil ρ σ p m)

theorem first_second (hx : x∈o.part 1 1) :
    Red ρ (delta σ (delta σ o.D)) (diag o.s (o.v x*o.v (partner p x))) := by
  obtain ⟨hx,h₁,h₂⟩ := mem_cell.mp hx
  have hy := (o.involution x hx).1
  have he := diagonal_second_pos (o.reduced _ hx) (o.reduced _ hy) (o.pos _ hx h₁) (o.pos _ hy h₂)
  rwa [o.sum _ hx,o.scalar _ hx] at he

theorem second_second (hx : x∈o.part (-1) (-1)) :
    Red ρ (delta σ (delta σ o.D)) (mirror o.s (reset o.s (o.v x*o.v (partner p x)))) := by
  obtain ⟨hx,h₁,h₂⟩ := mem_cell.mp hx
  have hy := (o.involution x hx).1
  have he := diagonal_second_neg (o.reduced _ hx) (o.reduced _ hy) (o.neg _ hx h₁) (o.neg _ hy h₂)
  rwa [o.sum _ hx,o.scalar _ hx] at he

theorem cross_third (hx : x∈o.part (-1) 1) :
    Red ρ (delta σ (delta σ (delta σ o.D))) (third o.s (o.v x)) := by
  obtain ⟨hx,h₁,h₂⟩ := mem_cell.mp hx
  obtain ⟨hy,he⟩ := o.involution x hx
  have h := mixed_third (o.reduced _ hy) (o.reduced _ hx) (o.pos _ hy h₂) (o.neg _ hx h₁)
  have hs := o.sum _ hy
  have ht := o.scalar _ hy
  rw [he] at hs ht
  rwa [hs,ht] at h

theorem reflect (hz : z∈o.part (-1) (-1)) (hx : x∈o.part (-1) 1)
    (he : quartic o.s (o.v x)=(o.s+1)*t₀) :
    Red ρ (delta σ (delta σ o.D)) (mirror o.s t₀) := by
  have h := (o.second hz).unique (o.cross hx).value
  rw [he] at h
  have hd : reset o.s (o.v z*o.v (partner p z))=t₀ := by
    apply mul_left_cancel₀ o.s_one
    unfold reset
    grind
  rw [←hd]
  exact o.second_second hz

theorem both_diag (hu : u∈o.part 1 1) (hv : v∈o.part (-1) (-1)) :
    (o.part (-1) 1).card≤1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨t,ht,h⟩ := o.common hx
  have hd := o.first_second hu
  rw [ht _ hu] at hd
  have he := o.reflect hv hx (h _ hx).1
  have hn : invariant o.s t≠0 := by
    have h₁ := (mem_cell.mp hu).1
    have h₂ := (o.involution u h₁).1
    have hk := o.sum _ h₁
    unfold invariant
    rw [←ht _ hu]
    refine mul_ne_zero (mul_ne_zero (o.nonzero _ h₁) (o.nonzero _ h₂)) ?_
    have hm := mul_ne_zero (sub_ne_zero.mpr (o.avoid _ h₁)) (sub_ne_zero.mpr (o.avoid _ h₂))
    grind
  exact o.inj (mem_cell.mp hx).1 (mem_cell.mp hy).1
    (single_mixed o.s_ne o.s_one (signs_test o.s_one (hd.unique he)) hn
      (h _ hx).1 (h _ hy).1 ((o.cross hx).change.unique hd) ((o.cross hy).change.unique hd))

theorem negative_only (hu : u∈o.part (-1) (-1)) : (o.part (-1) 1).card≤2 := by
  by_contra! hn
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hn
  obtain ⟨t,_,h⟩ := o.common hx
  have hi {x y : ℂ} (hx : x∈o.part (-1) 1) (hy : y∈o.part (-1) 1) (hne : x≠y) : o.v x≠o.v y :=
    fun e => hne (o.inj (mem_cell.mp hx).1 (mem_cell.mp hy).1 e)
  have he := exclude_three (hi hx hy hxy) (hi hx hz hxz) (hi hy hz hyz)
    ((h x hx).1.trans (h y hy).1.symm) ((h x hx).1.trans (h z hz).1.symm)
    (h y hy).2.symm (h z hz).2.symm
  have hv := o.reflect hu hx (h _ hx).1
  have h₁ := (mem_cell.mp hx).1
  have h₂ := (mem_cell.mp hy).1
  exact hi hx hy hxy (third_exclusion o.s_ne o.s_one he (o.nonzero _ h₁) (o.avoid _ h₁)
    (o.nonzero _ h₂) (o.avoid _ h₂) (h _ hx).1 (h _ hy).1 ((o.cross hx).change.unique hv)
    ((o.cross_third hx).unique (o.cross_third hy)))

theorem strict : o.U.card≤6 := by
  have := o.bounds
  have := o.split
  have := o.symm 1 (-1)
  by_cases hc : 2<(o.part (-1) 1).card
  · have := o.triple hc
    by_cases hn : 0<(o.part (-1) (-1)).card
    · obtain ⟨x,hx⟩ := card_pos.mp hn
      exact (hc.not_ge (o.negative_only hx)).elim
    omega
  by_cases hp : 0<(o.part 1 1).card
  · by_cases hn : 0<(o.part (-1) (-1)).card
    · obtain ⟨x,hx⟩ := card_pos.mp hp
      obtain ⟨y,hy⟩ := card_pos.mp hn
      have := o.both_diag hx hy
      omega
    omega
  omega

end Pencil

end Witt

end Cotangent
