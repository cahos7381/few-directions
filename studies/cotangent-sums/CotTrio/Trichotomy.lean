/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.MixShape

/-!
# One distinguished mixed line from every six endpoints
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cotangent
open Chord Polar

variable {p x y z w t u v : ℂ} {V : Finset ℂ} {m h n j : ℕ}

namespace Witt
open Reduction
variable {κ : Type} [Field κ] [CharP κ 2] {ρ : Integers →+* κ}
variable {σ : ℂ ≃+* ℂ}
variable {a b c d e f s r q U T J P : κ}

def template (s b : κ) : Prop :=
  (b^2+b=s+1 ∧ (s^3+s+1=0 ∨ s^4+s+1=0)) ∨
  (pent s=0 ∧ (b=s^4+s+1 ∨ b=s^4+s))

namespace Pencil
variable (o : Pencil ρ σ p m)

theorem pos_excludes (hu : u∈o.part 1 1) (ht : o.v u*o.v (partner p u)=P) :
    invariant o.s P≠0 := by
  have h₁ := (mem_cell.mp hu).1
  have h₂ := (o.involution u h₁).1
  have hk := o.sum _ h₁
  unfold invariant
  rw [←ht]
  refine mul_ne_zero (mul_ne_zero (o.nonzero _ h₁) (o.nonzero _ h₂)) ?_
  have hm := mul_ne_zero (sub_ne_zero.mpr (o.avoid _ h₁)) (sub_ne_zero.mpr (o.avoid _ h₂))
  grind

theorem neg_unique (hu : u∈o.part (-1) (-1)) : (o.part (-1) 1).card≤1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨t,_,h⟩ := o.common hx
  have hv := o.reflect hu hx (h _ hx).1
  have h₁ := (mem_cell.mp hx).1
  have h₂ := (mem_cell.mp hy).1
  exact o.inj h₁ h₂ (negative_coincidence o.s_ne o.s_one
    (o.nonzero _ h₁) (o.avoid _ h₁) (o.nonzero _ h₂) (o.avoid _ h₂)
    (h _ hx).1 (h _ hy).1 ((o.cross hx).change.unique hv)
    ((o.cross hy).change.unique hv) ((o.cross_third hx).unique (o.cross_third hy)))

theorem both_template (hu : u∈o.part 1 1) (hv : v∈o.part (-1) (-1))
    (hx : x∈o.part (-1) 1) : template o.s (o.v x) := by
  obtain ⟨t,ht,h⟩ := o.common hx
  have hd := o.first_second hu
  have hd' := o.first_third hu
  rw [ht _ hu] at hd hd'
  have he := o.reflect hv hx (h _ hx).1
  have ht' : o.v v*o.v (partner p v)=t+o.s^2*(o.s+1) := by
    have hk := (o.second hv).unique (o.first hu)
    rw [ht _ hu] at hk
    apply mul_left_cancel₀ o.s_one
    grind
  have hf := o.second_third hv
  rw [ht'] at hf
  have hz := both_zero o.s_ne o.s_one (o.pos_excludes hu (ht _ hu)) (h _ hx).1
    ((o.cross hx).change.unique hd) (signs_test o.s_one (hd.unique he))
    (hd'.unique hf) (hd'.unique (o.cross_third hx))
  exact Or.inl (hz.imp_right Or.inr)

theorem pos_template (hu : u∈o.part 1 1) (hn : 1<(o.part (-1) 1).card) :
    ∃ x∈o.part (-1) 1, template o.s (o.v x) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hn
  obtain ⟨t,ht,h⟩ := o.common hx
  have hd := o.first_second hu
  rw [ht _ hu] at hd
  obtain ⟨he,hf⟩ := positive_zero o.s_ne o.s_one (o.pos_excludes hu (ht _ hu))
    (h _ hx).1 (h _ hy).1 ((o.cross hx).change.unique hd) ((o.cross hy).change.unique hd)
    (fun e => hxy (o.inj (mem_cell.mp hx).1 (mem_cell.mp hy).1 e))
  rcases he with he|he
  · exact ⟨x,hx,Or.inl ⟨he,Or.inl hf⟩⟩
  exact ⟨y,hy,Or.inl ⟨he,Or.inl hf⟩⟩

theorem mix_template (hn : 2<(o.part (-1) 1).card) :
    ∃ x∈o.part (-1) 1, template o.s (o.v x) := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hn
  obtain ⟨t,_,h⟩ := o.common hx
  have hi {x y : ℂ} (hx : x∈o.part (-1) 1) (hy : y∈o.part (-1) 1) (hne : x≠y) : o.v x≠o.v y :=
    fun e => hne (o.inj (mem_cell.mp hx).1 (mem_cell.mp hy).1 e)
  have h₁ := hi hx hy hxy
  have h₂ := hi hx hz hxz
  have h₃ := hi hy hz hyz
  have hu := exclude_three h₁ h₂ h₃ ((h x hx).1.trans (h y hy).1.symm)
    ((h x hx).1.trans (h z hz).1.symm) (h y hy).2.symm (h z hz).2.symm
  have hr {x} (hx : x∈o.part (-1) 1) := o.nonzero x (mem_cell.mp hx).1
  have hv {x} (hx : x∈o.part (-1) 1) := o.avoid x (mem_cell.mp hx).1
  have hp := forced_pent o.s_ne o.s_one (hr hx) (hv hx) (hr hy) (hv hy) h₁
    (h _ hx).1 (h _ hy).1 hu ((o.cross_third hx).unique (o.cross_third hy))
  obtain ⟨d,hd,he⟩ : ∃ d : κ, (d=0 ∨ d=1) ∧ ∀ w∈o.part (-1) 1,
      theta o.s (o.v w+d)=0 := by
    rcases hu with ht|ht
    · refine ⟨0,Or.inl rfl,fun w hw => ?_⟩
      rw [add_zero]
      exact ((zero_either (h _ hw).1 (hr hw) (hv hw) (.inl ht)).resolve_right
        (fun h' => o.s_one (h'.1.symm.trans ht))).2
    refine ⟨1,Or.inr rfl,fun w hw => ?_⟩
    exact ((zero_either (h _ hw).1 (hr hw) (hv hw) (.inr ht)).resolve_left
      (fun h' => o.s_one (by rw [h'.1,zero_add] at ht;exact ht))).2
  have hm {w} (he : o.v w+d=o.s^4+o.s+1) : template o.s (o.v w) := by
    refine Or.inr ⟨hp,?_⟩
    rcases hd with rfl|rfl
    · exact Or.inl (by rwa [add_zero] at he)
    exact Or.inr (add_right_cancel he)
  rcases theta_root hp (he _ hx) (he _ hy) (he _ hz)
      (mt add_right_cancel h₁) (mt add_right_cancel h₂) (mt add_right_cancel h₃) with h|h|h
  · exact ⟨x,hx,hm h⟩
  · exact ⟨y,hy,hm h⟩
  exact ⟨z,hz,hm h⟩

theorem trichotomy (hc : 6≤o.U.card) :
    ∃ x∈o.part (-1) 1, template o.s (o.v x) := by
  have h := o.bounds
  have hi := o.split
  have hj := o.symm 1 (-1)
  by_cases h₂ : 0<(o.part (-1) (-1)).card
  · obtain ⟨v,hv⟩ := card_pos.mp h₂
    have := o.neg_unique hv
    obtain ⟨u,hu⟩ := card_pos.mp (show 0<(o.part 1 1).card by omega)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<(o.part (-1) 1).card by omega)
    exact ⟨x,hx,o.both_template hu hv hx⟩
  by_cases h₁ : 0<(o.part 1 1).card
  · obtain ⟨u,hu⟩ := card_pos.mp h₁
    exact o.pos_template hu (by omega)
  exact o.mix_template (by omega)

end Pencil

end Witt

end Cotangent

