module

public import Directions.Conic.SectorRows

/-!
# The two classes without changes of side
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

variable {α β : Type*} {A : Finset α} {B : Finset β} {r : ℕ}
variable {P U V : Finset ℂ} {x y z : ℂ} {i j : ℕ}

def teamR (P : Finset ℂ) (i j : ℕ) :=
  P.filter fun x => ¬ ∃ y ∈ P, meeting P i j y x

def teamL (P : Finset ℂ) (i j : ℕ) :=
  P.filter fun x => ¬ ∃ y ∈ P, meeting P i j x y

def mixed (P : Finset ℂ) (i j : ℕ) :=
  P.filter fun x => x ∉ teamR P i j ∧ x ∉ teamL P i j

theorem teamR_still (hp : Regular P) (i j : ℕ) : still P (teamR P i j) i j := by
  intro x hx y hy hne ht
  obtain ⟨hxp,hxq⟩ := mem_filter.mp hx
  obtain ⟨hyp,hyq⟩ := mem_filter.mp hy
  rcases lt_or_gt_of_ne (hp.re_ne hxp hyp hne) with h|h
  · exact hyq ⟨x,hxp,h,ht⟩
  rw [tick_symm] at ht
  exact hxq ⟨y,hyp,h,ht⟩

theorem teamL_still (hp : Regular P) (i j : ℕ) : still P (teamL P i j) i j := by
  intro x hx y hy hne ht
  obtain ⟨hxp,hxq⟩ := mem_filter.mp hx
  obtain ⟨hyp,hyq⟩ := mem_filter.mp hy
  rcases lt_or_gt_of_ne (hp.re_ne hxp hyp hne) with h|h
  · exact hxq ⟨y,hyp,h,ht⟩
  rw [tick_symm] at ht
  exact hyq ⟨x,hxp,h,ht⟩

def pairs (P : Finset ℂ) :=
  (P ×ˢ P).filter fun z => z.1.re < z.2.re

def active (P : Finset ℂ) (i j : ℕ) :=
  (pairs P).filter fun z => i ≤ tick P z.1 z.2 ∧ tick P z.1 z.2 < j

theorem mem_active {a : ℂ × ℂ} :
    a ∈ active P i j ↔ a.1 ∈ P ∧ a.2 ∈ P ∧ meeting P i j a.1 a.2 := by
  simp only [active,pairs,mem_filter,mem_product,meeting,and_assoc]

def clean (P : Finset ℂ) (i j : ℕ) :=
  (active P i j).filter fun a => a.1 ∈ teamR P i j ∧ a.2 ∈ teamL P i j

theorem clean_card (P : Finset ℂ) (i j : ℕ) :
    (clean P i j).card =
    ∑ x ∈ teamR P i j, ((teamL P i j).filter (meeting P i j x)).card := by
  have hsub : (clean P i j).filter (fun z => z.1 ∈ teamR P i j) = clean P i j := by
    ext a
    exact ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,(mem_filter.mp h).2.1⟩⟩
  conv_lhs => rw [← hsub, ← sum_card_fiberwise_eq_card_filter _ _ Prod.fst]
  apply sum_congr rfl
  intro x hx
  have he : (clean P i j).filter (fun z => z.1 = x) =
      (((teamL P i j).filter (meeting P i j x)).image (fun y => (x,y))) := by
    ext ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨hh,ha⟩ := mem_filter.mp h
      change a = x at ha
      subst a
      obtain ⟨hac,_,hb⟩ := mem_filter.mp hh
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,(mem_active.mp hac).2.2⟩,rfl⟩
    intro h
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨hy',hm⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_active.mpr
      ⟨(mem_filter.mp hx).1,(mem_filter.mp hy').1,hm⟩,hx,hy'⟩,rfl⟩
  rw [he,card_image_of_injective _ (fun a b he => (Prod.mk.inj he).2)]

theorem clean_loss (hp : Regular P) (i j : ℕ) :
    (active P i j).card ≤ (clean P i j).card + (mixed P i j).card * (j-i) := by
  let R := active P i j \ clean P i j
  let q (a : ℂ × ℂ) := if a.1 ∈ teamR P i j then a.2 else a.1
  let t (a : ℂ × ℂ) := tick P a.1 a.2
  have edge (a : ℂ × ℂ) (ha : a ∈ R) :
      q a ∈ mixed P i j ∧ t a ∈ Ico i j ∧
      ∃ b, Edge P (t a) (q a) b ∧
        ((a = (q a,b) ∧ (q a).re < b.re) ∨ (a = (b,q a) ∧ b.re < (q a).re)) := by
    obtain ⟨h,hc⟩ := mem_sdiff.mp ha
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_active.mp h
    have he : Edge P (t a) a.1 a.2 := ⟨h₁,h₂,fun e => h₃.ne (congrArg Complex.re e),rfl⟩
    refine ⟨?_,mem_Ico.mpr h₄,?_⟩
    · by_cases hd : a.1 ∈ teamR P i j
      · rw [show q a = a.2 by simp [q,hd]]
        exact mem_filter.mpr ⟨h₂,fun f => (mem_filter.mp f).2 ⟨a.1,h₁,h₃,h₄⟩,
          fun f => hc (mem_filter.mpr ⟨h,hd,f⟩)⟩
      rw [show q a = a.1 by simp [q,hd]]
      exact mem_filter.mpr ⟨h₁,hd,fun f => (mem_filter.mp f).2 ⟨a.2,h₂,h₃,h₄⟩⟩
    by_cases hd : a.1 ∈ teamR P i j
    · rw [show q a = a.2 by simp [q,hd]]
      exact ⟨a.1,he.flip,Or.inr ⟨rfl,h₃⟩⟩
    rw [show q a = a.1 by simp [q,hd]]
    exact ⟨a.2,he,Or.inl ⟨rfl,h₃⟩⟩
  have hcard : R.card ≤ (mixed P i j ×ˢ Ico i j).card := by
    apply card_le_card_of_injOn (fun a => (q a,t a))
    · intro a ha
      exact mem_product.mpr ⟨(edge a ha).1,(edge a ha).2.1⟩
    intro a ha b hb e
    obtain ⟨hq,ht⟩ := Prod.mk.inj e
    obtain ⟨u,hu,ha'⟩ := (edge a ha).2.2
    obtain ⟨v,hv,hb'⟩ := (edge b hb).2.2
    rw [ht,hq] at hu
    rw [hq] at ha'
    obtain rfl := hp.unique hu hv
    rcases ha' with ⟨e₁,h₁⟩|⟨e₁,h₁⟩ <;> rcases hb' with ⟨e₂,h₂⟩|⟨e₂,h₂⟩
    · exact e₁.trans e₂.symm
    · exact False.elim (h₁.not_ge h₂.le)
    · exact False.elim (h₁.not_ge h₂.le)
    exact e₁.trans e₂.symm
  rw [card_product,Nat.card_Ico] at hcard
  have hs : clean P i j ⊆ active P i j := filter_subset _ _
  have ht : R.card + (clean P i j).card = (active P i j).card := card_sdiff_add_card_eq_card hs
  omega

end Directions.Wiring.Sectors
