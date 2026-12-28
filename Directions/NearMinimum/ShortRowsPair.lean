module

public import Directions.NearMinimum.TriangleGap

/-!
# Pairwise matching when observation loss is bounded
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}

structure Narrow (P : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri) (s : ℕ) : Prop extends Config P I T where
  small : (colors P I T).card+3 ≤ P.card+s
  large : 2*s+4 < P.card

def coincide (P : Finset ℂ) (a b : Tri) :=
  (P \ a.pts).filter (fun p => ink a p ∈ base P b)

theorem reaches (hp : p ∈ coincide P a b) :
    p ∈ P ∧ p ∉ a.pts ∧ ∃ q ∈ P, q ∉ b.pts ∧ ink a p=ink b q := by
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨q,hq,h⟩ := mem_image.mp he
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  obtain ⟨hq,hm⟩ := mem_sdiff.mp hq
  exact ⟨hp,hn,q,hq,hm,h.symm⟩

theorem hit (hp : p ∈ P) (hn : p ∉ a.pts) (hq : q ∈ P) (hm : q ∉ b.pts)
    (h : ink a p=ink b q) : p ∈ coincide P a b :=
  mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp,hn⟩,mem_image.mpr ⟨q,mem_sdiff.mpr ⟨hq,hm⟩,h.symm⟩⟩

theorem pair_sub (i : ℕ) (hi : i ∈ I) : base P (T i) ⊆ colors P I T := by
  intro w hw
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  exact in_colors hi hp hn

theorem coincidence (P : Finset ℂ) (a b : Tri) :
    (coincide P a b).image (ink a)=base P a ∩ base P b := by
  ext w
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact mem_inter.mpr ⟨mem_image_of_mem _ hp,he⟩
  intro h
  obtain ⟨ha,hb⟩ := mem_inter.mp h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hp,hb⟩)

namespace Config
variable (cfg : Config P I T)
include cfg

theorem base_card (hi : i ∈ I) : (base P (T i)).card+3=P.card := by
  have ha := cfg.proper i hi
  have hf : Set.InjOn (ink (T i)) ↑(P \ (T i).pts) := by
    intro x hx y hy hh
    obtain ⟨hx,h₁⟩ := mem_sdiff.mp hx
    obtain ⟨hy,h₂⟩ := mem_sdiff.mp hy
    exact rays_inj cfg.gen ha hx hy h₁ h₂ ((ink_eq h₁ h₂).mpr hh)
  rw [base,card_image_of_injOn hf,←Tri.card ha]
  exact card_sdiff_add_card_eq_card (Tri.mem ha)

end Config
namespace Narrow
variable (c₀ : Narrow P I T s)
include c₀

theorem allowance (hi : i ∈ I) :
    (colors P I T \ base P (T i)).card ≤ s := by
  have h₁ := card_sdiff_add_card_eq_card (pair_sub (T:=T) (P:=P) i hi)
  have h₂ := c₀.base_card hi
  have h₃ := c₀.small
  omega

theorem many (hi : i ∈ I) (hj : j ∈ I) :
    P.card ≤ (coincide P (T i) (T j)).card+s+3 := by
  have h₁ := c₀.allowance hj
  have h₂ := c₀.base_card hi
  have h₃ := card_sdiff_add_card_inter (base P (T i)) (base P (T j))
  have h₄ := (card_le_card (sdiff_subset_sdiff (pair_sub i hi)
    (Subset.refl (base P (T j))))).trans h₁
  rw [←coincidence] at h₃
  have h₅ := card_image_le (f:=ink (T i)) (s:=coincide P (T i) (T j))
  omega

end Narrow

end CompleteViews

end Directions
