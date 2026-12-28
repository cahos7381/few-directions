module

public import Directions.Reduction.Trace27Rays

/-!
# Countable rational masks form a product-stable determining system
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

structure MaskBasis (α : Type*) [MeasurableSpace α] [TopologicalSpace α] where
  sets : Set (Set α)
  full : univ ∈ sets
  meas : ∀ X ∈ sets, MeasurableSet X
  meet : ∀ X ∈ sets, ∀ Y ∈ sets, X ∩ Y ∈ sets
  cover : ∀ x : α, ∀ U ∈ 𝓝 x, ∃ A ∈ sets, x ∈ A ∧ A ⊆ U
  small : sets.Countable

theorem Horizon.inter {X Y : Set ℝ} (hx : Horizon X) (hy : Horizon Y) : Horizon (X ∩ Y) := by
  rcases hy with rfl|⟨a,b,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩
  · simpa using hx
  · rw [← Ioi_inter_Iic, ← inter_assoc]
    exact (hx.upper a).lower b
  · exact hx.lower a
  · exact hx.upper a

theorem horizon_countable : {X | Horizon X}.Countable := by
  let f := fun t : ℚ × ℚ => Ioc (t.1:ℝ) (t.2:ℝ)
  let g := fun a : ℚ => Iic (a:ℝ)
  let k := fun a : ℚ => Ioi (a:ℝ)
  apply ((countable_singleton (univ : Set ℝ)).union ((countable_range f).union
    ((countable_range g).union (countable_range k)))).mono
  rintro X (he|⟨a,b,he⟩|⟨a,he⟩|⟨a,he⟩)
  · exact Or.inl he
  · exact Or.inr (Or.inl ⟨(a,b),he.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a,he.symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a,he.symm⟩))

def rationalMasks : MaskBasis ℝ where
  sets := {X | Horizon X}
  full := Or.inl rfl
  meas := fun _ h => Horizon.meas h
  meet := fun _ h _ k => Horizon.inter h k
  cover := by
    intro x U hU
    obtain ⟨u,v,hx,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    obtain ⟨a,ha,hax⟩ := exists_rat_btwn hx.1
    obtain ⟨b,hxb,hb⟩ := exists_rat_btwn hx.2
    exact ⟨Ioc (a:ℝ) b,Or.inr (Or.inl ⟨a,b,rfl⟩),⟨hax,hxb.le⟩,
      fun _ hy => hsub ⟨ha.trans hy.1,hy.2.trans_lt hb⟩⟩
  small := horizon_countable

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace α] [TopologicalSpace β]

def MaskBasis.prod (B : MaskBasis α) (D : MaskBasis β) : MaskBasis (α × β) where
  sets := image2 Set.prod B.sets D.sets
  full := ⟨univ,B.full,univ,D.full,by ext p; exact ⟨fun _ => trivial,fun _ => ⟨trivial,trivial⟩⟩⟩
  meas := by
    rintro _ ⟨X,hx,Y,hy,rfl⟩
    exact (B.meas _ hx).prod (D.meas _ hy)
  meet := by
    rintro _ ⟨X,hx,Y,hy,rfl⟩ _ ⟨U,hu,V,hv,rfl⟩
    exact ⟨_,B.meet _ hx _ hu,_,D.meet _ hy _ hv,prod_inter_prod.symm⟩
  cover := by
    rintro ⟨x,y⟩ U hu
    obtain ⟨V,hv,W,hw,hi⟩ := mem_nhds_prod_iff.mp hu
    obtain ⟨A,ha,hx,ha'⟩ := B.cover x V hv
    obtain ⟨C,hc,hy,hc'⟩ := D.cover y W hw
    exact ⟨A ×ˢ C,⟨A,ha,C,hc,rfl⟩,⟨hx,hy⟩,
      fun _ h => hi ⟨ha' h.1,hc' h.2⟩⟩
  small := B.small.image2 D.small _

end Trace
end Directions
