module

public import Directions.Reduction.ChargeArc

/-!
# Summing disjoint open arcs, including the wrap-around arc
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Charge

open Occupancy

variable {P V A B D C : Finset ℂ} {o a b c d e x y z u v : ℂ} {w M : ℂ → ℕ}

variable {f : ℂ → ℝ}

def segment (D C : Finset ℂ) (f : ℂ → ℝ) (a b : ℂ) :=
  insideCodes (D \ C) f a b

theorem join_segments (hc : c∈C.erase b)
    (ha : ∀ x∈C, f a ≤ f x) (hmax : ∀ x∈C.erase b, f x ≤ f c) (hcb : f c < f b)
    (D : Finset ℂ) (M : ℂ → ℕ) :
    (∑ k∈segment D (C.erase b) f a c, M k) + (∑ k∈insideCodes D f c b, M k)
      ≤ ∑ k∈segment D C f a b, M k := by
  have hs : segment D (C.erase b) f a c ∪ insideCodes D f c b ⊆ segment D C f a b := by
    intro k hk
    rcases mem_union.mp hk with hk|hk
    · obtain ⟨hk,hl,hr⟩ := mem_filter.mp hk
      obtain ⟨hk,hn⟩ := mem_sdiff.mp hk
      have h : k≠b := ne_of_apply_ne f (hr.trans hcb).ne
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hk,fun h' => hn (mem_erase.mpr ⟨h,h'⟩)⟩,
        hl,hr.trans hcb⟩
    obtain ⟨hk,hl,hr⟩ := mem_filter.mp hk
    have h : k≠b := ne_of_apply_ne f hr.ne
    have hn : k∉C := fun h' => hl.not_ge (hmax k (mem_erase.mpr ⟨h,h'⟩))
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hk,hn⟩,(ha _ (mem_erase.mp hc).2).trans_lt hl,hr⟩
  have hd : Disjoint (segment D (C.erase b) f a c) (insideCodes D f c b) := by
    refine disjoint_left.mpr (fun k hk hk' => ?_)
    exact (mem_filter.mp hk).2.2.not_gt (mem_filter.mp hk').2.1
  rw [← sum_union hd]
  exact sum_le_sum_of_subset hs

theorem chain
    (hi : Set.InjOn f (C : Set ℂ))
    (hin : ∀ x∈C, ∀ y∈C, f x < f y →
      w x + w y ≤ 2*(∑ k∈insideCodes D f x y, M k))
    (ha : a∈C) (hb : b∈C)
    (hmin : ∀ x∈C, f a ≤ f x) (hmax : ∀ x∈C, f x ≤ f b) :
    2*(∑ x∈C, w x) ≤ 2*(∑ k∈segment D C f a b, M k) + w a + w b := by
  induction C using Finset.strongInductionOn generalizing b with
  | _ C ih =>
    by_cases he : a=b
    · subst b
      have hC : C = {a} := by
        refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.mpr ha)
        exact mem_singleton.mpr (hi hx ha (le_antisymm (hmax x hx) (hmin x hx)))
      rw [hC,sum_singleton]
      omega
    have ha' := mem_erase.mpr ⟨he,ha⟩
    obtain ⟨c,hc,hcmax⟩ := exists_max_image _ f ⟨a,ha'⟩
    have hc' := (mem_erase.mp hc).2
    have hcb : f c < f b := lt_of_le_of_ne (hmax _ hc')
      (fun h => (mem_erase.mp hc).1 (hi hc' hb h))
    have hp := ih (C.erase b) (erase_ssubset hb)
      (hi.mono (coe_subset.mpr (erase_subset ..)))
      (fun x hx y hy => hin x (mem_erase.mp hx).2 y (mem_erase.mp hy).2)
      ha' hc (fun x hx => hmin x (mem_erase.mp hx).2) hcmax
    have hq := hin c hc' b hb hcb
    have hr := join_segments hc hmin hcmax hcb D M
    have hh := sum_erase_add C w hb
    omega

theorem cyclic_sum (hn : 2 ≤ C.card) (hi : Set.InjOn f (C : Set ℂ))
    (hin : ∀ x∈C, ∀ y∈C, f x < f y →
      w x + w y ≤ 2*(∑ k∈insideCodes D f x y, M k))
    (hout : ∀ x∈C, ∀ y∈C, x ≠ y →
      w x + w y ≤ 2*(∑ k∈outsideCodes D f x y, M k)) :
    (∑ x∈C, w x) ≤ ∑ k∈D \ C, M k := by
  have hh : C.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha,hmin⟩ := exists_min_image C f hh
  obtain ⟨b,hb,hmax⟩ := exists_max_image C f hh
  have hne : a≠b := by
    intro he
    subst b
    have h : C.card ≤ 1 := card_le_one.mpr (fun x hx y hy => hi hx hy
      (le_antisymm ((hmax x hx).trans (hmin y hy)) ((hmax y hy).trans (hmin x hx))))
    omega
  have hsub : segment D C f a b ∪ outsideCodes D f a b ⊆ D \ C := by
    apply union_subset (filter_subset ..)
    intro k hk
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    refine mem_sdiff.mpr ⟨hk,fun ht => ?_⟩
    exact hk'.elim (hmin k ht).not_gt (hmax k ht).not_gt
  have hdis : Disjoint (segment D C f a b) (outsideCodes D f a b) := by
    refine disjoint_left.mpr (fun k hk hk' => ?_)
    obtain ⟨_,hl,hr⟩ := mem_filter.mp hk
    exact (mem_filter.mp hk').2.elim hl.not_gt hr.not_gt
  have h₁ := chain hi hin ha hb hmin hmax
  have h₂ := hout a ha b hb hne
  have h₃ := sum_le_sum_of_subset (f:=M) hsub
  rw [sum_union hdis] at h₃
  omega

end Charge
end Directions
