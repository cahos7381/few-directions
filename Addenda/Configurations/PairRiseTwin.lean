module

public import Addenda.Configurations.PairRiseArc

/-!
# The three bands give all labels for disjoint arcs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rise

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals


def apart (g c : ℂ) (p q : ℕ) : Prop :=
  ∀ i<p,∀ j<q,g^i≠c*g^j

theorem twin_card (hd : Distinct g N) (hg : g≠0) (hc : c≠0) (hp : p≤N) (hq : q≤N)
    (hs : apart g c p q) : (twinSet g c p q).card=p+q := by
  have he : Disjoint (arc g p) (Shapes.tile g c q) := by
    apply disjoint_left.mpr
    intro z hz h
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hz
    obtain ⟨j,hj,h⟩ := mem_tile.mp h
    exact hs i hi j hj h.symm
  change (arc g p ∪ Shapes.tile g c q).card=p+q
  rw [card_union_of_disjoint he,hd.card hg hp,tile_size hd hg hc hq]

theorem twin_bands (hu : UnitSet (twinSet g c p q))
    (hd : Distinct g N) (hg : g≠0) (hc : c≠0) (hp : p≤N) (hq : q≤N)
    (h₁ : 2≤p) (h₂ : 2≤q) (hs : apart g c p q) :
    products (twinSet g c p q)=bands g c p q := by
  refine Subset.antisymm (in_bands hu) ?_
  have ha (i : ℕ) (hi : i<p) : g^i∈twinSet g c p q :=
    mem_twinSet.mpr (.inl ⟨i,hi,rfl⟩)
  have hb (j : ℕ) (hj : j<q) : c*g^j∈twinSet g c p q :=
    mem_twinSet.mpr (.inr ⟨j,hj,rfl⟩)
  refine union_subset (union_subset (inner_label hu h₁ ?_ (hd.card hg hp) one_ne_zero) ?_)
    (inner_label hu h₂ hb (hd.card hg hq) hc)
  · intro i hi
    rw [one_mul]; exact ha i hi
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_tile.mp hx
  obtain ⟨j,hj,k,hk,rfl⟩ := middle_sum (by omega : 0<p) (by omega : 0<q) hi
  exact (mem_products hu).mpr ⟨_,ha _ hj,_,hb _ hk,hs _ hj _ hk,by rw [pow_add,mul_left_comm]⟩

end Turn.Rise

end Directions
