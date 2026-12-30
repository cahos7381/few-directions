/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.CoreVertices

/-!
# Large intersections with a coset are either the whole model or its twelve nonantipodal points
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion

variable {A B X : Finset ℂ} {x y z c w : ℂ} {h : ℕ}

def fiber (A : Finset ℂ) (h : ℕ) (c : ℂ) : Finset ℂ := {x ∈ A | x^h=c}

theorem Extremal.some_core (ha : Extremal A) (hx : X ⊆ A) (hc : 3 ≤ X.card) :
    ∃ x ∈ X, x ∈ core A := by
  by_contra! hn
  have hs : X ⊆ A \ core A := fun x h => mem_sdiff.mpr ⟨hx h,hn x h⟩
  have ht := card_le_card hs
  rw [card_sdiff_of_subset (core_sub A),ha.1,ha.core_card] at ht
  omega

theorem Extremal.fills_core (ha : Extremal A) (hx : X ⊆ A) (hc : 8 ≤ X.card)
    (hs : ∀ x ∈ X, x^h=c) : core A ⊆ fiber A h c := by
  obtain ⟨k,rfl⟩ := ha.order_of_eight hx hc hs
  obtain ⟨x,hx',hx''⟩ := ha.some_core hx (by omega)
  intro y hy
  exact mem_filter.mpr ⟨core_sub A hy,by rw [pow_mul,ha.core_thirty hy hx'',←pow_mul,hs x hx']⟩

theorem Extremal.full_fiber (ha : Extremal A) (hx : x ∈ A) (he : x^h=c) (hd : 60∣h) :
    fiber A h c = A := by
  obtain ⟨k,rfl⟩ := hd
  apply Subset.antisymm (filter_subset ..)
  exact fun y hy => mem_filter.mpr ⟨hy,by rw [pow_mul,ha.sixty hy hx,←pow_mul,he]⟩

theorem Extremal.fiber_split (ha : Extremal A) (hc : 8 ≤ (fiber A h c).card) :
    30 ∣ h ∧ (fiber A h c = A ∨ fiber A h c = core A ∧ ¬60∣h) := by
  have hx : fiber A h c ⊆ A := filter_subset ..
  have he : ∀ x ∈ fiber A h c, x^h=c := fun _ hy => (mem_filter.mp hy).2
  have hd := ha.order_of_eight hx hc he
  have hs := ha.fills_core hx hc he
  refine ⟨hd,?_⟩
  by_cases ht : fiber A h c ⊆ core A
  · obtain ⟨x,hx'⟩ := card_pos.mp (show 0 < (fiber A h c).card by omega)
    refine .inr ⟨Subset.antisymm ht hs,fun hv => ?_⟩
    have he' := ha.full_fiber (hx hx') (he x hx') hv
    rw [he'] at ht
    have := card_le_card ht
    rw [ha.1,ha.core_card] at this
    omega
  obtain ⟨x,hx',hv⟩ := not_subset.mp ht
  have hx'' : -x ∈ A := by
    by_contra hn
    exact hv (mem_filter.mpr ⟨hx hx',hn⟩)
  have hn : Even h := even_iff_two_dvd.mpr (dvd_trans (by decide : 2∣30) hd)
  left
  apply Subset.antisymm hx
  intro y hy
  by_cases hz : -y ∈ A
  · rcases ha.unique_axis (hx hx') hx'' hy hz with rfl|rfl
    · exact hx'
    exact mem_filter.mpr ⟨hy,by rw [hn.neg_pow,he x hx']⟩
  exact hs (mem_filter.mpr ⟨hy,hz⟩)

end Fourteen
