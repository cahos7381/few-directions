module

public import Directions.NearMinimum.CentralRowsCapacity

/-!
# Full orbits of ordered triangles on a regular polygon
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

namespace OrbitTable
open ManyRim RimRows

theorem choose (hn : D+2≤n) :
    ∃ (v : ℂ) (U : Finset ℂ), U.card=D ∧ v ∈ poly n ∧
      U ⊆ poly n ∧ ∀ e ∈ U ×ˢ poly n, (row v e).Proper (poly n) := by
  have hp : 0<n := by omega
  have hc := card_erase_add_one (one_mem_roots hp)
  rw [card_roots hp] at hc
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<((poly n).erase 1).card by unfold poly;omega)
  obtain ⟨hv₁,hv₂⟩ := mem_erase.mp hv
  have hc' := card_erase_add_one hv
  obtain ⟨U,hu,hl⟩ := exists_subset_card_eq (show D ≤ (((poly n).erase 1).erase v).card
    by unfold poly at *; omega)
  refine ⟨v,U,hl,hv₂,hu.trans ((erase_subset ..).trans (erase_subset ..)),?_⟩
  intro e he
  obtain ⟨hu',ha⟩ := mem_product.mp he
  obtain ⟨huv,hu'⟩ := mem_erase.mp (hu hu')
  obtain ⟨hu₁,hu₂⟩ := mem_erase.mp hu'
  have hne := unit_ne (roots_unit hp ha)
  refine ⟨ha,mul_mem_roots hp hu₂ ha,mul_mem_roots hp hv₂ ha,?_,?_,?_⟩
  · exact fun he => hu₁ (mul_right_cancel₀ hne (he.symm.trans (one_mul _).symm))
  · exact fun he => hv₁ (mul_right_cancel₀ hne (he.symm.trans (one_mul _).symm))
  exact fun he => huv (mul_right_cancel₀ hne he)

theorem fill (hn : 7≤n) (hu : u ∈ poly n) (hv : v ∈ poly n) (hx : x ∈ poly n) :
    ∃ a ∈ poly n, ∃ p ∈ poly n, p ∉ (row v (u,a)).pts ∧ a*p=x := by
  have hp : 0<n := by omega
  let V : Finset ℂ := {x,x/u,x/v}
  have hs : 3 < ((poly n).image symmetry).card := by
    have hh := pairs_card (poly n)
    have he : (poly n).card=n := card_roots hp
    omega
  have hc : V.card ≤ 3 := components_le (x,x/u,x/v)
  obtain ⟨z,hz,hne⟩ := exists_mem_notMem_of_card_lt_card (hc.trans_lt hs)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  have he : a * (a⁻¹*x) = x := mul_inv_cancel_left₀ (unit_ne (roots_unit hp ha)) x
  refine ⟨a,ha,_,mul_mem_roots hp (inv_mem_roots hp ha) hx,?_,he⟩
  intro hm
  apply hne
  simp only [Tri.pts,row,mem_insert,mem_singleton] at hm
  simp only [V,symmetry,mem_insert,mem_singleton]
  rcases hm with h|h|h
  · rw [h] at he
    exact Or.inl (by rw [sq];exact he)
  · rw [h] at he
    exact Or.inr (Or.inl ((eq_div_iff (unit_ne (roots_unit hp hu))).mpr
      (by linear_combination he)))
  rw [h] at he
  exact Or.inr (Or.inr ((eq_div_iff (unit_ne (roots_unit hp hv))).mpr
    (by linear_combination he)))

end OrbitTable

end CompleteViews

end Directions
