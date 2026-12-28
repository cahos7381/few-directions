module

public import Directions.NearMinimum.LowRowsOdd

/-!
# Three and four starts at cost two below the point count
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

namespace Library
open RimRows ManyRim
variable {L₀ L₁ : Finset Tri} {h : ℕ}

theorem attain_three (hn : 12≤n) (he : Odd n) (hk : n≤k+2) :
    3∈feasibleRows n k := by
  let h := n+1
  have hh : 13≤h := by unfold h;omega
  have hp : 0<h := by omega
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z h := ⟨_,isPrimitiveRoot_exp h hp.ne'⟩
  have hz₀ := hz.ne_zero hp.ne'
  have hz' := (mem_roots hp).mpr hz.pow_eq_one
  have hm : Even h := by unfold h;simp only [Nat.odd_iff] at he;rw [Nat.even_iff];omega
  have hb : ({1,-1,z} : Finset ℂ) ⊆ poly h := insert_subset (one_mem_roots hp)
    (insert_subset ((mem_roots hp).mpr hm.neg_one_pow) (singleton_subset_iff.mpr hz'))
  obtain ⟨hs,hc,-⟩ := from_squares (by omega) hz
  have hq : z^2≠1 ∧ z^4≠1 ∧ z^2≠z^4 := by rw [tile] at hc;grind
  have h₁ : 1≠z := fun e => hq.1 (by rw [←e,one_pow])
  have h₂ : -1≠z := fun e => hq.1 (by rw [←e];norm_num)
  let P := (poly h).erase z⁻¹
  have ha (x) (hx : x∈({1,-1,z} : Finset ℂ)) : (shapeRow (z^2) (z^4) x).Proper P := by
    have ha' := legal hp (hs (show z^2∈tile (z^2) (z^4) by simp [tile]))
      (hs (show z^4∈tile (z^2) (z^4) by simp [tile])) (hb hx) hq.1 hq.2.1 hq.2.2
    apply after_erase ha'
    · simpa only [one_mul,shapeRow] using avoid_gap hh hz hx (y:=1) (by simp [tile])
    · exact avoid_gap hh hz hx (by simp [tile])
    exact avoid_gap hh hz hx (by simp [tile])
  apply product_example hp (erase_subset _ _) ha _
    (card_eq_three.mpr ⟨1,-1,z,by norm_num,h₁,h₂,rfl⟩) (W:=poly h \ tile (z^2) (z^4))
  · intro x hx p hp' hn'
    obtain ⟨hp',hp''⟩ := mem_erase.mp hp'
    exact mem_sdiff.mpr ⟨mul_mem_roots hp (hb hx) hp'',avoid_products hz₀ hx hp' hn'⟩
  · have ht := card_sdiff_add_card_eq_card hs
    rw [card_roots hp,hc] at ht
    unfold h at ht ⊢
    omega
  have ht := card_erase_add_one (inv_mem_roots hp hz')
  rw [card_roots hp] at ht
  exact Nat.add_right_cancel ht

theorem attain_four (hn : 5≤n) (he : Even n) (hk : n≤k+2) :
    4∈feasibleRows n k := by
  obtain ⟨u,v,A,ha,ht,hc⟩ := small_stencil (by omega : 5≤n) (by decide : 1≤2) (by decide)
  rw [Board.ways,ite_eq_left he] at ha
  exact list_example (by omega : 0<n) (Subset.refl _) ht (card_roots (by omega)) ha (by omega)

end Library

end CompleteViews

end Directions
