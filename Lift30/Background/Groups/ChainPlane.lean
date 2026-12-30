module

public import Lift30.Background.Groups.ChainClasses
public import Directions.Conic.JamisonBlocks

/-!
# Exact plane counts in the linear range and continuum lower bounds elsewhere
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Brace

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
open Symmetry
open Cardinal

def plane (n m : ℕ) := {C : Set (Finset ℂ) |
  ∃ P : Finset ℂ, P.card=n ∧ General P ∧ (lines P).card=m ∧ affineClass P=C}

theorem sub_plane (n m) : Moduli.classes n m⊆plane n m := by
  rintro _ ⟨P,hc,he,hm,rfl⟩
  exact ⟨P,hc,he.general,hm,rfl⟩

theorem many (hn : 5≤n) (hi : ¬Moduli.Rigid n m) : Cardinal.mk (plane n m)=𝔠 := by
  have hs : plane n m ⊆ Set.range affineClass := by
    rintro _ ⟨P,_,_,_,rfl⟩
    exact ⟨P,rfl⟩
  have h := mk_le_mk_of_subset (sub_plane n m)
  rw [cardinality hn,ite_eq_right hi] at h
  exact le_antisymm ((mk_le_mk_of_subset hs).trans (mk_range_le.trans
    (by rw [mk_finset_of_infinite,mk_complex]))) h

theorem near_catalogue (hk : 2*10^14*(k+1)≤n) :
    plane n (n+k)=↑(bracelets (n+k) n) := by
  ext C
  rw [mem_coe]
  constructor
  · rintro ⟨P,hc,hg,hm,rfl⟩
    have h := (jamison_two_scales_iff (P:=P) (k:=k) (by omega)).mp ⟨hg,by omega⟩
    obtain ⟨L,hL⟩ := h
    rw [hc] at hL
    exact mem_image.mpr ⟨_,mem_powersetCard.mpr ⟨hL,by
      rw [card_image_of_injective _ L.injective,hc]⟩,affineClass_image ..⟩
  intro h
  obtain ⟨S,hs,rfl⟩ := mem_image.mp h
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp hs
  have hp : 0<n+k := by omega
  have he := (plain_fit ht).ellipse hp
  exact ⟨S,hc,he.general,by rw [card_lines];exact (OneLayer.of_dense hp ht (by omega)).card hp,rfl⟩

theorem near_count (hk : 2*10^14*(k+1)≤n) :
    (plane n (n+k)).Finite ∧ (plane n (n+k)).ncard=braceletCount (n+k) n := by
  rw [near_catalogue hk,Set.ncard_coe_finset]
  exact ⟨finite_toSet _,bracelet_formula (by omega) (by omega)⟩

end Turn.Brace

end Directions
