module

public import Addenda.Counting.Corona28ReflectionSamples

/-!
# Exact affine class counts for all non-progression, non-punctured supports
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {P Q U V X Y C D T S A B : Finset ℂ} {h q k r n m e : ℕ} {a b c d g v z x y : ℂ}


theorem spin_quads (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*k=T.card+1) (hw : T.card*h+7≤2*n) (hn : 5≤n) (hm : Reflected T)
    (hnr : ∀ X, Solution X T → ¬Reflected X) :
    (circular T h n).card*4=(catalogue T).card*Bands.turns (k*h) h n := by
  apply le_antisymm _ (sandwich ht hr hh hk hw hn).2
  rw [←spin_card ht hh hk hw,circular]
  have ho : Odd T.card := ⟨k-1,by omega⟩
  obtain ⟨d,-,hd⟩ := hm
  obtain ⟨a,ha,rfl⟩ := square_root (reflected_unit ht (card_pos.mp (by omega)) hd)
  apply at_least_per_image
  · intro P Q he
    obtain ⟨x,hx,rfl⟩ := (spin_eq hh).mp he
    rw [shift_rotate (unit_ne (roots_unit hh hx)),affineClass_image]
  intro P hp
  exact (reflected_labels ht ho hr hh hw hn hp
    (hnr _ (sample_quotient ht ho hh hw hp)) ha hd).trans (spin_projects hh _)

theorem affine_quads (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*k=T.card+1) (hn : large n T.card) (hw : T.card*h+7≤2*n)
    (hs : ¬Punctured T k) (hm : Reflected T) (hnr : ∀ X, Solution X T → ¬Reflected X) :
    (Bands.fibre T h n).ncard*4=(catalogue T).card*Bands.turns (k*h) h n := by
  rw [fibre_circular ht hr hh hk hn hw (fun h => hs h.2.2),Set.ncard_coe_finset]
  exact spin_quads ht hr hh hk hw (by have := hn.1;omega) hm hnr

/-- Away from the long progression and punctured cases, reflection of T is the only
additional identification beyond the sign on critical roots. -/
theorem affine_exact (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*k=T.card+1) (hn : large n T.card) (hw : T.card*h+7≤2*n)
    (hs : ¬Punctured T k) (hk' : 2≤k) (hl : ∀ X, Solution X T → ¬LongRun X) :
    (Bands.fibre T h n).ncard*(if Reflected T then 4 else 2)=
      (catalogue T).card*Bands.turns (k*h) h n := by
  split_ifs with hm
  · apply affine_quads ht hr hh hk hn hw hs hm
    intro X f hx
    have he : X.card=k := by have := f.width;omega
    exact hl _ f ((reflected_iff_long f hr (by omega) (by rwa [he])).mp hx)
  exact affine_pairs ht hr hh hk hn hw hs hm

theorem affine_many (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*k=T.card+1) (hn : large n T.card) (hw : T.card*h+7≤2*n)
    (hs : ¬Punctured T k) (hk' : 2≤k) (hc : 2<(catalogue T).card) :
    (Bands.fibre T h n).ncard*(if Reflected T then 4 else 2)=
      (catalogue T).card*Bands.turns (k*h) h n := by
  apply affine_exact ht hr hh hk hn hw hs hk'
  intro X f hL
  have he : X.card=k := by have := f.width;omega
  have := hL.pair f hr (by omega)
  omega

end Directions.Corona
