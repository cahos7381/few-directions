module

public import Lift30.Background.Groups.BeadSector

/-!
# Counting the full two-hole family in a fixed regular polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Neck

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
theorem sector_disjoint (hl : 4≤l) (hd : d∈oddOrders l) (hne : d≠k) :
    Disjoint (sector l d) (sector l k) := by
  refine disjoint_left.mpr ?_
  intro C h₁ h₂
  obtain ⟨δ,hδ,hf⟩ := mem_biUnion.mp h₁
  obtain ⟨β,hβ,hg⟩ := mem_biUnion.mp h₂
  have hn : δ≠β := by
    rintro rfl
    exact hne ((mem_filter.mp hδ).2.symm.trans (mem_filter.mp hβ).2)
  exact disjoint_left.mp (forms_disjoint hl hd hδ hβ hn) hf hg

theorem form_in (f : Pair S r d δ) (he : 2*l=2*r*d) : affineClass S∈sector l d := by
  have hv := mem_family.mpr ((pair_iff f.width f.depth f.odd f.step).mp f)
  rw [sector,he]
  apply mem_biUnion.mpr
  rcases oriented f.depth f.odd f.step with h|h
  · exact ⟨_,h,mem_image_of_mem _ hv⟩
  have hi := inverse_pair f
  have hw := mem_family.mpr ((pair_iff hi.width hi.depth hi.odd hi.step).mp hi)
  refine ⟨_,h,mem_image.mpr ⟨_,hw,?_⟩⟩
  rw [←shift_one S⁻¹,shift_reflect f.border.unit one_ne_zero,affineClass_image]

theorem complete (hl : 4≤l) :
    Moduli.host (l+1) (2*l-2) (2*l)=(oddOrders l).biUnion (sector l) := by
  ext C
  constructor
  · intro h
    obtain ⟨S,hs,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_filter.mp hs
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp ha
    have e : Border S (2*l) := ⟨by omega,hu,by omega,by omega⟩
    obtain ⟨x,hx,r,d,δ,hN,f⟩ := e.obtain
    have hv : l=r*d := by rw [mul_assoc] at hN;omega
    have hd : d∈oddOrders l :=
      odd_mem.mpr ⟨by rw [hv];exact dvd_mul_left ..,by omega,f.depth,f.odd⟩
    have ha' := form_in f hN
    rw [shift_rotate (inv_ne_zero (unit_ne (e.unit _ hx))),affineClass_image] at ha'
    exact mem_biUnion.mpr ⟨d,hd,ha'⟩
  intro h
  obtain ⟨d,-,ht⟩ := mem_biUnion.mp h
  obtain ⟨δ,-,hf⟩ := mem_biUnion.mp ht
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hf
  have e := (mem_family.mp hs).1
  exact mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨e.sub,by have := e.size;omega⟩,
    by have := e.count;omega⟩,rfl⟩

def borderCount (l : ℕ) := ∑ d∈oddOrders l, (d.totient/2)*necklaces (l/d)

theorem total (hl : 4≤l) :
    (Moduli.host (l+1) (2*l-2) (2*l)).card=borderCount l := by
  rw [complete hl,card_biUnion,borderCount]
  · exact sum_congr rfl fun _ hd => sector_size hl hd
  exact fun _ hd _ _ hne => sector_disjoint hl hd hne

theorem border_total (hn : 5≤n) :
    (Moduli.host n (2*n-4) (2*n-2)).card=borderCount (n-1) := by
  simpa only [show n-1+1=n by omega,show 2*(n-1)=2*n-2 by omega,
    show 2*n-2-2=2*n-4 by omega] using total (by omega : 4≤n-1)

end Turn.Neck

end Directions
