module

public import Directions.Conic.GateIndices

/-!
# Recovering same-run partners from a direction label
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem count_power {I : Finset ℕ} (hd : Distinct g n) (hg : g≠0)
    (h : ∀ i∈I,i<n) :
    (I.image fun i => g^i).card=I.card := by
  exact card_image_of_injOn (fun _ hi _ hj he => hd.inj hg (h _ hi) (h _ hj) he)

theorem inner_iff (hd : Distinct g n) (hg : g≠0) (_hp : p≤n) (hn : 2*p≤n+2)
    (hr : r<n) (hi : i<p) :
    pairedAt (arc g p) (g^r) (g^i) ↔ i∈innerIdx p r := by
  rw [mem_innerIdx]
  constructor
  · rintro ⟨y,hy,he,h⟩
    obtain ⟨j,hj,rfl⟩ := mem_arc.mp hy
    have hh : i≠j := fun e => he (by rw [e])
    rw [←pow_add] at h
    exact ⟨hi,j,hj,hh,hd.inj hg (by omega) hr h⟩
  rintro ⟨_,j,hj,he,rfl⟩
  exact ⟨_,mem_arc.mpr ⟨j,hj,rfl⟩,fun hh => he (hd.inj hg (by omega) (by omega) hh),
    (pow_add ..).symm⟩

theorem tally_power (hd : Distinct g n) (hg : g≠0) (hp : p≤n) (hn : 2*p≤n+2)
    (hr : r<n) :
    tally (arc g p) (g^r)=teeth p r := by
  have hh : (arc g p).filter (pairedAt (arc g p) (g^r))=(innerIdx p r).image fun i => g^i := by
    ext x
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hx,hy⟩
      obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
      exact ⟨_,(inner_iff hd hg hp hn hr hi).mp hy,rfl⟩
    rintro ⟨i,hi,rfl⟩
    have hj := (mem_innerIdx.mp hi).1
    exact ⟨mem_arc.mpr ⟨_,hj,rfl⟩,(inner_iff hd hg hp hn hr hj).mpr hi⟩
  rw [tally,hh,count_power hd hg (fun i hi => (mem_innerIdx.mp hi).1.trans_le hp),inner_size]

end Turn.Shapes

end Directions
