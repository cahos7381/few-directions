module

public import Directions.NearMinimum.RateRowsGeometric

/-!
# Choosing an arbitrary collection of full rotation orbits
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Rates

open scoped Classical Pointwise
open Board
variable {G : Type*} [CommGroup G] [DecidableEq G] {p q s g k n m d r t K B : ℕ}
    {A W X V H Y U R F M N : Finset G} {a b x y z u v w : G}
variable {X W H V C Y A Z : Finset ℂˣ} {a b c x y u v z : ℂˣ} {h l j i D : ℕ}

def cyc (m : ℕ) : Finset ℂˣ :=
  if h : 0<m then (exists_lift (P:=Directions.roots m) (fun _ hx => roots_unit h hx)).choose else ∅

theorem cyc_coords (hm : 0<m) : coords (cyc m)=Directions.roots m := by
  rw [cyc,dite_eq_left hm]
  exact (exists_lift (P:=Directions.roots m) (fun _ hx => roots_unit hm hx)).choose_spec

theorem cyc_card (hm : 0<m) : (cyc m).card=m :=
  (card_coords _).symm.trans ((congrArg Finset.card (cyc_coords hm)).trans (card_roots hm))

theorem cyc_mem (hm : 0<m) : x∈cyc m ↔ x^m=1 := by
  rw [←mem_coords,cyc_coords hm,mem_roots hm]
  exact ⟨fun h => Units.ext (by simpa using h),fun h => by simpa using congrArg Units.val h⟩

theorem cyc_group (hm : 0<m) : IsFiniteSubgroup (cyc m) := by
  refine ⟨(cyc_mem hm).mpr (one_pow _),?_,?_⟩
  · intro x y hx hy
    rw [cyc_mem hm,mul_pow,(cyc_mem hm).mp hx,(cyc_mem hm).mp hy,mul_one]
  intro x hx
  rw [cyc_mem hm,inv_pow,(cyc_mem hm).mp hx,inv_one]

theorem cyc_unit (hm : 0<m) (hx : X ⊆ cyc m) : ∀ u∈coords X, ‖u‖=1 := by
  have hs := coords_mono hx
  rw [cyc_coords hm] at hs
  exact fun _ hu => roots_unit hm (hs hu)

theorem cyc_sub (hg : 0<g) (hm : 0<m) (hd : g∣m) : cyc g ⊆ cyc m := by
  intro x hx
  rw [cyc_mem hm]
  obtain ⟨t,rfl⟩ := hd
  rw [pow_mul,(cyc_mem hg).mp hx,one_pow]

theorem cyc_ring (hg : 0<g) (hm : 0<m) (hd : g∣m) : Ringed (cyc m) (cyc g) :=
  ⟨cyc_group hg,fun _ hu _ hx => (cyc_group hm).mul_mem (cyc_sub hg hm hd hu) hx,
    roots_group (cyc_group hg)⟩

theorem cyc_power (hg : 0<g) (hh : 0<h) :
    powerSet (cyc (g*h)) g=cyc h := by
  have hm := Nat.mul_pos hg hh
  have o := cyc_ring hg hm (dvd_mul_right ..)
  have hc := o.cardinal
  rw [cyc_card hg,cyc_card hm] at hc
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    rw [cyc_mem hh,←pow_mul]
    exact (cyc_mem hm).mp ha
  rw [cyc_card hh]
  exact Nat.le_of_mul_le_mul_left (hc.trans (mul_comm ..)).le hg

theorem pull (hg : 0<g) (hh : 0<h) (hy : Y ⊆ cyc h) :
    ∃ X ⊆ cyc (g*h), Ringed X (cyc g) ∧ powerSet X g=Y ∧ X.card=g*Y.card := by
  let X := (cyc (g*h)).filter (fun x => x^g∈Y)
  have hx : X ⊆ cyc (g*h) := filter_subset ..
  have he : powerSet X g=Y := by
    apply Subset.antisymm (image_subset_iff.mpr fun _ h => (mem_filter.mp h).2)
    intro y h
    have ht := hy h
    rw [←cyc_power hg hh] at ht
    obtain ⟨x,hx',rfl⟩ := mem_image.mp ht
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx',h⟩)
  have o := cyc_ring hg (Nat.mul_pos hg hh) (dvd_mul_right ..)
  have o' : Ringed X (cyc g) := by
    refine ⟨o.group,?_,o.roots⟩
    intro u hu x ht
    obtain ⟨hx,hy⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨o.acts _ hu _ hx,by rwa [mul_pow,(cyc_mem hg).mp hu,one_mul]⟩
  refine ⟨X,hx,o',he,?_⟩
  have ht := o'.cardinal
  rwa [cyc_card hg,he,mul_comm] at ht

end CompleteViews.Rates

end Directions
