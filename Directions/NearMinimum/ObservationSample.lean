module

public import Directions.NearMinimum.ObservationRatio

/-!
# Arbitrary observation lists with no repeated ordered triangle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Observers

open Corners Grid Views Views.Spread Dilations
open scoped Classical

variable {P S O X Y : Finset ℂ} {a b d : Tri} {p q x y u v z w : ℂ}
    {I J : Finset ℕ} {V U : ℕ → Finset ℂ} {T : ℕ → Tri}
    {i j n m N r c K L H h g B M : ℕ} {k : Key} {F : PlaneMap}
    {e f : ℕ × ℂ}

structure Sample (P : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri) (V : ℕ → Finset ℂ) : Prop where
  gen : General P
  triangles : ∀ i ∈ I, (T i).Proper P
  unique : Set.InjOn T ↑I
  sub : ∀ i ∈ I, V i ⊆ P
  legal : Legal I T V

def entries (I : Finset ℕ) (V : ℕ → Finset ℂ) :=
  I.biUnion fun i => (V i).image (Prod.mk i)

def record (T : ℕ → Tri) (e : ℕ × ℂ) := (T e.1).rays e.2

theorem entry : e ∈ entries I V ↔ e.1 ∈ I ∧ e.2 ∈ V e.1 := by
  cases e
  simp [entries]

theorem entries_card (I : Finset ℕ) (V : ℕ → Finset ℂ) : (entries I V).card = mass I V := by
  unfold entries
  rw [card_biUnion]
  · exact sum_congr rfl fun _ _ => card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  intro i _ j _ hn
  apply disjoint_left.mpr
  intro e hx hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp hx
  obtain ⟨y,_,he⟩ := mem_image.mp hy
  exact hn (Prod.mk.inj he.symm).1

theorem entries_image (I : Finset ℕ) (V : ℕ → Finset ℂ) (T : ℕ → Tri) :
    (entries I V).image (record T) = observations I T V := by
  ext k
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨hi,hp⟩ := entry.mp he
    exact mem_biUnion.mpr ⟨_,hi,mem_image_of_mem _ hp⟩
  intro h
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨(i,p),entry.mpr ⟨hi,hp⟩,rfl⟩

def bill (I : Finset ℕ) (T : ℕ → Tri) (V : ℕ → Finset ℂ) :=
  energy (entries I V) (record T)

theorem total_sq (I : Finset ℕ) (T : ℕ → Tri) (V : ℕ → Finset ℂ) :
    (mass I V)^2 ≤ (observations I T V).card*bill I T V := by
  have h := image_bound (entries I V) (record T)
  rw [entries_card,entries_image] at h
  exact h

namespace Sample
variable (cfg : Sample P I T V)
include cfg

theorem restrict (hs : J ⊆ I) : Sample P J T V :=
  ⟨cfg.gen,fun i hi => cfg.triangles i (hs hi),cfg.unique.mono (coe_subset.mpr hs),
    fun i hi => cfg.sub i (hs hi),fun i hi => cfg.legal i (hs hi)⟩

theorem start (hh : ∀ i ∈ I, sides (T i) = k) :
    Set.InjOn (fun i => (T i).a) ↑I := by
  intro i hi j hj he
  exact cfg.unique hi hj (side_root cfg.gen (cfg.triangles i hi) (cfg.triangles j hj)
    ((hh i hi).trans (hh j hj).symm) he)

end Sample

end Observers

end Directions
