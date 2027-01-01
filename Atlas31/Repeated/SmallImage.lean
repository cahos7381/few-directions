/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Repeated.SmallRead

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ScaledFan

variable {P : Finset ℂ} (C : ScaledFan P) {q : ℝ}

theorem listed_symmetric (ht : C.T = 1) (hq : ∀ i, PowerList (C.indexed.A i) q)
    (i : ℤ) {z : ℂ} (hz : z ∈ (C.indexed.listed q i).flatten) :
    z ∈ P.image (C.indexed.readMap i) ∧ -z ∈ P.image (C.indexed.readMap i) := by
  obtain ⟨k,hk,h,hh,rfl⟩ := (C.indexed.listed_mem q i z).mp hz
  have hu : q^h ∈ C.A (i+k) := (hq _).pow_mem hh
  have hv : q^h ∈ radii P (C.p (i+k)) := by rwa [C.actual ht]
  have hw : q^h ∈ radii P (C.p (i+k+C.s)) := by rwa [C.actual ht,C.A_turn]
  have hx := radii_mem (C.p_ne _) hw
  rw [C.p_turn,smul_neg] at hx
  exact ⟨mem_image_of_mem _ (radii_mem (C.p_ne _) hv),
    mem_image.mpr ⟨_,hx,C.indexed.read_neg _ _⟩⟩

theorem listed_image (ht : C.T=1) (hq : ∀ i, PowerList (C.indexed.A i) q) (i : ℤ) :
    P.image (C.indexed.readMap i) = doubled (C.indexed.listed q i).flatten.toFinset := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [doubled,mem_insert,mem_union]
    by_cases hn : x=0
    · exact Or.inl (by rw [hn,C.indexed.read_zero])
    obtain ⟨j,a,ha,rfl⟩ := C.cover _ hx hn
    let b := a/C.m j
    have hb : b • C.p j = a • C.e j := by
      rw [ScaledFan.p,smul_smul,div_mul_cancel₀ _ (C.mpos j).ne']
    have hv : b ∈ C.indexed.A j := by
      change b ∈ C.A j
      rw [← C.actual ht,mem_radii (C.p_ne j),hb]
      exact ⟨div_pos (radii_pos (C.ne _) ha) (C.mpos _),hx⟩
    obtain ⟨k,hk,he,hs⟩ := C.indexed.reduce_half i j
    rw [he] at hv
    obtain ⟨h,hh,hb'⟩ := (hq _).repr hv
    have hh' : C.indexed.readMap i (b • C.indexed.p (i+k)) ∈
        (C.indexed.listed q i).flatten.toFinset := by
      rw [List.mem_toFinset,C.indexed.listed_mem]
      exact ⟨k,hk,h,hh,by rw [hb']⟩
    right
    rw [← hb]
    change C.indexed.readMap i (b • C.indexed.p j) ∈ _ ∨
      C.indexed.readMap i (b • C.indexed.p j) ∈ _
    rcases hs with hs|hs
    · left
      rwa [hs]
    right
    rw [hs,smul_neg,C.indexed.read_neg]
    exact mem_image_of_mem _ hh'
  intro z hz
  rw [doubled,mem_insert,mem_union] at hz
  rcases hz with rfl|hz|hz
  · exact mem_image.mpr ⟨0,C.bal.mem,C.indexed.read_zero i⟩
  · exact (C.listed_symmetric ht hq i (List.mem_toFinset.mp hz)).1
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact (C.listed_symmetric ht hq i (List.mem_toFinset.mp hx)).2

end ScaledFan

end Directions.Critical
