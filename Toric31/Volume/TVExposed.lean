/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.TVSeparation

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label Module
open scoped Pointwise Topology

variable {d n m k : ℕ} {B : Finset (Grid d)}
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {A S T : Finset V} {x y v : V} {f h : V →ₗ[ℚ] ℚ}

def redundant (S : Finset V) :=
  S.filter fun v => v ∈ Submodule.span ℚ ((S.erase v : Finset V) : Set V)

theorem redundant_nonempty [Module.Finite ℚ V] (hs : finrank ℚ V < S.card) :
    (redundant S).Nonempty := by
  by_contra hh
  have hu : LinearIndepOn ℚ id (S : Set V) := by
    apply linearIndepOn_iff_notMem_span.mpr
    intro i hi h
    apply hh
    rw [Set.image_id] at h
    refine ⟨i,mem_filter.mpr ⟨hi,?_⟩⟩
    rw [coe_erase]
    exact h
  have hli : LinearIndependent ℚ (fun x : S => x.val) := hu
  have hi := hli.fintype_card_le_finrank
  rw [Fintype.card_coe] at hi
  exact hs.not_ge hi

/-- Strictly isolate one member of a finite affine slice. -/
theorem isolate (hh : ∀ x∈S,h x=1) (hs : S.Nonempty) :
    ∃ v∈S, ∃ g : V →ₗ[ℚ] ℚ, 0<g v ∧ ∀ y∈S,y≠v → g y≤0 := by
  obtain ⟨p,hp⟩ := separate S
  obtain ⟨v,hv,hmax⟩ := S.exists_max_image p hs
  have hex : ∃ c : ℚ, c < p v ∧ ∀ y∈S,y≠v → p y≤c := by
    by_cases he : (S.erase v).Nonempty
    · obtain ⟨w,hw,hw'⟩ := (S.erase v).exists_max_image p he
      obtain ⟨hwv,hws⟩ := mem_erase.mp hw
      exact ⟨p w,lt_of_le_of_ne (hmax _ hws) (fun h => hwv (hp hws hv h)),
        fun y hy hyv => hw' y (mem_erase.mpr ⟨hyv,hy⟩)⟩
    exact ⟨p v - 1,by linarith,fun y hy hyv => (he ⟨y,mem_erase.mpr ⟨hyv,hy⟩⟩).elim⟩
  obtain ⟨c,hc,hc'⟩ := hex
  refine ⟨v,hv,p-c • h,?_,?_⟩
  · simpa [hh v hv] using sub_pos.mpr hc
  intro y hy hyv
  simpa [hh y hy] using sub_nonpos.mpr (hc' y hy hyv)

theorem adjust (S : Finset V) (p : V →ₗ[ℚ] ℚ) :
    ∃ f : V →ₗ[ℚ] ℚ, ∀ x∈S, f x = if x∈redundant S then p x else 0 := by
  let T := S \ redundant S
  have hex (x : V) (hx : x∈T) :
      ∃ g : V →ₗ[ℚ] ℚ, g x = 1 ∧ ∀ y∈S,y≠x → g y = 0 := by
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
    obtain ⟨g,hg,hg'⟩ := split (Submodule.span ℚ (↑(S.erase x) : Set V))
      (fun h => hn (mem_filter.mpr ⟨hs,h⟩))
    exact ⟨g,hg,fun y hy hne => hg' _ (Submodule.subset_span (mem_erase.mpr ⟨hne,hy⟩))⟩
  choose! g hg hg' using hex
  refine ⟨p - ∑ y∈T,p y • g y,?_⟩
  intro x hx
  rw [LinearMap.sub_apply,LinearMap.sum_apply]
  by_cases he : x∈redundant S
  · rw [ite_eq_left he,sum_eq_zero,sub_zero]
    intro y hy
    have hne : x≠y := fun e => (mem_sdiff.mp hy).2 (e ▸ he)
    simp [hg' y hy x hx hne]
  have ht : x∈T := mem_sdiff.mpr ⟨hx,he⟩
  rw [ite_eq_right he,sum_eq_single_of_mem x ht]
  · simp [hg x ht]
  intro y hy hne
  simp [hg' y hy x hx (Ne.symm hne)]

/-- A point exposed by a rational form whose deletion preserves the full span. -/
theorem extreme [Module.Finite ℚ V] (hs : finrank ℚ V < S.card)
    (hh : ∀ x∈S,h x=1) (ht : Submodule.span ℚ (S : Set V) = ⊤) :
    ∃ v∈S, Submodule.span ℚ (↑(S.erase v) : Set V) = ⊤ ∧
      ∃ f : V →ₗ[ℚ] ℚ, 0<f v ∧ ∀ y ∈ S.erase v, f y ≤ 0 := by
  obtain ⟨v,hv,p,hp,hp'⟩ := isolate
    (fun x hx => hh x (mem_filter.mp hx).1) (redundant_nonempty hs)
  obtain ⟨g,hg⟩ := adjust S p
  have hv' := (mem_filter.mp hv).1
  refine ⟨v,hv',?_,g,?_,?_⟩
  · apply top_unique
    rw [←ht]
    apply Submodule.span_le.mpr
    intro y hy
    by_cases he : y=v
    · subst y; exact (mem_filter.mp hv).2
    exact Submodule.subset_span (mem_erase.mpr ⟨he,hy⟩)
  · rw [hg v hv',ite_eq_left (show v∈redundant S from hv)]
    exact hp
  intro y hy
  obtain ⟨hne,hys⟩ := mem_erase.mp hy
  rw [hg y hys]
  split
  · next he => exact hp' _ he hne
  exact le_rfl

end Toric.Volume

end ComplexGap


end Directions.Critical
